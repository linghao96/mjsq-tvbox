# -*- coding: utf-8 -*-
"""
MJSQ 美姬社区 · TVBox py 源（CatVodSpider / TVBoxOS / FongMi 通用）

功能：
  · CMS 影片：api.php/provide/vod（VIP 视频的 vod_play_url 直接暴露）
  · zhibo 短剧：ai_drama / luoli / fuliji / siwa / asmr2-5 / sftv / guangao ...
    通过 zbsign + gname=VIP 越权拿 token，再取详情与分集
  · AI 短剧多集：vod_play_url 返回 第1集$zb_ai_drama_xxx#第2集...
  · AI 短剧加密分片：/through/ 等使用站点自定义 AES，源内启动本地代理自动解密

TVBox site 配置：
  {"key":"mjsq","name":"MJSQ·美姬社区","type":3,"api":"py",
   "searchable":1,"quickSearch":1,"filterable":1,
   "ext":"http://你的地址/mjsq_tvbox.py"}

注意：
  · /through/ 分片解密优先用 pycryptodome / cryptography；都没有时回退纯 Python，
    2MB 分片会非常慢。CMS 与私房TV 标准 HLS 不需要解密。
  · 本地代理默认绑定 127.0.0.1，所以 py 源要和 TVBox 在同一台设备上运行。
  · 私房TV 源站当前可能返回“私房TV接口异常”，列表可用，详情恢复后自动可用。
"""

import concurrent.futures
import ipaddress
import json
import math
import os
import re
import threading
import time
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import requests

UA = ("Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/126.0.0.0 Mobile Safari/537.36")
TIMEOUT = 20
PAGE_SIZE = 30
CMS_PAGE_SIZE = 120

# 本地解密代理：py 源和 TVBox 同机时保持 127.0.0.1；远端部署可改环境变量
PROXY_HOST = os.environ.get("MJSQ_PROXY_HOST", "127.0.0.1")
PROXY_BIND = os.environ.get("MJSQ_PROXY_BIND", "127.0.0.1")

CMS_API = "/api.php/provide/vod/"

# zhibo 分区（对应 /label-xxx.html）
ZB_NICHES = [
    ("ai_drama", "AI短剧"),
    ("luoli", "萝莉"),
    ("fuliji", "福利姬"),
    ("siwa", "丝袜足控"),
    ("luzhi", "直播录屏"),
    ("asmr2", "ASMR片库1"),
    ("asmr3", "ASMR片库2"),
    ("asmr4", "ASMR片库3"),
    ("asmr5", "ASMR片库4"),
    ("sftv", "私房TV"),
    ("guochan", "免费视频"),
    ("guochan_av", "免费AV"),
    ("riben", "日本AV"),
    ("zhifu", "制服诱惑"),
    ("wuma", "日本无码"),
    ("zimu", "中文字幕"),
    ("oumei", "欧美"),
    ("tanhua", "探花大神"),
    ("manhua", "漫画"),
]
SEARCH_NICHES = ["ai_drama", "luoli", "fuliji", "siwa", "sftv", "guochan_av", "riben", "asmr2"]
FILTER_NICHES = ["ai_drama", "luoli", "fuliji", "siwa", "sftv", "guochan_av", "riben", "asmr2", "asmr3", "asmr4"]
# TVBox 首页默认不拉 10 个分区的子分类，避免慢；需要子分类过滤时改成 True（首页会慢一些）
ENABLE_FILTERS = False

# ============================== 纯 Python AES-128 回退 ==============================
_MJSQ_SBOX = bytes.fromhex(
    "637c777bf26b6fc53001672bfed7ab76ca82c97dfa5947f0add4a2af9ca472c0"
    "b7fd9326363ff7cc34a5e5f171d8311504c723c31896059a071280e2eb27b275"
    "09832c1a1b6e5aa0523bd6b329e32f8453d100ed20fcb15b6acbbe394a4c58cf"
    "d0efaafb434d338545f9027f503c9fa851a3408f929d38f5bcb6da2110fff3d2"
    "cd0c13ec5f974417c4a77e3d645d197360814fdc222a908846eeb814de5e0bdb"
    "e0323a0a4906245cc2d3ac629195e479e7c8376d8dd54ea96c56f4ea657aae08"
    "ba78252e1ca6b4c6e8dd741f4bbd8b8a703eb5664803f60e613557b986c11d9e"
    "e1f8981169d98e949b1e87e9ce5528df8ca1890dbfe6426841992d0fb054bb16"
)
_MJSQ_RCON = [0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36]
_MJSQ_INV_SBOX = bytearray(256)
for _i, _v in enumerate(_MJSQ_SBOX):
    _MJSQ_INV_SBOX[_v] = _i


def _mj_gmul(a, b):
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return p


def _mj_expand_key(key):
    w = [list(key[i * 4:i * 4 + 4]) for i in range(4)]
    for i in range(4, 44):
        t = list(w[i - 1])
        if i % 4 == 0:
            t = t[1:] + t[:1]
            t = [_MJSQ_SBOX[b] for b in t]
            t[0] ^= _MJSQ_RCON[i // 4]
        w.append([w[i - 4][j] ^ t[j] for j in range(4)])
    return [sum(w[r * 4:r * 4 + 4], []) for r in range(11)]


def _mj_shift_rows(s):
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[c * 4 + r] = s[((c + r) % 4) * 4 + r]
    return out


def _mj_inv_shift_rows(s):
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[c * 4 + r] = s[((c - r) % 4) * 4 + r]
    return out


def _mj_mix_columns(s):
    out = [0] * 16
    for c in range(4):
        a = s[c * 4:c * 4 + 4]
        out[c * 4 + 0] = _mj_gmul(a[0], 2) ^ _mj_gmul(a[1], 3) ^ a[2] ^ a[3]
        out[c * 4 + 1] = a[0] ^ _mj_gmul(a[1], 2) ^ _mj_gmul(a[2], 3) ^ a[3]
        out[c * 4 + 2] = a[0] ^ a[1] ^ _mj_gmul(a[2], 2) ^ _mj_gmul(a[3], 3)
        out[c * 4 + 3] = _mj_gmul(a[0], 3) ^ a[1] ^ a[2] ^ _mj_gmul(a[3], 2)
    return out


def _mj_inv_mix_columns(s):
    out = [0] * 16
    for c in range(4):
        a = s[c * 4:c * 4 + 4]
        out[c * 4 + 0] = (_mj_gmul(a[0], 14) ^ _mj_gmul(a[1], 11) ^
                          _mj_gmul(a[2], 13) ^ _mj_gmul(a[3], 9))
        out[c * 4 + 1] = (_mj_gmul(a[0], 9) ^ _mj_gmul(a[1], 14) ^
                          _mj_gmul(a[2], 11) ^ _mj_gmul(a[3], 13))
        out[c * 4 + 2] = (_mj_gmul(a[0], 13) ^ _mj_gmul(a[1], 9) ^
                          _mj_gmul(a[2], 14) ^ _mj_gmul(a[3], 11))
        out[c * 4 + 3] = (_mj_gmul(a[0], 11) ^ _mj_gmul(a[1], 13) ^
                          _mj_gmul(a[2], 9) ^ _mj_gmul(a[3], 14))
    return out


def _mj_encrypt_block(block, rk):
    s = [block[i] ^ rk[0][i] for i in range(16)]
    for rnd in range(1, 11):
        s = [_MJSQ_SBOX[b] for b in s]
        s = _mj_shift_rows(s)
        if rnd != 10:
            s = _mj_mix_columns(s)
        s = [s[i] ^ rk[rnd][i] for i in range(16)]
    return bytes(s)


def _mj_decrypt_block(block, rk):
    s = [block[i] ^ rk[10][i] for i in range(16)]
    for rnd in range(9, -1, -1):
        s = _mj_inv_shift_rows(s)
        s = [_MJSQ_INV_SBOX[b] for b in s]
        s = [s[i] ^ rk[rnd][i] for i in range(16)]
        if rnd != 0:
            s = _mj_inv_mix_columns(s)
    return bytes(s)


# 优先 C 实现，TVBox 的 py 环境没有第三方库时 fallback 纯 Python
try:
    from Crypto.Cipher import AES as _PYC_AES
except Exception:
    _PYC_AES = None

try:
    from cryptography.hazmat.primitives.ciphers import Cipher as _CR_Cipher
    from cryptography.hazmat.primitives.ciphers import algorithms as _CR_AES
    from cryptography.hazmat.primitives.ciphers import modes as _CR_MODES
except Exception:
    _CR_Cipher = None


def _aes_cbc_decrypt_raw(data, key, iv):
    if _PYC_AES:
        return _PYC_AES.new(key, _PYC_AES.MODE_CBC, iv).decrypt(data)
    if _CR_Cipher:
        d = _CR_Cipher(_CR_AES.AES(key), _CR_MODES.CBC(iv)).decryptor()
        return d.update(data) + d.finalize()
    rk = _mj_expand_key(key)
    out = bytearray()
    prev = iv
    for i in range(0, len(data), 16):
        blk = data[i:i + 16]
        dec = _mj_decrypt_block(blk, rk)
        out += bytes(a ^ b for a, b in zip(dec, prev))
        prev = blk
    return bytes(out)


def _aes_ecb_encrypt_block(data, key):
    if _PYC_AES:
        return _PYC_AES.new(key, _PYC_AES.MODE_ECB).encrypt(data)
    if _CR_Cipher:
        e = _CR_Cipher(_CR_AES.AES(key), _CR_MODES.ECB()).encryptor()
        return e.update(data) + e.finalize()
    return _mj_encrypt_block(data, _mj_expand_key(key))


def _aes_ctr_decrypt(data, key, counter):
    if _PYC_AES:
        return _PYC_AES.new(key, _PYC_AES.MODE_CTR, nonce=b"",
                            initial_value=counter).decrypt(data)
    if _CR_Cipher:
        d = _CR_Cipher(_CR_AES.AES(key), _CR_MODES.CTR(counter)).decryptor()
        return d.update(data) + d.finalize()
    rk = _mj_expand_key(key)
    ctr = bytearray(counter)
    out = bytearray()
    for i in range(0, len(data), 16):
        ks = _mj_encrypt_block(bytes(ctr), rk)
        chunk = data[i:i + 16]
        out += bytes(a ^ b for a, b in zip(chunk, ks))
        for j in range(15, -1, -1):
            ctr[j] = (ctr[j] + 1) & 0xFF
            if ctr[j]:
                break
    return bytes(out)


# ============================== 分片解密（对齐站点 cdn-decrypt-loader） ==============================
_BLOCK = 16
_PASS_KEY = b"5014d3bx85664bda5014d3bx85664bda"
_PASS_CTR = b"xmlad6253uhbvb7a"
_THROUGH_KEY = bytes.fromhex("4f0b6c1208c4ae75d1c0ea35a1f510da")
_RAPID_KEY = b"r4p1dK3y!@#xO9Lm"


def _decrypt_through(data):
    if not data or len(data) % _BLOCK:
        return data
    blocks = len(data) // _BLOCK
    last = data[(blocks - 1) * _BLOCK:]
    r = bytes(16 ^ b for b in last)
    pad_block = _aes_ecb_encrypt_block(r, _THROUGH_KEY)[:_BLOCK]
    u = data + pad_block
    raw = _aes_cbc_decrypt_raw(u, _THROUGH_KEY, b"\x00" * _BLOCK)
    pad = raw[-1]
    f = raw[:-pad] if 1 <= pad <= _BLOCK else raw
    f = bytearray(f)
    for v in range(1, blocks):
        p = v * _BLOCK
        for b in range(_BLOCK):
            f[p + b] ^= data[p - _BLOCK + b]
    cp = f[-1]
    if 1 <= cp <= _BLOCK:
        f = f[:-cp]
    return bytes(f)


def _decrypt_pass(data):
    return _aes_ctr_decrypt(data, _PASS_KEY, _PASS_CTR)


def _decrypt_rapid(data):
    n = bytearray(data)
    a = len(_RAPID_KEY)
    for i in range(len(n)):
        n[i] ^= _RAPID_KEY[i % a]
    return bytes(n)


def _decrypt_quick(data):
    return bytes(reversed(data))


def _decrypt_cdn(url, data):
    path = urllib.parse.urlparse(url).path
    if "/through/" in path:
        return _decrypt_through(data)
    if "/pass/" in path:
        return _decrypt_pass(data)
    if "/rapid/" in path:
        return _decrypt_rapid(data)
    if "/quick/" in path:
        return _decrypt_quick(data)
    return data


# ============================== 本地解密代理 ==============================
def _proxy_url_for(upstream, port):
    return "http://%s:%d/proxy?u=%s" % (
        PROXY_HOST, port, urllib.parse.quote(upstream, safe=""),
    )


def _rewrite_m3u8(text, base_url, port):
    uri_re = re.compile(r'URI="([^"]+)"')

    def repl(m):
        absu = urllib.parse.urljoin(base_url, m.group(1))
        return 'URI="%s"' % _proxy_url_for(absu, port)

    out = []
    for line in text.splitlines():
        if line.startswith("#"):
            if "URI=" in line:
                line = uri_re.sub(repl, line)
            out.append(line)
        elif line.strip():
            absu = urllib.parse.urljoin(base_url, line.strip())
            out.append(_proxy_url_for(absu, port))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _upstream_get(url):
    h = {"User-Agent": UA, "Accept": "*/*", "Accept-Encoding": "identity"}
    r = requests.get(url, headers=h, timeout=30, allow_redirects=True)
    if r.status_code in (403, 404):
        h2 = dict(h)
        h2["Referer"] = _base() + "/"
        r = requests.get(url, headers=h2, timeout=30, allow_redirects=True)
    r.raise_for_status()
    return r


class _ProxyHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "MJSQ-HLS/1.0"

    def log_message(self, *args):
        pass

    def _send(self, code, body=b"", ctype="application/octet-stream", extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Access-Control-Allow-Methods", "GET,HEAD,OPTIONS")
        self.send_header("Cache-Control", "no-store")
        if extra:
            for k, v in extra.items():
                self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_OPTIONS(self):
        self._send(204)

    def do_HEAD(self):
        self._route(head=True)

    def do_GET(self):
        self._route(head=False)

    def _route(self, head=False):
        try:
            u = urllib.parse.urlparse(self.path)
            if u.path in ("/", "/ping"):
                self._send(200, b"ok", "text/plain")
                return
            if u.path != "/proxy":
                self._send(404, b"not found", "text/plain")
                return
            qs = urllib.parse.parse_qs(u.query)
            target = (qs.get("u") or [""])[0]
            if not target:
                self._send(400, b"missing u", "text/plain")
                return
            r = _upstream_get(target)
            ctype = (r.headers.get("Content-Type") or "").lower()
            path = urllib.parse.urlparse(target).path
            is_m3u8 = ("mpegurl" in ctype or path.lower().endswith(".m3u8")
                       or r.content[:7] == b"#EXTM3U")
            if is_m3u8:
                text = r.content.decode("utf-8", "ignore")
                port = self.server.server_address[1]
                body = _rewrite_m3u8(text, target, port).encode("utf-8")
                if head:
                    self.send_response(200)
                    self.send_header("Content-Type", "application/vnd.apple.mpegurl")
                    self.send_header("Content-Length", str(len(body)))
                    self.send_header("Access-Control-Allow-Origin", "*")
                    self.end_headers()
                else:
                    self._send(200, body, "application/vnd.apple.mpegurl")
                return

            out = _decrypt_cdn(target, r.content)
            if path.lower().endswith(".ts"):
                out_type = "video/mp2t"
            elif path.lower().endswith(".m4s") or path.lower().endswith(".mp4"):
                out_type = "video/mp4"
            else:
                out_type = r.headers.get("Content-Type") or "application/octet-stream"
            if head:
                self.send_response(200)
                self.send_header("Content-Type", out_type)
                self.send_header("Content-Length", str(len(out)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
            else:
                self._send(200, out, out_type)
        except Exception as e:
            try:
                self._send(502, ("proxy error: %s" % e).encode("utf-8"), "text/plain")
            except Exception:
                pass


_PROXY = {"httpd": None, "port": 0}
_PROXY_LOCK = threading.Lock()


def ensure_proxy():
    with _PROXY_LOCK:
        if _PROXY["port"]:
            return _PROXY["port"]
        last = None
        for _ in range(3):
            try:
                httpd = ThreadingHTTPServer((PROXY_BIND, 0), _ProxyHandler)
                httpd.daemon_threads = True
                t = threading.Thread(target=httpd.serve_forever, name="mjsq-hls", daemon=True)
                t.start()
                _PROXY["httpd"] = httpd
                _PROXY["port"] = httpd.server_address[1]
                return _PROXY["port"]
            except Exception as e:
                last = e
                time.sleep(0.2)
        raise last or RuntimeError("cannot start MJSQ proxy")


def _proxy_url(upstream):
    port = ensure_proxy()
    return _proxy_url_for(upstream, port)


# ============================== 站点会话 / 域名 / 会员令牌 ==============================
_STATE = {
    "base": "",
    "base_ts": 0.0,
    "token": "",
    "token_ts": 0.0,
    "filters": None,
    "filters_ts": 0.0,
    "home_list": [],
}
_LOCK = threading.RLock()
_SESSION = requests.Session()
_SESSION.headers.update({"User-Agent": UA})


def _headers(referer=None, token=None, json_body=False):
    h = {"User-Agent": UA, "Accept": "*/*"}
    if referer:
        h["Referer"] = referer
    if json_body:
        h["Content-Type"] = "application/json"
    if token:
        h["Authorization"] = "Bearer " + token
        h["X-Vip-Token"] = token
    return h


def _parse_meta(html):
    m = re.search(
        r'<meta[^>]+http-equiv=["\']?refresh["\']?[^>]*content=["\'][^"\']*url=([^"\'\s>]+)',
        html, re.I)
    if m:
        return m.group(1).strip()
    m = re.search(
        r'content=["\'][^"\']*url=([^"\'\s>]+)[^"\']*["\'][^>]*http-equiv=["\']?refresh',
        html, re.I)
    return m.group(1).strip() if m else ""


def _discover_base():
    # 先快速试常见可用镜像，避免每次首页都走发布页多跳
    for d in ("https://mjsqxx2.cyou", "https://mjsqxx9.cyou", "https://mjsqxx0.cyou"):
        try:
            r = requests.get(d + "/", headers={"User-Agent": UA}, timeout=5)
            if r.status_code == 200 and len(r.content) > 1000 and ("MJSQ" in r.text or "美姬" in r.text):
                return d
        except Exception:
            pass
    starts = [
        "https://mjsq.xxx/", "https://wkmjsq.com/",
        "https://lsp2.shop/", "https://lsp3.shop/", "https://lsp4.shop/", "https://lsp5.shop/",
    ]
    for start in starts:
        try:
            r = requests.get(start, headers={"User-Agent": UA}, timeout=8, allow_redirects=True)
            html = r.text or ""
            cand = _parse_meta(html)
            if cand:
                return cand.rstrip("/")
            m = re.search(r"openUrl\(['\"](\./[^'\"]+)['\"]\)", html)
            if m:
                try:
                    u = urllib.parse.urljoin(start, m.group(1))
                    r2 = requests.get(u, headers={"User-Agent": UA}, timeout=8)
                    cand = _parse_meta(r2.text or "")
                    if cand:
                        return cand.rstrip("/")
                except Exception:
                    pass
        except Exception:
            pass
    for d in ("https://mjsqxx2.cyou", "https://mjsqxx9.cyou", "https://mjsqxx0.cyou"):
        try:
            r = requests.get(d + "/", headers={"User-Agent": UA}, timeout=8)
            if r.status_code == 200 and len(r.content) > 1000:
                return d
        except Exception:
            pass
    return "https://mjsqxx2.cyou"


def _base():
    with _LOCK:
        now = time.time()
        if _STATE["base"] and now - _STATE["base_ts"] < 3600:
            return _STATE["base"]
        base = _discover_base()
        _STATE["base"] = base
        _STATE["base_ts"] = now
        return base


def _zbsign():
    base = _base()
    r = _SESSION.get(base + "/index.php/appapi/zbsign",
                     headers=_headers(referer=base + "/"), timeout=15)
    return r.json()


def _ensure_login():
    with _LOCK:
        base = _base()
        z = _zbsign()
        data = z.get("data") or {}
        if data.get("login") and data.get("embed"):
            return data["embed"]

        # 1) 一键注册，自动登录
        reg = None
        try:
            r = _SESSION.post(base + "/user/reg_quick.html", data={},
                              headers=_headers(referer=base + "/user/login.html"), timeout=15)
            reg = r.json()
        except Exception:
            pass
        if reg and reg.get("code") == 1 and (reg.get("data") or {}).get("user_name"):
            d = reg["data"]
            try:
                _SESSION.post(base + "/user/login.html",
                              data={"user_name": d["user_name"], "user_pwd": d["user_pwd"]},
                              headers=_headers(referer=base + "/user/login.html"), timeout=15)
            except Exception:
                pass
            z = _zbsign()
            data = z.get("data") or {}
            if data.get("login") and data.get("embed"):
                return data["embed"]

        # 2) 普通注册兜底
        uname = "mj" + os.urandom(3).hex()
        pwd = "Pw" + os.urandom(5).hex() + "9!"
        try:
            _SESSION.post(base + "/user/reg.html",
                          data={"user_name": uname, "user_pwd": pwd, "user_pwd2": pwd},
                          headers=_headers(referer=base + "/user/reg.html"), timeout=15)
            _SESSION.post(base + "/user/login.html",
                          data={"user_name": uname, "user_pwd": pwd},
                          headers=_headers(referer=base + "/user/login.html"), timeout=15)
        except Exception:
            pass
        z = _zbsign()
        data = z.get("data") or {}
        if data.get("login") and data.get("embed"):
            return data["embed"]
        raise RuntimeError("MJSQ 站点账号登录失败")


def _acquire_token(force=False):
    with _LOCK:
        if (not force and _STATE["token"] and
                time.time() - _STATE["token_ts"] < 3600):
            return _STATE["token"]
        base = _base()
        embed = _ensure_login()
        last = ""
        for gname in ("VIP", "VIP会员", "vip"):
            body = dict(embed)
            body["gname"] = gname
            r = _SESSION.post(base + "/zhibo/api/vip/embed", json=body,
                              headers=_headers(referer=base + "/", json_body=True), timeout=15)
            j = r.json()
            if j.get("c") == 0 and (j.get("d") or {}).get("token"):
                _STATE["token"] = j["d"]["token"]
                _STATE["token_ts"] = time.time()
                return _STATE["token"]
            last = j.get("m") or str(j)
            if j.get("c") == 4035:
                break
        raise RuntimeError("MJSQ 会员令牌获取失败: %s" % last)


def _zb_post(path, body, token=None, retry=True):
    base = _base()
    if token is None:
        token = _acquire_token()
    r = requests.post(base + path, json=body,
                      headers=_headers(referer=base + "/", token=token, json_body=True),
                      timeout=TIMEOUT)
    j = r.json()
    if retry and (j.get("c") == 4010 or j.get("vipRequired")):
        token = _acquire_token(force=True)
        r = requests.post(base + path, json=body,
                          headers=_headers(referer=base + "/", token=token, json_body=True),
                          timeout=TIMEOUT)
        j = r.json()
    return j


def _zb_list_body(niche, catkey, offset, limit, token=None):
    body = {"Niche": niche, "Offset": int(offset), "Limit": int(limit)}
    if catkey:
        body["CategoryKey"] = str(catkey)
    return _zb_post("/zhibo/api/drama/list", body, token=token)


def _zb_detail(niche, vid):
    body = {"VideoId": int(vid), "PlayListId": 0, "ChapterId": 0,
            "Force": True, "Niche": niche}
    return _zb_post("/zhibo/api/drama/detail", body)


def _zb_search(niche, key, offset, limit):
    body = {"Q": key, "Niche": niche, "Offset": int(offset), "Limit": int(limit)}
    return _zb_post("/zhibo/api/drama/search", body)


def _cms(params):
    base = _base()
    r = requests.get(base + CMS_API, params=params,
                     headers=_headers(referer=base + "/"), timeout=TIMEOUT)
    return r.json()


def _zb_filters_raw():
    if _STATE["filters"] is not None and time.time() - _STATE["filters_ts"] < 3600:
        return _STATE["filters"]
    token = _acquire_token()
    base = _base()

    def one(item):
        niche, _label = item
        body = {"Niche": niche, "Offset": 0, "Limit": 1}
        try:
            r = requests.post(base + "/zhibo/api/drama/list", json=body,
                              headers=_headers(referer=base + "/", token=token, json_body=True),
                              timeout=15)
            j = r.json()
            if j.get("c") != 0:
                return niche, None
            dd = j.get("d") or {}
            vals = []
            for c in dd.get("Categories") or []:
                key = str(c.get("key") or "")
                if key:
                    vals.append({"n": c.get("title") or key, "v": key})
            if not vals:
                return niche, None
            return niche, {"active": dd.get("ActiveKey"), "cats": vals}
        except Exception:
            return niche, None

    result = {}
    filter_items = [x for x in ZB_NICHES if x[0] in FILTER_NICHES]
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        for niche, info in ex.map(one, filter_items):
            if info:
                result[niche] = info
    _STATE["filters"] = result
    _STATE["filters_ts"] = time.time()
    return result


# ============================== 字段映射 ==============================
def _abs_pic(u):
    u = str(u or "").strip()
    if not u:
        return ""
    if u.startswith("//"):
        return "https:" + u
    if u.startswith("http"):
        return u
    return _base().rstrip("/") + (u if u.startswith("/") else "/" + u)


def _clean_text(s):
    return re.sub(r"<[^>]+>", " ", str(s or "")).strip()


def _cms_vod(it):
    vid = str(it.get("vod_id") or "")
    return {
        "vod_id": "cms_" + vid,
        "vod_name": it.get("vod_name") or "",
        "vod_pic": _abs_pic(it.get("vod_pic") or ""),
        "vod_remarks": it.get("vod_remarks") or "",
        "vod_year": str(it.get("vod_year") or ""),
        "vod_area": it.get("vod_area") or "",
        "vod_actor": it.get("vod_actor") or "",
        "vod_director": it.get("vod_director") or "",
        "vod_content": _clean_text(it.get("vod_content") or it.get("vod_blurb") or ""),
    }


def _zb_vod(niche, it):
    eid = str(it.get("Id") or it.get("VideoId") or "")
    eps = int(it.get("EpisodeCount") or 0)
    duration = int(it.get("Duration") or 0)
    if eps > 1:
        remark = "%d集" % eps
    elif duration:
        remark = "%d:%02d" % (duration // 60, duration % 60)
    else:
        remark = ""
    tags = it.get("Tags") or []
    return {
        "vod_id": "zb_%s_%s" % (niche, eid),
        "vod_name": it.get("Title") or "",
        "vod_pic": _abs_pic(it.get("Cover") or ""),
        "vod_remarks": remark,
        "vod_year": "",
        "vod_area": it.get("CategoryTitle") or "",
        "vod_actor": "",
        "vod_director": "",
        "vod_content": " / ".join(str(t) for t in tags),
    }


def _zb_detail_vod(niche, vid, j):
    dd = j.get("d") or {}
    video = dd.get("Video") or {}
    if not video:
        raise RuntimeError(j.get("m") or "详情为空")
    episodes = dd.get("Episodes") or []
    title = dd.get("CollectionTitle") or video.get("Title") or ""
    pic = _abs_pic(video.get("CoverUrl") or video.get("Cover") or "")
    desc = video.get("Desc") or ""
    tags = video.get("Tags") or []
    content = _clean_text(desc)
    if tags:
        content += ("\n标签：" + " / ".join(str(t) for t in tags))
    src = video.get("Source") or dd.get("Source") or ""
    if src:
        content += ("\n来源：" + str(src))
    if episodes:
        parts = []
        for i, ep in enumerate(episodes):
            eid = ep.get("Id") or ep.get("VideoId") or ""
            label = "第%s集" % (ep.get("EpisodeNo") or (i + 1))
            parts.append("%s$zb_%s_%s" % (label, niche, eid))
        play_url = "#".join(parts)
        remark = "%d集" % len(episodes)
    else:
        play_url = "正片$zb_%s_%s" % (niche, video.get("Id") or vid)
        duration = int(video.get("Duration") or 0)
        remark = "%d:%02d" % (duration // 60, duration % 60) if duration else ""
    return {
        "vod_id": "zb_%s_%s" % (niche, vid),
        "vod_name": title,
        "vod_pic": pic,
        "vod_remarks": remark,
        "vod_year": "",
        "vod_area": dd.get("Source") or "",
        "vod_actor": "",
        "vod_director": "",
        "vod_content": content.strip(),
        "vod_play_from": "MJSQ",
        "vod_play_url": play_url,
    }


def _cms_detail_vod(vid):
    j = _cms({"ac": "detail", "ids": vid})
    lst = j.get("list") or []
    if not lst:
        raise RuntimeError("CMS 详情为空")
    it = lst[0]
    vod = _cms_vod(it)
    vod["vod_id"] = "cms_" + str(it.get("vod_id") or vid)
    vod["vod_play_from"] = it.get("vod_play_from") or "CMS"
    vod["vod_play_url"] = it.get("vod_play_url") or ""
    return vod


# ============================== URL / 代理解析 ==============================
def _resolve_play_url(raw):
    raw = str(raw or "").strip()
    if not raw:
        return ""
    if raw.startswith("http"):
        return raw
    base = _base().rstrip("/")
    if raw.startswith("/zhibo/cdn/media"):
        q = urllib.parse.parse_qs(urllib.parse.urlparse(raw).query)
        u = (q.get("u") or [""])[0]
        if u.startswith("http"):
            return u
    if raw.startswith("/"):
        url = base + raw
    else:
        url = base + "/" + raw.lstrip("/")
    if "/zhibo/hls/" in url:
        token = _acquire_token()
        sep = "&" if "?" in url else "?"
        url += sep + urllib.parse.urlencode({"token": token, "q": "auto"})
    return url


def _m3u8_has_encrypted(text):
    for mark in ("/through/", "/pass/", "/rapid/", "/quick/"):
        if mark in text:
            return True
    return False


def _player_url_for_m3u8(url):
    """检测 HLS 是否含站点自定义加密分片；有则走本地代理解密。"""
    if not url or not url.startswith("http"):
        return url
    try:
        r = requests.get(url, headers=_headers(referer=_base() + "/"), timeout=12)
        if not r.ok:
            return url
        text = r.content.decode("utf-8", "ignore")
        if not text.startswith("#EXTM3U") and not _m3u8_has_encrypted(text):
            return url
        if _m3u8_has_encrypted(text):
            return _proxy_url(url)
        # master playlist：取第一个子清单再检测
        if "#EXT-X-STREAM-INF" in text:
            for line in text.splitlines():
                line = line.strip()
                if line and not line.startswith("#"):
                    child = urllib.parse.urljoin(url, line)
                    try:
                        r2 = requests.get(child, headers=_headers(referer=_base() + "/"), timeout=12)
                        if r2.ok and _m3u8_has_encrypted(r2.content.decode("utf-8", "ignore")):
                            return _proxy_url(url)
                    except Exception:
                        pass
                    break
    except Exception:
        pass
    return url


# ============================== 业务接口（返回 dict） ==============================
def _home_content():
    classes = []
    filters = {}
    home_list = []

    # CMS 分类 + 首页列表
    try:
        j = _cms({"ac": "list"})
        for c in j.get("class") or []:
            tid = str(c.get("type_id") or "")
            if tid:
                classes.append({"type_id": "cms_" + tid,
                                "type_name": "影片·" + (c.get("type_name") or tid)})
        for it in (j.get("list") or [])[:30]:
            home_list.append(_cms_vod(it))
        _STATE["home_list"] = list(home_list)
    except Exception:
        pass

    # zhibo 分区
    zf = {}
    if ENABLE_FILTERS:
        try:
            zf = _zb_filters_raw()
        except Exception:
            zf = {}
    for niche, label in ZB_NICHES:
        tid = "zb_" + niche
        classes.append({"type_id": tid, "type_name": label})
        info = zf.get(niche) if zf else None
        if info and info.get("cats"):
            filters[tid] = [{
                "key": "cat",
                "name": "分类",
                "init": info.get("active") or info["cats"][0]["v"],
                "value": info["cats"],
            }]

    return {"class": classes, "filters": filters, "list": home_list}


def _category_content(tid, pg=1, filter=None, extend=None):
    pg = max(1, int(pg or 1))
    tid = str(tid or "")
    try:
        if tid.startswith("cms_"):
            typ = tid[4:]
            j = _cms({"ac": "detail", "t": typ, "pg": pg})
            items = [_cms_vod(it) for it in (j.get("list") or [])]
            total = int(j.get("total") or 0)
            pagecount = int(j.get("pagecount") or pg)
            return {"page": pg, "pagecount": max(pagecount, 1) if total else pg,
                    "limit": int(j.get("limit") or CMS_PAGE_SIZE),
                    "total": total, "list": items}

        if tid.startswith("zb_"):
            niche = tid[3:]
            ext = extend
            if isinstance(ext, str) and ext.strip():
                try:
                    ext = json.loads(ext)
                except Exception:
                    ext = {}
            catkey = (ext or {}).get("cat") if isinstance(ext, dict) else None
            if not catkey and ENABLE_FILTERS:
                info = {}
                try:
                    info = (_zb_filters_raw() or {}).get(niche) or {}
                except Exception:
                    info = {}
                catkey = info.get("active") or ""
            j = _zb_list_body(niche, catkey, (pg - 1) * PAGE_SIZE, PAGE_SIZE)
            if j.get("c") != 0:
                raise RuntimeError(j.get("m") or "列表接口错误")
            dd = j.get("d") or {}
            if not catkey:
                catkey = dd.get("ActiveKey") or ""
            items = dd.get("List") or []
            total = 0
            for c in dd.get("Categories") or []:
                if str(c.get("key")) == str(catkey):
                    total = int(c.get("total") or 0)
                    if not items:
                        items = c.get("list") or []
            if not total:
                total = int(dd.get("ListTotal") or dd.get("Total") or 0)
            vlist = [_zb_vod(niche, it) for it in items]
            if total:
                pagecount = max(1, int(math.ceil(total / float(PAGE_SIZE))))
            else:
                pagecount = pg + 1 if len(vlist) >= PAGE_SIZE else pg
            return {"page": pg, "pagecount": pagecount, "limit": PAGE_SIZE,
                    "total": total or (len(vlist) and pagecount * PAGE_SIZE) or 0,
                    "list": vlist}
    except Exception as e:
        return {"page": pg, "pagecount": 1, "limit": PAGE_SIZE,
                "total": 0, "list": [], "msg": str(e)}
    return {"page": pg, "pagecount": 1, "limit": PAGE_SIZE, "total": 0, "list": []}


def _detail_content(ids):
    vod_id = str(ids[0] if isinstance(ids, (list, tuple)) else ids)
    try:
        if vod_id.startswith("cms_"):
            vod = _cms_detail_vod(vod_id[4:])
            return {"list": [vod]}
        if vod_id.startswith("zb_"):
            rest = vod_id[3:]
            if "_" not in rest:
                raise RuntimeError("bad zhibo id")
            niche, vid = rest.rsplit("_", 1)
            j = _zb_detail(niche, vid)
            if j.get("c") != 0:
                raise RuntimeError(j.get("m") or "详情接口错误")
            vod = _zb_detail_vod(niche, vid, j)
            return {"list": [vod]}
        # 纯数字默认按 CMS
        vod = _cms_detail_vod(vod_id)
        return {"list": [vod]}
    except Exception as e:
        return {"list": [], "msg": str(e)}


def _player_content(flag, pid, vipFlags=None):
    pid = str(pid or "")
    try:
        header = {"User-Agent": UA, "Referer": _base() + "/"}
        if pid.startswith("http"):
            url = _player_url_for_m3u8(pid)
            return {"parse": 0, "playUrl": "", "url": url, "header": header}
        if pid.startswith("cms_"):
            vod = _cms_detail_vod(pid[4:])
            raw = (vod.get("vod_play_url") or "").split("#")[0]
            u = raw.split("$", 1)[-1]
            url = _player_url_for_m3u8(_resolve_play_url(u))
            return {"parse": 0, "playUrl": "", "url": url, "header": header}
        if pid.startswith("zb_"):
            rest = pid[3:]
            if "_" not in rest:
                raise RuntimeError("bad zhibo id")
            niche, vid = rest.rsplit("_", 1)
            j = _zb_detail(niche, vid)
            if j.get("c") != 0:
                raise RuntimeError(j.get("m") or "详情接口错误")
            dd = j.get("d") or {}
            video = dd.get("Video") or {}
            raw = video.get("PlayUrl") or ""
            if not raw:
                raise RuntimeError("没有播放地址")
            url = _player_url_for_m3u8(_resolve_play_url(raw))
            return {"parse": 0, "playUrl": "", "url": url, "header": header}
        return {"parse": 1, "msg": "无法识别播放 ID"}
    except Exception as e:
        return {"parse": 1, "msg": str(e)}


def _search_content(key, quick=False, pg="1"):
    page = max(1, int(pg or 1))
    out = []
    seen = set()
    try:
        j = _cms({"ac": "detail", "wd": key, "pg": page})
        for it in j.get("list") or []:
            v = _cms_vod(it)
            if v["vod_id"] not in seen:
                seen.add(v["vod_id"])
                out.append(v)
    except Exception:
        pass
    niches = SEARCH_NICHES[:3] if quick else SEARCH_NICHES
    for niche in niches:
        try:
            j = _zb_search(niche, key, 0, 12)
            if j.get("c") != 0:
                continue
            for it in (j.get("d") or {}).get("List") or []:
                v = _zb_vod(niche, it)
                if v["vod_id"] not in seen:
                    seen.add(v["vod_id"])
                    out.append(v)
        except Exception:
            continue
    limit = 20 if quick else 60
    return {"list": out[:limit], "page": page,
            "pagecount": page + 1 if len(out) >= limit else page}


# ============================== TVBox 顶层函数（JSON 字符串） ==============================
def init(cfg):
    global PROXY_HOST, PROXY_BIND
    s = str(cfg or "").strip()
    try:
        if s.startswith("{"):
            j = json.loads(s)
            if j.get("base"):
                _STATE["base"] = str(j["base"]).rstrip("/")
                _STATE["base_ts"] = time.time()
            if j.get("proxy_host"):
                PROXY_HOST = str(j["proxy_host"])
                PROXY_BIND = str(j.get("proxy_bind") or "0.0.0.0")
        elif s.startswith("http"):
            u = urllib.parse.urlparse(s)
            host = u.hostname or ""
            try:
                if host in ("127.0.0.1", "localhost", "::1"):
                    PROXY_HOST = host
                    PROXY_BIND = "127.0.0.1"
                elif u.scheme == "http" and ipaddress.ip_address(host).is_private:
                    # 局域网 http.server 场景：TVBox 可访问同一台机器的局域网 IP
                    PROXY_HOST = host
                    PROXY_BIND = "0.0.0.0"
            except Exception:
                pass
    except Exception:
        pass
    return ""


def homeContent(filter=None):
    try:
        return json.dumps(_home_content(), ensure_ascii=False)
    except Exception as e:
        return json.dumps({"class": [], "filters": {}, "list": [], "msg": str(e)},
                          ensure_ascii=False)


def homeVideoContent():
    return json.dumps({"list": _STATE.get("home_list") or []}, ensure_ascii=False)


def categoryContent(tid, pg=1, filter=None, extend=None):
    return json.dumps(_category_content(tid, pg, filter, extend), ensure_ascii=False)


def detailContent(ids):
    return json.dumps(_detail_content(ids), ensure_ascii=False)


def playerContent(flag, pid, vipFlags=None):
    return json.dumps(_player_content(flag, pid, vipFlags), ensure_ascii=False)


def searchContent(key, quick=False, pg="1"):
    return json.dumps(_search_content(key, quick, pg), ensure_ascii=False)


# ============================== TVBox Spider 类兼容（部分壳使用类） ==============================
try:
    from base.spider import Spider as _BaseSpider
except Exception:
    _BaseSpider = object


class Spider(_BaseSpider):
    def init(self, extend=""):
        return init(extend)

    def getName(self):
        return "MJSQ"

    def homeContent(self, filter=False):
        return _home_content()

    def homeVideoContent(self):
        return {"list": _STATE.get("home_list") or []}

    def categoryContent(self, tid, pg, filter=False, extend=None):
        return _category_content(tid, pg, filter, extend)

    def detailContent(self, ids):
        return _detail_content(ids)

    def playerContent(self, flag, id, vipFlags=None):
        return _player_content(flag, id, vipFlags)

    def searchContent(self, key, quick=False, pg="1"):
        return _search_content(key, quick, pg)

    def isVideoFormat(self, url):
        return False

    def manualVideoCheck(self):
        return False


# ============================== 本地自测 ==============================
if __name__ == "__main__":
    print("== base ==", _base())
    h = _home_content()
    print("== home ==", "class", len(h.get("class") or []),
          "filters", len(h.get("filters") or {}), "list", len(h.get("list") or []))
    for c in (h.get("class") or [])[:8]:
        print("  ", c["type_id"], c["type_name"])
    c = _category_content("cms_1", 1)
    print("== cms_1 ==", len(c.get("list") or []), "pagecount", c.get("pagecount"))
    c = _category_content("zb_ai_drama", 1, extend={"cat": "646"})
    print("== zb_ai_drama ==", len(c.get("list") or []), "pagecount", c.get("pagecount"))
    if c.get("list"):
        print("  ", c["list"][0])
    d = _detail_content(["zb_ai_drama_834142"])
    print("== detail zb_ai_drama_834142 ==",
          json.dumps(d, ensure_ascii=False)[:500])
    d2 = _detail_content(["cms_194729"])
    print("== detail cms_194729 ==",
          json.dumps(d2, ensure_ascii=False)[:300])
    p = _player_content("", "zb_ai_drama_834142")
    print("== player zb_ai_drama_834142 ==", json.dumps(p, ensure_ascii=False)[:300])
    s = _search_content("女仆")
    print("== search 女仆 ==", len(s.get("list") or []),
          [v["vod_id"] for v in (s.get("list") or [])[:5]])
