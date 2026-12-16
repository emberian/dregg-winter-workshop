#!/usr/bin/env python3
import http.server, mimetypes, os, time, urllib.error, urllib.request

ROOT = "/opt/dreggfi-demo"
UPSTREAM = "http://100.64.0.2:47920"
LAB = "http://127.0.0.1:47923"
OFFER = "http://100.64.0.1:47924/v1/inference/offer"
ETH_OFFER = "http://100.64.0.1:47925/v1/eth/inference/offer"
OFFERS = {"/v1/inference/offer": OFFER, "/v1/eth/inference/offer": ETH_OFFER}
ETH_ACTIVITY = "/var/lib/dreggfi-eth-activity/feed.json"
SETTLEMENT = {"/v1/intent/swap", "/v1/relay/joinsplit"}
LAB_ENDPOINTS = {"/v1/lab/catalog", "/v1/lab/market/run", "/v1/lab/projection/run", "/v1/lab/tab/run"}
MODEL_FILES = {
    "/models/ternary-bonsai-2-2b.gguf": "Ternary-Bonsai-2-2B-PTQ1_0.gguf",
    "/models/LICENSE": "LICENSE",
    "/models/NOTICE.txt": "NOTICE.txt",
}


def upstream(path):
    # Only these bounded exercises and their catalog use the lab process.
    # The wallet, all signing and the existing naming state stay on hbox.
    return LAB if path.partition("?")[0] in LAB_ENDPOINTS else UPSTREAM


CHUNK = 64 * 1024
MAX_BODY = 8 * 1024 * 1024
mimetypes.add_type("application/wasm", ".wasm")
mimetypes.add_type("text/javascript", ".js")

class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def log_message(self, fmt, *args):
        pass

    def _model(self, offer=None):
        try:
            url = offer or "http://100.64.0.1:47922/status"
            with urllib.request.urlopen(url, timeout=3) as resp:
                data = resp.read(4097)
                if resp.status != 200 or len(data) > 4096:
                    raise ValueError()
        except (OSError, ValueError, http.client.HTTPException):
            data = (b'{"version":1,"available":false}' if offer
                    else b'{"phase":"unavailable","ready":false}')
        self.send_response(200)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def _proxy(self):
        # The upstream accepts a single length-delimited request body.
        lengths = self.headers.get_all("Content-Length", [])
        raw = lengths[0].strip() if lengths else "0"
        if "Transfer-Encoding" in self.headers or len(lengths) > 1 or not (raw.isascii() and raw.isdecimal()):
            self.close_connection = True
            self.send_error(400, "Expected a single decimal Content-Length")
            return
        raw = raw.lstrip("0") or "0"
        if len(raw) > len(str(MAX_BODY)) or int(raw) > MAX_BODY:
            self.close_connection = True
            self.send_error(413, "Payload Too Large")
            return
        clen = int(raw)
        body = self.rfile.read(clen) if clen else None
        if clen and len(body) != clen:
            self.close_connection = True
            self.send_error(400, "Incomplete request body")
            return
        req = urllib.request.Request(
            upstream(self.path) + self.path,
            data=body,
            method=self.command,
            headers={"Content-Type": self.headers.get("Content-Type", "application/json"), "Accept": "application/json"},
        )
        try:
            slow = self.command == "POST" and self.path.partition("?")[0] in SETTLEMENT
            resp = urllib.request.urlopen(req, timeout=900 if slow else 180)
        except urllib.error.HTTPError as error:
            resp = error
        except (OSError, ValueError, http.client.HTTPException):
            msg = b'{"error":"upstream_unreachable"}'
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(msg)))
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(msg)
            return

        # urllib decodes chunked responses. Delimit unknown lengths by EOF.
        with resp:
            size = resp.headers.get("Content-Length", "")
            known = "Transfer-Encoding" not in resp.headers and size.isascii() and size.isdecimal()
            self.send_response(resp.getcode())
            self.send_header("Content-Type", resp.headers.get("Content-Type", "application/json"))
            if known:
                self.send_header("Content-Length", size)
            else:
                self.close_connection = True
                self.send_header("Connection", "close")
            self.end_headers()
            if self.command == "HEAD":
                return
            sent = 0
            try:
                while chunk := resp.read1(CHUNK):
                    self.wfile.write(chunk)
                    sent += len(chunk)
                if known and str(sent) != (size.lstrip("0") or "0"):
                    self.close_connection = True
            except (OSError, http.client.HTTPException):
                # The response headers have already gone out. Do not append a 502.
                self.close_connection = True

    def _serve_static(self):
        path = self.path.split("?", 1)[0].split("#", 1)[0]
        if path == "/flappy" or path == "/map":
            self.send_response(301)
            self.send_header("Location", path + "/")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if path.startswith("/models/"):
            if path not in MODEL_FILES:
                self.send_error(404, "Not Found")
                return
            base = os.path.join(ROOT, "models-ptq1-0")
            sub = MODEL_FILES[path]
        elif path.startswith("/flappy/"):
            sub = path[len("/flappy/"):] or "index.html"
            base = os.path.join(ROOT, "flappy")
        elif path.startswith("/map/"):
            sub = path[len("/map/"):] or "index.html"
            base = os.path.join(ROOT, "map")
        else:
            sub = path.lstrip("/") or "index.html"
            base = os.path.join(ROOT, "web")
        full = os.path.realpath(os.path.join(base, sub))
        if not full.startswith(os.path.realpath(base) + os.sep) and full != os.path.realpath(base):
            self.send_error(403, "Forbidden")
            return
        if os.path.isdir(full):
            full = os.path.join(full, "index.html")
        if not os.path.isfile(full):
            self.send_error(404, "Not Found")
            return
        ctype = "text/plain" if path == "/models/LICENSE" else mimetypes.guess_type(full)[0] or "application/octet-stream"
        with open(full, "rb") as src:
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(os.fstat(src.fileno()).st_size))
            cache = "public, max-age=300" if full.endswith(".wasm") else "no-cache"
            self.send_header("Cache-Control", "no-store" if path in MODEL_FILES else cache)
            self.end_headers()
            if self.command != "HEAD":
                while chunk := src.read(CHUNK):
                    self.wfile.write(chunk)

    def do_GET(self):
        if self.path.partition("?")[0] == "/v1/eth/activity":
            try:
                with open(ETH_ACTIVITY, "rb") as f:
                    if not 0 <= time.time() - os.fstat(f.fileno()).st_mtime < 180:
                        raise ValueError()
                    data = f.read(256 * 1024)
                    if not data or f.read(1):
                        raise ValueError()
            except (OSError, ValueError):
                self.send_error(503, "Sepolia history is unavailable")
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(data)
            return
        offer = OFFERS.get(self.path.partition("?")[0])
        if offer:
            return self._model(offer)
        if self.path.startswith("/v1/eth/"):
            self.send_error(404)
            return
        if self.path.partition("?")[0] == "/v1/inference/status":
            return self._model()
        if self.path.startswith("/v1/"):
            self._proxy()
        else:
            self._serve_static()

    def do_HEAD(self):
        self.do_GET()

    def do_POST(self):
        if self.path.startswith(("/v1/payword/", "/v1/inference/", "/v1/eth/")):
            self.close_connection = True
            self.send_error(410, "Use the native paid client")
            return
        if self.path.startswith("/v1/"):
            self._proxy()
        else:
            self.send_error(405, "Method Not Allowed")

if __name__ == "__main__":
    srv = http.server.ThreadingHTTPServer(("10.10.1.10", 47921), Handler)
    srv.serve_forever()
