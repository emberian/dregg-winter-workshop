#!/usr/bin/env python3
import http.server, mimetypes, os, urllib.error, urllib.request

ROOT = "/opt/dreggfi-demo"
UPSTREAM = "http://100.64.0.2:47920"
MAX_BODY = 8 * 1024 * 1024
mimetypes.add_type("application/wasm", ".wasm")
mimetypes.add_type("text/javascript", ".js")

class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def log_message(self, fmt, *args):
        pass

    def _model(self):
        try:
            with urllib.request.urlopen("http://100.64.0.1:47922/status", timeout=3) as resp:
                data = resp.read(4097)
                if resp.status != 200 or len(data) > 4096:
                    raise ValueError()
        except (OSError, ValueError, http.client.HTTPException):
            data = b'{"phase":"unavailable","ready":false}'
        self.send_response(200)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def _proxy(self):
        clen = int(self.headers.get("Content-Length", "0") or "0")
        if clen < 0 or clen > MAX_BODY:
            self.send_error(413, "Payload Too Large")
            return
        body = self.rfile.read(clen) if clen > 0 else None
        req = urllib.request.Request(
            UPSTREAM + self.path,
            data=body,
            method=self.command,
            headers={"Content-Type": self.headers.get("Content-Type", "application/json"), "Accept": "application/json"},
        )
        try:
            with urllib.request.urlopen(req, timeout=180) as resp:
                data = resp.read()
                self.send_response(resp.status)
                self.send_header("Content-Type", resp.headers.get("Content-Type", "application/json"))
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(data)
        except urllib.error.HTTPError as e:
            data = e.read()
            self.send_response(e.code)
            self.send_header("Content-Type", e.headers.get("Content-Type", "application/json"))
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(data)
        except Exception as e:
            msg = (f"{{\"error\":\"upstream_unreachable\",\"detail\":\"{str(e)}\"}}").encode()
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(msg)))
            self.end_headers()
            self.wfile.write(msg)

    def _serve_static(self):
        path = self.path.split("?", 1)[0].split("#", 1)[0]
        if path == "/flappy" or path == "/map":
            self.send_response(301)
            self.send_header("Location", path + "/")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if path.startswith("/flappy/"):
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
        ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
        data = open(full, "rb").read()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "public, max-age=300" if full.endswith(".wasm") else "no-cache")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def do_GET(self):
        if self.path.partition("?")[0] == "/v1/inference/status":
            return self._model()
        if self.path.startswith("/v1/"):
            self._proxy()
        else:
            self._serve_static()

    def do_HEAD(self):
        self.do_GET()

    def do_POST(self):
        if self.path.startswith(("/v1/payword/", "/v1/inference/")):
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
