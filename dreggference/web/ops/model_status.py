"""Public demo only. Report the local GGUF and an opt-in demo client's heartbeat."""
import hashlib
import json
import os
import time
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

GGUF = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa"
ROOT = "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e"
MODEL = "Ternary-Bonsai-2-2B"
PHASES = {"loading", "approval", "funding", "ready", "awaiting_ack", "proving", "exhausted", "expired", "error", "offline"}


def heartbeat(path, now):
    try:
        with path.open("rb") as stream:
            data = stream.read(4097)
        if len(data) > 4096:
            return {}
        s = json.loads(data)
        phase, used, cap, stamp = (s[key] for key in ("phase", "verified_ticks", "max_ticks", "updated_unix_s"))
        if (s["model"] == MODEL and s["model_commitment"] == ROOT
                and phase in PHASES and s["ready"] is (phase == "ready")
                and all(type(x) is int for x in (used, cap, stamp))
                and 0 <= used <= cap <= 16 and 0 <= now - stamp <= 60):
            return dict(model=MODEL, model_commitment=ROOT, ready=s["ready"], phase=phase,
                        verified_ticks=used, max_ticks=cap, updated_unix_s=stamp)
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        pass
    return {}


class Model:
    def __init__(self, path):
        self.path = path
        self.checked = None

    def present(self):
        try:
            st = self.path.stat()
            key = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
            if self.checked != key:
                with self.path.open("rb") as f:
                    h = hashlib.sha256()
                    for block in iter(lambda: f.read(1048576), b""):
                        h.update(block)
                if h.hexdigest() != GGUF or self.path.stat().st_ctime_ns != st.st_ctime_ns:
                    return False
                self.checked = key
            return True
        except OSError:
            return False


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path != "/status":
            self.send_error(404)
            return
        result = dict(ready=False, phase="unavailable", checked_unix_s=int(time.time()))
        if model.present():
            result.update(gguf_sha256=GGUF)
            result.update(heartbeat(public_session, int(time.time())))
        body = json.dumps(result).encode()
        self.send_response(200)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


class PrivateServer(HTTPServer):
    def verify_request(self, request, client_address):
        request.settimeout(3)
        return client_address[0] == os.environ["DEMO_GATEWAY"]


if __name__ == "__main__":
    model = Model(Path(os.environ["DREGG_BONSAI_2B_GGUF"]))
    public_session = Path(os.environ["DEMO_PUBLIC_STATUS"])
    PrivateServer((os.environ["DEMO_BIND"], 47922), Handler).serve_forever()
