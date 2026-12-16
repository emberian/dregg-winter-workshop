"""In-memory gateway checks. No listener or upstream required."""
from email.message import Message
from io import BytesIO
from unittest import TestCase, main
from unittest.mock import patch
from urllib.error import HTTPError

from gateway import CHUNK, Handler, MAX_BODY, LAB, UPSTREAM, upstream


class Response(BytesIO):
    def __init__(self, body, **headers):
        super().__init__(body)
        self.headers = Message()
        for key, value in headers.items():
            self.headers[key] = value
        self.reads = []

    def getcode(self):
        return 200

    def read1(self, size):
        self.reads.append(size)
        return super().read1(size)


class GatewayTest(TestCase):
    def test_public_exercises(self):
        for route in ("catalog", "market/run", "projection/run", "tab/run"):
            self.assertEqual(upstream("/v1/lab/" + route + "?v=1"), LAB)
        for path in ("/v1/lab/naming/register", "/v1/status", "/v1/sync", "/v1/lab/lair/step",
                     "/v1/lab/tab/run-extra", "/v1/swap?next=/v1/lab/market/run"):
            self.assertEqual(upstream(path), UPSTREAM)

    def setUp(self):
        upstream = patch("gateway.urllib.request.urlopen")
        self.open = upstream.start()
        self.addCleanup(upstream.stop)

    def proxy(self, headers=(), body=b"", method="POST"):
        h = object.__new__(Handler)
        h.command, h.path = method, "/v1/lab/poa/step"
        h.close_connection, h.request_version = False, "HTTP/1.1"
        h.requestline, h.headers = method, Message()
        for name, value in headers:
            h.headers[name] = value
        h.rfile, h.wfile = BytesIO(body), BytesIO()
        h._proxy()
        head, payload = h.wfile.getvalue().split(b"\r\n\r\n", 1)
        return h.close_connection, head, payload

    def test_client_errors(self):
        for headers, status in [
            ([("Content-Length", "nope")], 400),
            ([("Content-Length", "1")] * 2, 400),
            ([("Transfer-Encoding", "chunked")], 400),
            ([("Content-Length", "1")], 400),
            ([("Content-Length", str(MAX_BODY + 1))], 413),
        ]:
            closed, head, _ = self.proxy(headers)
            self.assertTrue(closed)
            self.assertIn(str(status).encode(), head)
        self.open.assert_not_called()

    def test_streaming(self):
        data = b"x" * (2 * CHUNK + 15)
        for status in (200, 409):
            resp = Response(data, **{"Content-Length": str(len(data))})
            self.open.return_value = resp
            if status == 409:
                self.open.side_effect = HTTPError("", status, "Conflict", resp.headers, resp)
            closed, head, body = self.proxy([("Content-Length", "2")], b"{}")
            self.assertEqual(self.open.call_args.args[0].data, b"{}")
            self.assertFalse(closed)
            self.assertIn(str(status).encode(), head)
            self.assertEqual(body, data)
            self.assertEqual(resp.reads, [CHUNK] * 4)
            self.assertTrue(resp.closed)

    def test_head_and_partial(self):
        resp = self.open.return_value = Response(b"", **{"Content-Length": "50"})
        closed, head, data = self.proxy(method="HEAD")
        self.assertIn(b"Content-Length: 50", head)
        self.assertFalse(closed)
        self.assertEqual((data, resp.reads), (b"", []))
        for headers in ({}, {"Content-Length": "50"}):
            self.open.return_value = Response(b"partial", **headers)
            closed, _, data = self.proxy()
            self.assertTrue(closed)
            self.assertEqual(data, b"partial")


if __name__ == "__main__":
    main()
