"""Run offline with python3 -B test_draft.py."""
import hashlib
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import zenodo_draft as zd


class DraftTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.metadata, self.paper, self.source, self.state = [
            Path(temp.name) / name for name in ("meta.json", "paper.pdf", "code.zip", "state.json")]
        self.paper.write_bytes(b"PDF")
        self.source.write_bytes(b"ZIP")
        self.fields = dict(title="Example", description="Text", upload_type="publication",
                           publication_type="preprint", license="cc-by-4.0", creators=[dict(name="Doe, Jane")])
        self.metadata.write_text(json.dumps({"metadata": self.fields}))
        self.args = [str(self.metadata), str(self.paper), str(self.source)]
        self.remote = dict(id=42, submitted=False, state="unsubmitted", metadata=self.fields, files=[])
        self.writes = []
        self.out = io.StringIO()
        for ctx in (patch.object(zd.http.client, "HTTPSConnection", side_effect=AssertionError),
                    patch.object(zd.os, "environ", {"ZENODO_TOKEN": "mock-only"}),
                    redirect_stdout(self.out)):
            ctx.__enter__()
            self.addCleanup(ctx.__exit__, None, None, None)
        api = patch.object(zd, "request", side_effect=self.respond)
        self.request = api.start()
        self.addCleanup(api.stop)

    def respond(self, token, method, path, body=None, kind=None):
        self.assertEqual(token, "mock-only")
        if method == "GET":
            self.assertEqual(path, zd.DEPOSITS + "/42")
            return self.remote
        self.assertEqual(method, "POST")
        self.writes.append(path)
        if path == zd.DEPOSITS:
            self.assertEqual(json.loads(body), {"metadata": self.fields})
            return self.remote
        self.assertEqual(path, zd.DEPOSITS + "/42/files")
        self.assertEqual(json.loads(self.state.read_text())["id"], 42)
        self.assertTrue(kind.startswith("multipart/form-data; boundary="))
        file = (self.paper, self.source)[len(self.remote["files"])]
        self.assertIn(f'filename="{file.name}"'.encode(), body)
        self.assertIn(b"\r\n\r\n" + file.read_bytes() + b"\r\n", body)
        item = dict(filename=file.name, filesize=file.stat().st_size,
                    checksum=hashlib.md5(file.read_bytes()).hexdigest())
        self.remote["files"].append(item)
        return item

    def upload(self):
        zd.main(self.args + ["--upload", "--state", str(self.state)])

    def existing_fixture(self):
        self.upload()
        self.remote["metadata"]["creators"] = [{"name":"Author, Original", "orcid":"fixture"}]
        self.remote["metadata"]["keywords"] = ["Existing"]
        shadow = dict(self.fields, access_right="closed", version="0.1", language="eng",
                      keywords=["existing", "new"])
        self.metadata.write_text(json.dumps({"metadata":shadow}))
        self.request.reset_mock()
        self.writes.clear()

    def test_web_draft(self):
        self.existing_fixture()
        def api(token, method, path, body=None):
            self.assertEqual(path,zd.DEPOSITS+"/42")
            if method=="PUT":
                self.remote["metadata"]=json.loads(body)["metadata"]
            else:
                self.assertEqual(method,"GET")
            return self.remote
        self.request.side_effect=api
        for op in ["--inspect", "--upload", "--upload"]:
            zd.main(self.args + ["--existing","42",op])
            if op=="--inspect":
                self.assertNotIn("version",self.remote["metadata"])
        self.assertEqual(sum(c.args[1]=="PUT" for c in self.request.call_args_list),1)
        self.assertEqual(self.remote["metadata"]["keywords"],["Existing","new"])
        self.assertEqual(self.remote["metadata"]["creators"][0]["orcid"],"fixture")
        self.assertEqual(self.remote["metadata"]["license"],"cc-by-4.0")
        self.assertNotIn("access_right",self.remote["metadata"])

    def test_wrong_draft_refused(self):
        self.existing_fixture()
        for key, wrong in [("submitted", True), ("files", []), ("id", 43)]:
            with patch.dict(self.remote,{key:wrong}),self.assertRaises(ValueError):
                zd.main(self.args + ["--existing","42","--upload"])
        self.assertTrue(all(c.args[1]=="GET" for c in self.request.call_args_list))

    def test_offline(self):
        with patch.object(zd.os, "environ", {}):
            zd.main(self.args)
        self.assertIn(hashlib.sha256(b"PDF").hexdigest(), self.out.getvalue())
        self.request.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_token_file(self):
        token_path = self.state.with_name("token")
        token_path.write_text("mock-only\n")
        with patch.object(zd.os, "environ", {}):
            zd.main(self.args + ["--token-file", str(token_path), "--upload", "--state", str(self.state)])
        self.assertNotIn("mock-only", self.state.read_text() + self.out.getvalue())

    def test_reject_invalid_inputs_before_creation(self):
        self.args[-1] = self.args[1]
        with self.assertRaisesRegex(ValueError, "distinct"):
            self.upload()
        self.metadata.write_text(json.dumps(self.fields))
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.upload()
        self.request.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_resume_after_lost_file_reply(self):
        def lost(*args):
            entry = self.respond(*args)
            if self.remote["files"]:
                raise TimeoutError
            return entry
        self.request.side_effect = lost
        with self.assertRaises(TimeoutError):
            self.upload()
        self.request.side_effect = self.respond
        self.upload()
        self.upload()
        self.assertEqual(self.writes, [zd.DEPOSITS] + [zd.DEPOSITS + "/42/files"] * 2)
        self.assertNotIn("mock-only", self.state.read_text() + self.out.getvalue())

    def test_lost_creation_reply(self):
        self.request.side_effect = TimeoutError
        with self.assertRaises(TimeoutError):
            self.upload()
        with self.assertRaisesRegex(ValueError, "creation uncertain"):
            self.upload()
        self.request.assert_called_once()

    def test_detect_remote_changes_before_any_new_upload(self):
        self.upload()
        self.remote["files"].pop(0)
        self.remote["files"][0]["checksum"] = "bad"
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.upload()
        self.remote["submitted"] = True
        with self.assertRaisesRegex(ValueError, "unpublished"):
            self.upload()
        self.remote.update(submitted=False, metadata={})
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.upload()
        self.assertEqual(len(self.writes), 3)

    def test_changed_local_bytes(self):
        self.upload()
        self.request.reset_mock()
        self.source.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "inputs differ"):
            self.upload()
        self.request.assert_not_called()


class TransportTest(unittest.TestCase):
    @patch.object(zd.http.client, "HTTPSConnection")
    def test_do_not_follow_redirect(self, connection):
        client = connection.return_value
        client.getresponse.return_value.status = 307
        with self.assertRaisesRegex(ValueError, "HTTP 307"):
            zd.request("mock-only", "POST", zd.DEPOSITS, b"{}")
        connection.assert_called_once_with("zenodo.org", timeout=120)
        client.request.assert_called_once()
        self.assertEqual(client.request.call_args.args[1], "/api/deposit/depositions")
        self.assertEqual(client.request.call_args.kwargs["headers"]["Authorization"], "Bearer mock-only")
        client.close.assert_called_once()


if __name__ == "__main__":
    unittest.main()
