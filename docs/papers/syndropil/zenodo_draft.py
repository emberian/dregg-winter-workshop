#!/usr/bin/env python3
"""Prepare a Zenodo draft from a deposition JSON object and two release files.

Offline preview (Python 3.9+, standard library):
    python3 zenodo_draft.py metadata.json paper.pdf sources.zip

For a draft already created on the web, use --existing ID instead of
--state. This checks the title and both files and fills version, language
and missing keywords only, preserving the enrolled author and rights.
Pass --upload to write, or --inspect for an authenticated read-only check.
Use --token-file ~/.zenodo-key for a local token instead of ZENODO_TOKEN.

To create an unpublished draft, supply a deposit:write-only ZENODO_TOKEN via
the environment and add --upload --state ~/paper-v1-draft.json. Keep that
state outside the release and rerun with the same arguments to resume. Use
one writer per draft. If creation was interrupted before its ID was saved,
inspect My uploads before starting again. Publication is separate in Zenodo.

API and metadata schema: https://developers.zenodo.org/#deposit
"""
import argparse
import fcntl
import hashlib
import http.client
import json
import os
import re
import sys
import uuid
from pathlib import Path

DEPOSITS = "/api/deposit/depositions"


def encode(obj):
    return json.dumps(obj, sort_keys=True, allow_nan=False).encode()


def prepare(metadata, paths):
    payload = json.loads(metadata.read_text(encoding="utf-8"))
    if not isinstance(payload, dict) or set(payload) != {"metadata"} or not isinstance(payload["metadata"], dict):
        raise ValueError('expected a JSON object with a single "metadata" object')
    fields = payload["metadata"]
    required = ["title", "description", "upload_type"]
    if fields.get("upload_type") == "publication":
        required.append("publication_type")
    if fields.get("access_right", "open") in ("open", "embargoed"):
        required.append("license")
    for key in required:
        if not isinstance(fields.get(key), str) or not fields[key].strip():
            raise ValueError(f"missing metadata.{key}")
    authors = fields.get("creators")
    if not isinstance(authors, list) or not authors or not all(
        isinstance(a, dict) and isinstance(a.get("name"), str) and a["name"].strip()
        for a in authors
    ):
        raise ValueError("expected metadata.creators with names")
    files = {}
    for path in paths:
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_. -]*", path.name):
            raise ValueError(f"choose a plain release filename for {path}")
        if not path.is_file() or not 0 < path.stat().st_size <= 100_000_000:
            raise ValueError(f"{path} must be a nonempty file up to 100 MB")
        # Use the same bytes for the preview, state fingerprint and upload.
        files[path.name] = path.read_bytes()
    if len(files) != 2:
        raise ValueError("the two release files must have distinct names")
    manifest = {
        "files": {name: hashlib.sha256(data).hexdigest() for name, data in files.items()},
        "metadata": hashlib.sha256(encode(payload)).hexdigest(),
    }
    return payload, files, manifest


def request(token, method, path, body=None, content_type="application/json"):
    # No redirects, credentials in URLs or server-provided destinations.
    conn = http.client.HTTPSConnection("zenodo.org", timeout=120)
    try:
        conn.request(method, path, body, headers={
            "User-Agent": "SyndropilDraft/1.0",
            "Authorization": "Bearer " + token,
            "Content-Type": content_type,
        })
        response = conn.getresponse()
        if response.status != (201 if method == "POST" else 200):
            raise ValueError(f"Zenodo {method} {path} returned HTTP {response.status}")
        return json.load(response)
    finally:
        conn.close()


def upload_file(token, endpoint, name, data):
    # Deposition files API, create only. No replace, edit or action calls.
    boundary = uuid.uuid4().hex
    header = (f'--{boundary}\r\nContent-Disposition: form-data; name="name"\r\n\r\n{name}\r\n'
              f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="{name}"\r\n'
              'Content-Type: application/octet-stream\r\n\r\n')
    body = header.encode() + data + f"\r\n--{boundary}--\r\n".encode()
    return request(token, "POST", endpoint, body, "multipart/form-data; boundary=" + boundary)


def verify(entry, files):
    name = entry.get("filename", entry.get("name"))
    if name not in files:
        raise ValueError(f"unexpected file in draft: {name}")
    checksum = hashlib.md5(files[name], usedforsecurity=False).hexdigest()
    if (entry.get("checksum") not in (checksum, "md5:" + checksum)
            or int(entry["filesize"]) != len(files[name])):
        raise ValueError(f"Zenodo checksum or size mismatch for {name}")
    return name


def stage(token, state, payload, files, manifest):
    # Claim the path before POST. A lost creation response leaves an empty
    # marker instead of silently creating another deposition on the next run.
    try:
        fd = os.open(state, os.O_CREAT | os.O_EXCL | os.O_RDWR, 0o600)
        new = True
    except FileExistsError:
        fd = os.open(state, os.O_RDWR | os.O_NOFOLLOW)
        new = False
    with os.fdopen(fd, "r+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if new:
            draft = request(token, "POST", DEPOSITS, encode(payload))
            saved = {"id": draft["id"], "manifest": manifest,
                     "remote_metadata": hashlib.sha256(encode(draft["metadata"])).hexdigest()}
            json.dump(saved, handle)
            handle.flush()
            os.fsync(fd)
        else:
            try:
                saved = json.load(handle)
            except ValueError:
                raise ValueError("creation uncertain, inspect Zenodo My uploads before retrying") from None
            if saved["manifest"] != manifest:
                raise ValueError("release inputs differ from the saved draft")
        number = saved["id"]
        if type(number) is not int or number <= 0:
            raise ValueError("invalid draft ID")
        print(f"Draft for review: https://zenodo.org/uploads/{number}", flush=True)
        endpoint = f"{DEPOSITS}/{number}"
        for name in [*files, None]:
            # Refresh before each write and verify the final draft as a whole.
            draft = request(token, "GET", endpoint)
            if (draft["id"] != number or draft["submitted"] is not False
                    or draft["state"] not in ("inprogress", "unsubmitted")):
                raise ValueError("expected the same unpublished draft")
            if hashlib.sha256(encode(draft["metadata"])).hexdigest() != saved["remote_metadata"]:
                raise ValueError("draft metadata has changed")
            present = {verify(item, files) for item in draft["files"]}
            if len(present) != len(draft["files"]):
                raise ValueError("duplicate file in draft")
            if name is None:
                if present != files.keys():
                    raise ValueError("draft file list incomplete")
            elif name not in present:
                entry = upload_file(token, endpoint + "/files", name, files[name])
                if verify(entry, files) != name:
                    raise ValueError("unexpected upload response")
        print("Verified both files. The draft remains unpublished.")


def existing(token, number, payload, files, write):
    """Update the optional fields of a known draft without creating a deposit."""
    if number <= 0:
        raise ValueError("invalid draft ID")
    endpoint = f"{DEPOSITS}/{number}"

    def fetch():
        record = request(token, "GET", endpoint)
        if (record["id"] != number or record["submitted"] is not False
                or record["state"] not in ("inprogress", "unsubmitted")):
            raise ValueError("not an unpublished draft")
        if (len(record["files"]) != len(files) or
                {verify(item, files) for item in record["files"]} != files.keys()):
            raise ValueError("expected the exact release file set")
        if record["metadata"].get("title") != payload["metadata"]["title"]:
            raise ValueError("draft title mismatch")
        return record["metadata"]

    original = fetch()
    updated = dict(original)
    target = payload["metadata"]
    for key in ("version", "language"):
        if target.get(key) and not original.get(key):
            updated[key] = target[key]
    tags = list(original.get("keywords") or [])
    for word in target.get("keywords", []):
        if word.casefold() not in {w.casefold() for w in tags}:
            tags.append(word)
    if tags:
        updated["keywords"] = tags
    changed = [k for k in updated if updated[k] != original.get(k)]
    print(f"Verified both files: https://zenodo.org/uploads/{number}")
    if not changed:
        print("Requested fields already present.")
        return
    print("Optional fields:", ", ".join(changed))
    if not write:
        print("Read-only inspection.")
        return
    # The legacy API accepts a replacement metadata object, not a patch.
    # Refuse concurrent changes observed between reads. Use a single writer.
    if fetch() != original:
        raise ValueError("draft changed during inspection")
    request(token, "PUT", endpoint, encode({"metadata": updated}))
    after = fetch()
    for key in set(changed) | {"creators", "license", "access_right", "description", "publication_date"}:
        if after.get(key) != updated.get(key):
            raise ValueError("check saved draft field: " + key)
    print("Verified draft metadata. Nothing published.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                     allow_abbrev=False)
    parser.add_argument("metadata", type=Path)
    parser.add_argument("files", nargs=2, type=Path)
    parser.add_argument("--upload", action="store_true", help="create or resume an unpublished draft")
    parser.add_argument("--state", type=Path, help="local draft state for creation or resumption")
    parser.add_argument("--token-file", type=Path, help="file containing a Zenodo API token (default uses ZENODO_TOKEN)")
    parser.add_argument("--existing", type=int, metavar="ID", help="existing draft, never create another")
    parser.add_argument("--inspect", action="store_true", help="check an existing draft without writing")
    args = parser.parse_args(argv)
    if args.existing is not None and args.state is not None:
        parser.error("--existing and --state are mutually exclusive")
    if args.inspect and (args.upload or args.existing is None):
        parser.error("--inspect requires --existing and excludes --upload")
    payload, files, manifest = prepare(args.metadata, args.files)
    print(json.dumps({"deposit": payload, "sha256": manifest}, ensure_ascii=False, indent=2))
    if not (args.upload or args.inspect):
        print("Offline preview. No draft created.")
        return
    if args.existing is None and not args.state:
        parser.error("--upload requires --state")
    token = (args.token_file.expanduser().read_text(encoding="utf-8")
             if args.token_file else os.environ.get("ZENODO_TOKEN", "")).strip()
    if not token or not token.isascii() or not token.isprintable():
        parser.error("use --token-file or ZENODO_TOKEN with scope deposit:write only")
    if args.existing is not None:
        return existing(token, args.existing, payload, files, args.upload)
    stage(token, args.state, payload, files, manifest)


if __name__ == "__main__":
    try:
        main()
    except (OSError, http.client.HTTPException, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Draft preparation stopped: {exc}")
