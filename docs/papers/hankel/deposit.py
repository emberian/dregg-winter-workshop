"""Local-only reproduction pack. No credentials, Zenodo record or upload."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from collect import HERE, ROOT, collect

NAME = "hankel-challenges-v0.1.0"

def main():
    out = ROOT / "output" / "pdf" / NAME
    out.mkdir(exist_ok=True, parents=True)
    paper = out / (NAME + ".pdf")
    archive = out / (NAME + "-source.zip")
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / NAME
        collect(src)
        run(["typst", "compile", "--jobs", "2", "main.typ", paper], cwd=src, check=True)
        with ZipFile(archive, "w", compression=ZIP_DEFLATED) as bundle:
            for f in sorted(src.rglob("*")):
                if not f.is_file():
                    continue
                info = ZipInfo(f.relative_to(tmp).as_posix(), (2026,12,15,12,0,0))
                info.external_attr = 0o100644 << 16
                bundle.writestr(info, f.read_bytes(), compress_type=ZIP_DEFLATED)
        with ZipFile(archive) as bundle:
            if bundle.testzip() is not None:
                raise RuntimeError("damaged source archive")
    sums = [sha256(f.read_bytes()).hexdigest() + "  " + f.name for f in (paper, archive)]
    (out / "SHA256SUMS").write_text("\n".join(sums)+"\n")
    (out / "deposit-notes.md").write_bytes((HERE / "deposit-notes.md").read_bytes())
    print(out)
    print("\n".join(sums))

if __name__ == "__main__":
    main()
