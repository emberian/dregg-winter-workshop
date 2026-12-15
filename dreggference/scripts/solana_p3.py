"""Prepare read-only LiteSVM meter fixtures from p3_wrapper exports."""
import argparse
import subprocess
import p3_transcript
from pathlib import Path
import p3_fold
import p3_merkle


def export(path, out):
    out.mkdir(parents=True, exist_ok=True)
    print(path.name)
    def read(name):
        return (path / (name + '.bin')).read_bytes()

    # Freeze the two 23/5/4/2 packet shapes while EVM experiments evolve.
    # cast runs offline. The subject digest covers the complete public packet.
    subject = subprocess.check_output(
        ["cast", "keccak"], input="0x" + read("packet").hex(), text=True)
    selector = subprocess.check_output(
        ["cast", "sig", "verifyProductTable()"], text=True)
    wire = bytearray(bytes.fromhex(selector.strip()[2:] + subject.strip()[2:]))
    wire += read("tree0-root") + read("sumcheck")
    assert len(wire) == 1364
    words = path.name.endswith("-words")
    for name, size in p3_transcript.WIRE[2:]:
        if words and name == "tensor":
            continue
        data = read(name)
        assert len(data) == size
        wire += data
    assert len(wire) == (3084 if words else 4620)
    for part in ("rows", "siblings"):
        for i in range(3):
            wire += read(f"tree{i}-{part}")
    (out/'decision.bin').write_bytes(wire)
    transcript = (path/'draws.bin').read_bytes()
    data = p3_fold.payload(path, transcript)
    p3_fold.check_final(path, data)
    folded, selectors = zip(*p3_fold.readings(data))
    trailer = (path/'final-poly.bin').read_bytes()
    trailer += b''.join(x.to_bytes(24, 'little') for x in folded)
    trailer += b''.join(x.to_bytes(8, 'little') for row in selectors for x in row)
    assert len(trailer) == 768+96*24+948*8
    (out/'fold.bin').write_bytes(data+trailer)
    frames, parts = p3_merkle.frames(path)
    for i, (_, n, width) in enumerate(p3_merkle.SHAPE):
        start = parts[i, 'root']
        end = parts.get((i+1, 'siblings'), len(frames))
        frame = frames[start:start+32+n*(width+4)] + frames[parts[i, 'siblings']:end]
        (out/f'merkle{i}.bin').write_bytes(frame)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    export(args.source, args.out)
