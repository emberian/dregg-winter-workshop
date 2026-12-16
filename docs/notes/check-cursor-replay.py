"""Offline differential for CursorReplay.lean, from the workshop root.

Set WIRE_RLIB to a warm dreggference_wire rlib built with fill-evidence
or alloc and rustc matching the workspace. Requires Foundry cast and elan.
Use python3 -B docs/notes/check-cursor-replay.py from the workshop root.
Descendants are synthetic. Only the queried V5 receipt is from Osaka.
"""
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
notes = root / "docs/notes"
fixture = root / "dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence"
sys.path.insert(0, str(root / "dreggference/scripts"))
from solana_fill_evidence import number, rlp


def take(b):
    if b[0] < 128:
        return b[:1], b[1:]
    n = b[0] - (192 if b[0] >= 192 else 128)
    b = b[1:]
    if n > 55:
        width = n - 55
        n, b = int.from_bytes(b[:width], "big"), b[width:]
    return b[:n], b[n:]


def items(b):
    body, tail = take(b)
    assert not tail
    while body:
        value, body = take(body)
        yield value


def num(b):
    return int.from_bytes(b, "big")


def header(b):
    f = list(items(b))
    digest = sp.check_output(["cast", "keccak", "0x" + b.hex()], text=True).strip()
    return f"⟨{digest}, {num(f[0])}, {num(f[8])}, {num(f[11])}, {len(b)}⟩", bytes.fromhex(digest[2:])


probe = r"""
use dreggference_wire::solana_fill::evidence::{self, Checkpoint, history::Cursor};
use std::{fs::read, env::args};
fn main() {
    let dir = std::path::PathBuf::from(args().nth(1).unwrap());
    let load = |s| read(dir.join(s)).unwrap();
    let pin = Checkpoint::decode(&load("tip")).unwrap();
    let proof = load("proof");
    let start = Cursor::new([9;32], pin);
    let all = load("all");
    let finish = start.advance(&all).unwrap();
    finish.check_target(&proof).unwrap();
    assert_eq!(evidence::verify(&finish.pin, &proof).unwrap().index, 5);
    assert!(finish.advance(&all).is_err());
    let mut c = start;
    let mut used = 0;
    for i in 0..64 {
        let h = read(dir.join(i.to_string())).unwrap();
        used += h.len();
        c = c.advance(&h).unwrap();
        let b = c.encode();
        let resumed = Cursor::decode(&b).unwrap();
        assert_eq!(resumed, c);
        let end = if used == all.len() { resumed } else { resumed.advance(&all[used..]).unwrap() };
        assert_eq!(end, finish);
        println!("{}", b.iter().map(|x| format!("{x:02x}")).collect::<String>());
        assert_eq!(c.check_target(&proof).is_ok(), i == 63);
    }
    assert_eq!(finish, c);
    for range in [132..140, 140..148, 40..72] {
        let mut damaged = c.encode();
        damaged[range].fill(0);
        assert!(Cursor::decode(&damaged).unwrap().check_target(&proof).is_err());
    }
}
"""


def check(work):
    pin = (fixture / "v5-pin.bin").read_bytes()
    proof = (fixture / "v5-fill.bin").read_bytes()
    raw = list(items(proof))[2]
    query, digest = header(raw)
    assert pin[:32] == digest
    fields = list(items(raw))
    assert rlp(fields) == raw
    chain = []
    for i in range(64):
        fields[0] = digest
        fields[8] = number(num(fields[8]) + 1)
        fields[11] = number(num(fields[11]) + 12)
        b = rlp(fields)
        desc, digest = header(b)
        chain.insert(0, (b, desc))
    for i, (b, _) in enumerate(chain):
        (work / str(i)).write_bytes(b)
    (work / "all").write_bytes(b"".join(b for b, _ in chain))
    (work / "tip").write_bytes(digest + pin[32:])
    (work / "proof").write_bytes(proof)
    wire = Path(os.environ["WIRE_RLIB"]).resolve()
    (work / "probe.rs").write_text(probe)
    sp.run(["rustc", "--edition=2021", "--extern", f"dreggference_wire={wire}",
            "-L", f"dependency={wire.parent}", str(work/"probe.rs"), "-o", str(work/"probe")],
            check=True, cwd=root)
    rows = sp.check_output([work / "probe", work], text=True).splitlines()
    assert len(rows) == 64
    states = []
    for row in rows:
        b = bytes.fromhex(row)
        assert len(b) == 149 and b[:8] == b"DRGXHS01" and b[8:40] == bytes([9])*32 and b[72:132] == pin[32:]
        states.append(f"⟨p,{num(b[40:72])},{num(b[132:140])},{num(b[140:148])},{b[148]}⟩")
    test = f"""import CursorReplay
open CursorReplay
def p : Policy := ⟨{num(bytes([9])*32)}, {num(pin[32:40])}, {num(pin[40:60])}, {num(pin[60:])}⟩
def tip := start p {num(digest)}
def hs : List Header := [{','.join(x for _,x in chain)}]
def states : List Cursor := [{','.join(states)}]
def q : Header := {query}
#guard (hs.zip states).zip (tip :: states) |>.all fun ((h,c),prev) =>
    step prev h == some c && target c q == (c.links == 64)
#guard (pages tip [hs.take 21,(hs.drop 21).take 22,hs.drop 43]) == states.getLast?
#guard run tip (hs ++ [q]) == none
#guard states.all fun c =>
   let tail := if c.links == 64 then [] else [hs.drop c.links]
   resume 3 4 c (3,4,c) tail == states.getLast? &&
   resume 3 4 c (3,4,tip) tail == none
#guard states.getLast?.any fun c =>
   !(target {{c with height := c.height + 1}} q) &&
   !(target {{c with before := q.time}} q) &&
   !(target {{c with pin := 0}} q)
#print axioms CursorReplay.query_after_resume
#print axioms CursorReplay.tip_distance
#print axioms CursorReplay.final_edge
"""
    (work/"Check.lean").write_text(test)
    tc = (root/"dsig-v2/lean/lean-toolchain").read_text().strip()
    for module in ("HistoryQuery", "CursorReplay", "Check"):
        sp.run(["lean", "+" + tc, "-j2", "-o", work/(module+".olean"), module+".lean"],
               cwd=work if module == "Check" else notes, env=dict(os.environ, LEAN_PATH=str(work)), check=True)
    print("64 raw Rust states and Lean steps, 64 resumptions and V5 target checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
