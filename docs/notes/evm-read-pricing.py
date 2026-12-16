"""Offline cost experiment for the vault's last insertion and publication.

Uses Foundry cast for RLP and Ethereum Keccak only. The fixtures are local,
pinned test vectors. This does not verify a chain or run a proving system.
"""
from functools import cache
import json
from pathlib import Path
from subprocess import check_output


FIXTURES = (Path(__file__).resolve().parents[2]
            / "dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence")
D = 16
ZERO = bytes(32)


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


@cache
def digest(message):
    return bytes.fromhex(check_output(
        ["cast", "keccak", "0x" + message.hex()], text=True).strip()[2:])


@cache
def rlp(data):
    def unpack(x):
        return [unpack(v) for v in x] if isinstance(x, list) else bytes.fromhex(x[2:])

    return unpack(json.loads(check_output(["cast", "from-rlp", "0x" + data.hex()])))


def integer(data):
    return int.from_bytes(data, "big")


def receipt(root, index, path):
    # RLP(tx index) for the fixture range. All receipt trie edges are hashed.
    check(0 <= index <= 255, "unexpected receipt index")
    key = bytes([index or 128] if index < 128 else [129, index]).hex()
    for pos, encoded in enumerate(path):
        check(digest(encoded) == root, "receipt trie node hash")
        node = rlp(encoded)
        if len(node) == 17:
            root, key = node[int(key[0], 16)], key[1:]
            continue
        compact, child = node
        flag = compact[0] >> 4
        check(flag <= 3 and (flag & 1 or compact[0] & 15 == 0), "hex prefix")
        prefix = compact.hex()[2 - (flag & 1):]
        check(key.startswith(prefix), "receipt trie key")
        key = key[len(prefix):]
        if flag < 2:
            root = child
            continue
        check(not key and pos + 1 == len(path) and child[0] == 2, "receipt leaf")
        status, _, _, logs = rlp(child[1:])
        check(status == b"\1", "receipt status")
        return logs
    raise ValueError("missing receipt")


def fixture(name):
    tag, _, header, _, _, *tail = rlp((FIXTURES / (name + "fill.bin")).read_bytes())
    pin = (FIXTURES / (name + "pin.bin")).read_bytes()
    check(digest(header) == pin[:32], "publication header")
    publication = fill = rlp(header)
    if tag in (b"DRGFEV01", b"DRGFEV02"):
        branch, a, b, *rest = tail
        i, j, pi, pj = 0, 1, [branch, a], [branch, b]
        siblings = rest[0] if rest else b""
    else:
        check(tag in (b"DRGFEV03", b"DRGFEV04"), "fixture version")
        if tag == b"DRGFEV04":
            parent, *tail = tail
            check(digest(parent) == publication[0], "parent header")
            fill = rlp(parent)
            check(integer(fill[8]) + 1 == integer(publication[8])
                  and integer(fill[11]) < integer(publication[11]), "adjacent blocks")
        a, pi, b, pj, siblings = tail
        i, j = integer(a), integer(b)
        check(tag == b"DRGFEV04" or i < j, "receipt order")
    inserted, _ = receipt(fill[5], i, pi)
    published, = receipt(publication[5], j, pj)
    vault, (topic, index, cm), data = inserted
    address, (event, count, root), stamp = published
    check(vault == pin[40:60] == address and not data and len(cm) == 32, "vault logs")
    check(topic == digest(b"NoteInserted(uint32,bytes32)")
          and event == digest(b"RootCommitted(uint64,bytes32,uint64)"), "event type")
    n = integer(index)
    check(n < 4**D and integer(count) == n + 1, "last insertion")
    check(integer(stamp) == max(1, integer(publication[11])), "root stamp")
    return n, cm, siblings, root


def digit(n, level):
    return (n >> (2 * level)) & 3


def row(level):
    return 30 + level * 3


def quad(log, children):
    message = b"DRGQN5K" + b"".join(children)
    check(len(message) == 135, "wrong quad preimage")
    log.append(message)
    return digest(message)


def insertion(index, cm, slots):
    log = []
    level = 0
    while digit(index, level) == 3:
        cm = quad(log, [slots[row(level) + k] for k in range(3)] + [cm])
        level += 1
    target = row(level) + digit(index, level)
    return target, cm, log


def prefill(count):
    # Rebuild the test generator's unrelated ETH deposits, without reading
    # the bundled frontier. Publications leave these slots unchanged.
    slots = {}
    for n in range(1, count + 1):
        leaf = digest(b"DRGPN5K" + ZERO + n.to_bytes(16, "big") +
                      n.to_bytes(32, "big") + ZERO + n.to_bytes(24, "big"))
        target, value, _ = insertion(n - 1, leaf, slots)
        slots[target] = value
    return slots


def commit(count, slots):
    # DreggFiVault.vFnCommitRoot, changed-count arm only.
    carried = empty = ZERO
    log = []
    for level in range(D):
        c = digit(count, level)
        left = [slots[row(level) + k] for k in range(c)]
        carried = quad(log, left + [carried] + [empty] * (3 - c))
        empty = quad(log, [empty] * 4)
    return (slots[row(D)] if count == 4**D else carried), log


def price(index, cm, siblings, expected, before):
    occupied = [row(l) + k for l in range(D) for k in range(digit(index, l))]
    check(siblings == b"".join(before[s] for s in occupied), "frontier binding")
    slots = before.copy()
    target, value, carry_log = insertion(index, cm, slots)
    slots[target] = value
    root, commit_log = commit(index + 1, slots)
    check(root == expected, "wrong committed root")

    # check_publication folds the original position, not the new leaf count.
    # Keep the variable hash messages and the precomputable zero chain separate.
    path, zeros = [], []
    offset, cur, z = 0, cm, ZERO
    states = [cm]
    for l in range(D):
        children = [z] * 4
        c = digit(index, l)
        for k in range(c):
            children[k] = siblings[offset:offset+32]
            offset += 32
        children[c] = cur
        cur = quad(path, children)
        states.append(cur)
        z = quad(zeros, [z] * 4)

    t = len(carry_log)
    check(offset == len(siblings) and cur == expected, "publication")
    check(states[t] == value and target == row(t) + digit(index, t), "frontier write")
    check(commit_log[1::2] == zeros, "zero chain")
    check(commit_log[::2][:t] == zeros[:t], "empty lower levels")
    check(carry_log + commit_log[::2][t:] == path, "unshared quad preimage")
    return t, len(occupied), len(carry_log + commit_log), len(path) + len(zeros), len(path)


def slab_bytes(hashes):
    # A single transparent KeccakSponge1BlockCo segment, two 2048-bit rows per slot.
    return (1 << (hashes - 1).bit_length()) * 2 * 2048 // 8


if __name__ == "__main__":
    print("fixture   index carry left   EVM  joint  fused   EVM_B  joint_B  fused_B")
    for name in ("", "five-", "v3-", "v4-", "high-", "large-"):
        n, cm, siblings, root = fixture(name)
        before = prefill(n)
        t, reads, evm, consumer, fused = price(n, cm, siblings, root, before)
        joint = evm + consumer
        print(f"{name+'fill':10} {n:4} {t:5} {reads:4} {evm:5} {joint:6} {fused:6}"
              f" {slab_bytes(evm):7} {slab_bytes(joint):8} {slab_bytes(fused):8}")

    # Last possible insertion writes slot 78. Synthetic, outside the table.
    full = {s: ZERO for s in range(30, row(D))}
    target, expected, _ = insertion(4**D - 1, cm, full)
    check(target == 78, "full tree carry")
    price(4**D - 1, cm, ZERO * (3 * D), expected, full)

    # A late mismatch must fail even if the other witness remains intact.
    def changed(data):
        return data[:-1] + bytes([data[-1] ^ 1])

    for bad, output, reason in [(changed(siblings), root, "frontier binding"),
                                (siblings, changed(root), "wrong committed root")]:
        try:
            price(n, cm, bad, output, before)
        except ValueError as err:
            check(str(err) == reason, "wrong refusal reason")
        else:
            raise ValueError("accepted mutation")
    print("Full-tree carry and frontier/root mutation controls passed.")
