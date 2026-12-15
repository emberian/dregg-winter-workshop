# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "py-ecc==8.0.0",
#   "rlp==4.1.0",
#   "eth-hash[pycryptodome]==0.7.1",
#   "trie==3.1.0",
# ]
# ///
"""Offline mainnet example, fixed Fulu interval and fixed historical question.

No network or persistent client. Accept a strict subset of ordinary updates,
with finalized, attested and signature slots all in the same period. See
docs/notes/ethereum-finality.md for trust assumptions and fixture sources.
"""

import argparse
import json
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

import rlp
from eth_hash.auto import keccak
from py_ecc.bls import G2ProofOfPossession as bls
from trie import HexaryTrie
from trie.exceptions import BadTrieProof

# Reader inputs, independent of the supplied branches and keys.
CHECKPOINT = bytes.fromhex("173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44")
GENESIS = bytes.fromhex("4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95")
ANCHOR_SLOT = 15867904
OBSERVATION_SLOT = 15879380  # Historical replay cutoff only
PERIOD = 32 * 256
TX_HASH = bytes.fromhex("b9464fb6d3fdd4539d7fae7f3d854cf94eda093b65b06079b5eb289a4db0b143")
TX_KEY = rlp.encode(2)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def raw(text, size=32):
    require(text.startswith("0x"), "hex")
    value = bytes.fromhex(text[2:])
    require(len(value) == size, "size")
    return value


def pair(left, right):
    return sha256(left + right).digest()


def tree(leaves):
    items = list(leaves)
    items += [bytes(32)] * ((1 << (len(items) - 1).bit_length()) - len(items))
    while len(items) > 1:
        items = [pair(a, b) for a, b in zip(items[::2], items[1::2], strict=True)]
    return items[0]


def branch(leaf, path, index, expected):
    require(len(path) == index.bit_length() - 1, "depth")
    for item in path:
        sibling = raw(item)
        leaf = pair(sibling, leaf) if index & 1 else pair(leaf, sibling)
        index >>= 1
    require(leaf == expected, "branch")


def uint64(value):
    return int(value).to_bytes(8, "little").ljust(32, b"\0")


def pubkey_root(key):
    return pair(key[:32], key[32:].ljust(32, b"\0"))


def committee(data, state_root, name, index):
    c = data[name]
    require(len(c["pubkeys"]) == 512, "committee size")
    keys = [raw(key, 48) for key in c["pubkeys"]]
    root = pair(tree(map(pubkey_root, keys)), pubkey_root(raw(c["aggregate_pubkey"], 48)))
    branch(root, data[name + "_branch"], index, state_root)
    return keys


def payload_root(e):
    bloom = raw(e["logs_bloom"], 256)
    extra = bytes.fromhex(e["extra_data"].removeprefix("0x"))
    require(len(extra) <= 32, "extra data")
    return tree(
        [
            raw(e["parent_hash"]),
            raw(e["fee_recipient"], 20).ljust(32, b"\0"),
            raw(e["state_root"]),
            raw(e["receipts_root"]),
            tree(bloom[i : i + 32] for i in range(0, 256, 32)),
            raw(e["prev_randao"]),
            uint64(e["block_number"]),
            uint64(e["gas_limit"]),
            uint64(e["gas_used"]),
            uint64(e["timestamp"]),
            pair(extra.ljust(32, b"\0"), uint64(len(extra))),
            int(e["base_fee_per_gas"]).to_bytes(32, "little"),
            raw(e["block_hash"]),
            raw(e["transactions_root"]),
            raw(e["withdrawals_root"]),
            uint64(e["blob_gas_used"]),
            uint64(e["excess_blob_gas"]),
        ]
    )


def header_root(h):
    b = h["beacon"]
    body = raw(b["body_root"])
    branch(payload_root(h["execution"]), h["execution_branch"], 25, body)
    return tree(
        [
            uint64(b["slot"]),
            uint64(b["proposer_index"]),
            raw(b["parent_root"]),
            raw(b["state_root"]),
            body,
        ]
    )


def fulu(wrapper):
    require(wrapper["version"] == "fulu", "fork")
    return wrapper["data"]


def bootstrap(wrapper):
    data = fulu(wrapper)
    h = data["header"]
    require(header_root(h) == CHECKPOINT, "anchor")
    require(int(h["beacon"]["slot"]) == ANCHOR_SLOT, "slot")
    return committee(data, raw(h["beacon"]["state_root"]), "current_sync_committee", 86)


def advance(wrapper, previous, keys, *, handoff):
    """First learn P+1 under P, then finalize in P+1 under those exact keys."""
    u = fulu(wrapper)
    a, f = u["attested_header"], u["finalized_header"]
    sig, att, fin = int(u["signature_slot"]), int(a["beacon"]["slot"]), int(f["beacon"]["slot"])
    require(OBSERVATION_SLOT >= sig > att >= fin > previous, "slots")
    period = previous // PERIOD + (0 if handoff else 1)
    require(sig // PERIOD == att // PERIOD == fin // PERIOD == period, "period")
    state = raw(a["beacon"]["state_root"])
    branch(header_root(f), u["finality_branch"], 169, state)
    next_keys = None
    if handoff:
        next_keys = committee(u, state, "next_sync_committee", 87)
    else:
        require(
            "next_sync_committee" not in u and "next_sync_committee_branch" not in u,
            "expected finality-only projection",
        )
    sync = u["sync_aggregate"]
    bits = int.from_bytes(raw(sync["sync_committee_bits"], 64), "little")
    require(3 * bits.bit_count() >= 2 * 512, "quorum")
    participants = [k for i, k in enumerate(keys) if (bits >> i) & 1]
    # In this pinned interval even the preceding slot has Fulu's version.
    require(411392 * 32 <= sig - 1 < OBSERVATION_SLOT, "domain fork")
    domain = bytes.fromhex("07000000") + pair(bytes.fromhex("06000000") + bytes(28), GENESIS)[:28]
    message = pair(header_root(a), domain)
    require(
        bls.FastAggregateVerify(participants, message, raw(sync["sync_committee_signature"], 96)),
        "aggregate",
    )
    return fin, f["execution"], next_keys, bits.bit_count()


def parent(payload, headers):
    """Authenticate the direct predecessor of this finalized execution block."""
    require(len(headers) == 2, "ancestry length")
    expected = raw(payload["block_hash"])
    number = int(payload["block_number"])
    for distance, encoded in enumerate(headers):
        data = bytes.fromhex(encoded)
        require(keccak(data) == expected, "execution hash")
        fields = rlp.decode(data)
        require(
            len(fields) == 21 and int.from_bytes(fields[8], "big") == number - distance,
            "Osaka height",
        )
        if distance == 0:
            require(int.from_bytes(fields[11], "big") == int(payload["timestamp"]), "tip time")
        else:
            require(int.from_bytes(fields[11], "big") < int(payload["timestamp"]), "parent time")
        expected = fields[0]
    return fields


def open_trie(root, nodes):
    return HexaryTrie.get_from_proof(root, TX_KEY, [rlp.decode(bytes.fromhex(n)) for n in nodes])


def transfer(fields, fixture):
    tx = open_trie(fields[4], fixture["transaction"])
    receipt = open_trie(fields[5], fixture["receipt"])
    require(keccak(tx) == TX_HASH and tx[:1] == receipt[:1] == b"\x02", "transaction")
    body = rlp.decode(tx[1:])
    require(
        len(body) == 12 and body[0] == b"\x01" and len(body[5]) == 20 and not body[7],
        "mainnet call",
    )
    require(rlp.decode(receipt[1:])[0] == b"\x01", "execution status")
    return int.from_bytes(body[6], "big")


def controls(fixture, current, slot, following, payload, fields):
    """Each check changes one input and requires its specific failure."""

    def rejects(reason, check):
        try:
            check()
        except ValueError as error:
            if str(error) == reason:
                return
            raise
        raise AssertionError(f"unexpected acceptance: {reason}")

    zero = "0x" + "00" * 32
    bad = deepcopy(fixture["bootstrap"])
    bad["data"]["header"]["beacon"]["parent_root"] = zero
    rejects("anchor", lambda: bootstrap(bad))
    bad = deepcopy(fixture["bootstrap"])
    bad["data"]["current_sync_committee_branch"][0] = zero
    rejects("branch", lambda: bootstrap(bad))

    def first():
        return advance(bad, ANCHOR_SLOT, current, handoff=True)

    bad = deepcopy(fixture["update"])
    bad["data"]["next_sync_committee_branch"][0] = zero
    rejects("branch", first)
    bad = deepcopy(fixture["update"])
    bad["data"]["finality_branch"].pop()
    rejects("depth", first)
    bad = deepcopy(fixture["update"])
    bad["data"]["signature_slot"] = str(ANCHOR_SLOT + PERIOD)
    rejects("period", first)
    bad["data"]["signature_slot"] = str(OBSERVATION_SLOT + 1)
    rejects("slots", first)
    bad = deepcopy(fixture["update"])
    bad["data"]["sync_aggregate"]["sync_committee_bits"] = (
        "0x" + ((1 << 341) - 1).to_bytes(64, "little").hex()
    )
    rejects("quorum", first)
    bad = deepcopy(fixture["finality"])
    bad["data"]["finalized_header"]["execution"]["block_hash"] = zero
    rejects("branch", lambda: advance(bad, slot, following, handoff=False))
    rejects("aggregate", lambda: advance(fixture["finality"], slot, current, handoff=False))
    rejects("execution hash", lambda: parent(payload, fixture["headers"][::-1]))
    for name in ("transaction", "receipt"):
        try:
            transfer(fields, {**fixture, name: fixture[name][:-1]})
        except BadTrieProof:
            continue
        raise AssertionError(f"accepted missing {name} leaf")
    print("12 negative controls passed")


def replay(fixture, check_controls):
    current = bootstrap(fixture["bootstrap"])
    slot, _, following, first = advance(fixture["update"], ANCHOR_SLOT, current, handoff=True)
    last, payload, _, second = advance(fixture["finality"], slot, following, handoff=False)
    fields = parent(payload, fixture["headers"])
    value = transfer(fields, fixture)
    print(f"Finalized beacon slots {slot} ({first}/512), {last} ({second}/512)")
    print(f"Finalized EL {payload['block_number']} {payload['block_hash']}")
    print(f"EL {int.from_bytes(fields[8], 'big')} index 2, success, {value} wei")
    if check_controls:
        controls(fixture, current, slot, following, payload, fields)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    replay(
        json.loads(Path(__file__).with_name("mainnet.json").read_bytes()),
        parser.parse_args().controls,
    )
