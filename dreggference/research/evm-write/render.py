"""Lower the residual tree to Fill.lean. Refuse unfamiliar hash or carry shapes."""

from lift import Branch, Leaf, iszero, packed


def render(tree, constants, prefix, suffix):
    def failed(node):
        return isinstance(node, Leaf) and not node.returned

    # Peel the ordered guards. A late REVERT can have a nonempty journal.
    guards = []
    while isinstance(tree, Branch):
        if failed(tree.taken):
            guards.append((tree.cond, tree.taken))
            tree = tree.fallthrough
        elif failed(tree.fallthrough):
            guards.append((iszero(tree.cond), tree.fallthrough))
            tree = tree.taken
        else:
            break

    # Recognize a single fold. Check every branch, sibling, hash preimage,
    # destination, and the invariance of all other writes, logs and results.
    first = tree.taken
    note = first.writes[2][1]
    op, parts = note
    assert op == "keccak" and parts[2] == (("<<", 128, "paid"), 0, 16)
    assert packed(parts[:2], int) == prefix and packed(parts[3:], int) == suffix
    node = note
    for level in range(17):
        base = 30 + 3 * level
        index = (">>", 2 * level, "pos") if level else "pos"
        digit = ("&", index, 3)
        if level < 16:
            assert tree.cond == ("!=", digit, 3)
            leaf, tree = tree.taken, tree.fallthrough
            address = ("+", base, digit)
        else:
            leaf, address = tree, base
        assert leaf.returned and leaf.logs == first.logs and leaf.output == first.output
        assert leaf.writes == first.writes[:2] + [(address, node)] + first.writes[3:]
        if level < 16:
            tag = int.from_bytes(b"DRGQN5K" + bytes(25), "big")
            children = tuple((f"s{k}", 0, 32) for k in range(base, base + 3))
            node = "keccak", ((tag, 0, 7), *children, (node, 0, 32))

    aliases = {v: k for k, v in constants.items()}

    def expr(e):
        if e in aliases:
            return aliases[e]
        if type(e) is int:
            return str(e)
        if isinstance(e, str):
            return "x." + e
        if e == note:
            return "h.note x.paid"
        op, a, b = e
        if op == ">>" and type(a) is int:
            return f"({expr(b)} / 2^{a})"
        if op == "+":
            return f"(({expr(a)} + {expr(b)}) % 2^256)"
        symbol = {"<": "<", ">": ">", "==": "=", "!=": "≠", "<=": "≤", ">=": "≥"}[op]
        return f"{expr(a)} {symbol} {expr(b)}"

    def words(parts):
        assert all((a, b) == (0, 32) for _, a, b in parts)
        return "[" + ", ".join(expr(v) for v, _, _ in parts) + "]"

    def writes(items, fold=False):
        out = [f"({expr(k)}, {expr(v)})" for k, v in items]
        if fold:
            out.insert(2, "carry h x.pos 30 (h.note x.paid) 16")
        return "[" + ", ".join(out) + "]"

    lines = [f"def {k} : Nat := {v:#066x}" for k, v in constants.items()]
    lines += ["", "def extracted (x : Inputs) (h : Hashes) : Frame :="]
    for cond, leaf in guards:
        assert not leaf.logs
        (selector, a, b), *params = leaf.output
        assert (a, b) == (0, 4)
        lines.append(f"  if {expr(cond)} then")
        lines.append(f"    .revert {writes(leaf.writes)} {selector >> 224:#010x} {words(params)}")
        lines.append("  else")
    lines += ["    .ok ⟨" + writes(first.writes[:2] + first.writes[3:], fold=True) + ","]
    logs = ["([" + ", ".join(map(expr, topics)) + "], " + words(data) + ")" for topics, data in first.logs]
    lines += ["      [" + ",\n       ".join(logs) + "],", "      " + words(first.output) + "⟩"]
    return "\n".join(lines).replace("  else\n  if ", "  else if ")


def vector(x, quad, cm, writes, logs, output, returned):
    """One Lean regression using external Keccak answers and observed effects."""

    def words(data):
        assert len(data) % 32 == 0
        return [int.from_bytes(data[i : i + 32], "big") for i in range(0, len(data), 32)]

    inputs = ", ".join(str(x[k]) for k in ("declared", "payout", "now", "paid", "replay", "debt", "pos"))
    if returned:
        events = [(topics, words(data)) for topics, data in logs]
        expected = f".ok ⟨{writes}, {events}, {words(output)}⟩"
    else:
        expected = f".revert {writes} {int.from_bytes(output[:4], 'big')} {words(output[4:])}"
    return f"  agrees ⟨{inputs}⟩ {cm} {quad} ({expected})"
