#!/usr/bin/env python3
"""Committed cells of the P-256 `ec` table under the changes in notes/probe-p256.md.

The model counts columns the way `Dsig.Emit.P256.Ecdsa` emits them (`ecValueCols`,
`ecBitCols`, `slotCarryCols`), and first reproduces the pinned descriptor's `ec` row
(3,652 committed columns, carry width 21) from the same formulas. A variant only changes
the parameters of that count:

  bits     every number and carry is committed as bit columns (today).
  lookup   numbers and carries are committed as W-bit limbs, each range-checked by a
           LogUp-GKR pull into a 2^W-row range table (no helper columns; the table commits one
           multiplicity column).
  solinas  limbs of W = 16 bits aligned with p = t^16 - t^14 + t^12 + t^6 - 1 at t = 2^16:
           the high product coefficients fold into the low ones by a fixed integer matrix, so
           the quotient is a few limbs instead of L + 1.
  antipa   K = 128 scalar bits instead of 256 (scripts/p256_short_scalars.py), so 256 rows
           instead of 512, plus a 16-row table of the sums of {R, Q, G, 2^128 G}.

Usage: p256_cell_model.py
"""

import math

P61 = 2287828610704211969
P256 = 2**256 - 2**224 + 2**192 + 2**96 - 1
FLAGS = 13  # fa fb fc fd fe so sg sq sgq inf1 inf2 inf3 gqinf


def rep(b, g):
    return sum(b**i for i in range(g))


def carry_layout(m, b, g, ncoef):
    """(carries, signed carry bits) of a slot whose coefficients are bounded by m."""
    assert m * rep(b, g) < P61, "slot does not fit p61"
    groups = math.ceil(ncoef / g)
    t = math.ceil(m * rep(b, g) / b**g)
    return groups - 1, math.ceil(math.log2(t + 1)) + 1


def best_g(m, b):
    g = 1
    while m * rep(b, g + 1) * 2 < P61:
        g += 1
    return g


def fold_matrix(w, l):
    """Integer matrix taking coefficients 0..2l-2 of a product to l coefficients, mod p(t)."""
    t = 2**w
    # p(t) = t^l + sum low[j] t^j, low read from P256 in base t with signed digits.
    pc = {}
    for e, c in ((256, 1), (224, -1), (192, 1), (96, 1), (0, -1)):
        assert e % w == 0
        pc[e // w] = c
    assert sum(c * t**e for e, c in pc.items()) == P256 and pc[l] == 1
    red = {}  # t^k mod p(t) as dict degree -> coeff, degree < l
    for k in range(2 * l - 1):
        if k < l:
            red[k] = {k: 1}
            continue
        prev = red[k - 1]
        sh = {d + 1: c for d, c in prev.items()}
        top = sh.pop(l, 0)
        for d, c in pc.items():
            if d < l:
                sh[d] = sh.get(d, 0) - top * c
        red[k] = {d: c for d, c in sh.items() if c}
    rows = [[red[k].get(i, 0) for k in range(2 * l - 1)] for i in range(l)]
    return rows


def ec_columns(variant, w, l, lq, slot_prod_weight=5):
    """Committed columns of one `ec` row and the range-checked limbs it pulls."""
    b = 2**w
    nbits = w * l
    ul = math.ceil(nbits / 52)
    # Value columns: lam inv x3 y3 (L), q0..q3 (Lq), kx ky, x1 y1 x2 y2 gqx gqy, gqm, ua ub uan ubn.
    m_prod = slot_prod_weight * l * (b - 1) ** 2
    if variant == "solinas":
        f = fold_matrix(w, l)
        fold = max(sum(abs(x) for x in row) for row in f)
        m_prod *= fold
        ncoef = l + lq
    else:
        fold = 1
        ncoef = max(2 * l - 1, l + lq - 1)
    g = 3 if (variant == "bits" and w == 13) else best_g(m_prod, b)
    pc, pcb = carry_layout(m_prod, b, g, ncoef)
    # Linear slots lx ly: two numbers, an offset and k p, chained with the same g as the
    # product slots (kx, ky < 2^6); this reproduces the pinned 6 carries of 8 bits at W = 13.
    lin_m = 3 * (b - 1) + 2**6 * (b - 1)
    lc, lcb = carry_layout(lin_m, b, g, l + 1)
    values = 4 * l + 4 * lq + 2 + 6 * l + 1 + 4 * ul
    if variant == "bits":
        bits = FLAGS + 4 * nbits + 4 * (w * lq) + 2 * 6 + 4 * pc * pcb + 2 * lc * lcb
        return {"cols": values + bits, "values": values, "bits": bits, "lookups": 0,
                "g": g, "carries": pc, "carry_bits": pcb, "fold": fold}
    climbs = math.ceil(pcb / w)
    carry_cols = 4 * pc * climbs + 2 * lc * math.ceil(lcb / w)
    lookups = 4 * l + 4 * lq + 2 + carry_cols
    return {"cols": values + FLAGS + carry_cols, "values": values, "bits": FLAGS,
            "lookups": lookups, "g": g, "carries": pc, "carry_bits": pcb, "fold": fold}


def report():
    pinned = ec_columns("bits", 13, 20, 21)
    print("calibration (bits, W=13, L=20, Lq=21):", pinned)
    assert pinned["cols"] == 3652 and pinned["carry_bits"] == 21 and pinned["carries"] == 13
    rows_cur, rows_ant, pre_rows = 512, 256, 16
    fin_key_cells = 3592 * 2 + 2718 * 2
    # Antipa adds to `fin`: v*u2 = w, v*u1 = a0 + 2^128 a1 (mod n), R on the curve: three
    # product slots of the size of today's `n1` (q + carries + operands), each row of 2.
    fin_extra_bits = 3 * (2 * 260 + 273 + 13 * 21)

    def total(variant, w, l, lq, antipa):
        c = ec_columns(variant, w, l, lq)
        cols = c["cols"] + (4 if antipa else 0)
        rows = rows_ant if antipa else rows_cur
        ec = rows * cols + (pre_rows * cols if antipa else 0)
        # `fin` and `key` (two rows each) are counted at today's bit cost in every variant.
        fin = fin_key_cells + (2 * fin_extra_bits if antipa else 0)
        # Range table: an `EmitLogUpPull` is one lookup per source row against its own
        # multiplicity column, so today each range-checked limb column costs 2^w cells. With a
        # pull of many source terms sharing one multiplicity (not in the IR) it is 2^w once.
        per_pull = 0 if variant == "bits" else c["lookups"] * 2**w
        shared = 0 if variant == "bits" else 2**w
        return {"variant": f"{variant}{'+antipa' if antipa else ''} W={w}", "ec_cols": cols,
                "ec_rows": rows, "today_ir": ec + fin + per_pull, "shared_mult": ec + fin + shared,
                "lookups_per_row": c["lookups"], "carries": c["carries"],
                "carry_bits": c["carry_bits"], "g": c["g"], "fold_rowsum": c["fold"]}

    base = total("bits", 13, 20, 21, False)["today_ir"]
    assert base == 1882444, base
    print(f"{'variant':22s} {'ec rows x cols':>15s} {'IR today':>10s} {'':>6s} {'shared mult':>11s}"
          f" {'':>6s} lookups/row")
    cases = [("bits", 13, 20, 21, False), ("bits", 13, 20, 21, True)]
    for antipa in (False, True):
        for w in (4, 5, 6, 8, 10, 13, 16):
            l = math.ceil(260 / w)
            cases.append(("lookup", w, l, l + 1, antipa))
    for w, l, lq in ((4, 64, 8), (8, 32, 4), (16, 16, 2)):
        cases.append(("solinas", w, l, lq, True))
    for args in cases:
        t = total(*args)
        print(f"{t['variant']:22s} {t['ec_rows']:5d} x {t['ec_cols']:5d}"
              f" {t['today_ir']:10,d} ({base / t['today_ir']:4.1f}x)"
              f" {t['shared_mult']:11,d} ({base / t['shared_mult']:4.1f}x) {t['lookups_per_row']:5d}"
              f"   carries {t['carries']}x{t['carry_bits']}b g={t['g']}")


if __name__ == "__main__":
    report()
