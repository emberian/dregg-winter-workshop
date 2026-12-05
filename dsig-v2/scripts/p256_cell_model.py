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


def carry_width(m, b, g):
    """Signed carry bits `cb` for coefficient bound m: the carry is at most m rep(B,g) / B^g
    and `Slot.off = 2^(cb-1)` must exceed it."""
    t = math.ceil(m * rep(b, g) / b**g)
    return math.ceil(math.log2(t + 1)) + 1


def slot_fits(m, b, g):
    """`Gadgets.slotFits`: max bd * rep(B, g) + off + B^g * off < p61, off = 2^(cb-1)."""
    off = 2 ** (carry_width(m, b, g) - 1)
    return m * rep(b, g) + off + b**g * off < P61


def best_g(m, b):
    g = 1
    while slot_fits(m, b, g + 1):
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


def solinas_lq(w, l, fold):
    """Quotient limbs when products are folded mod p(t): the folded value is below
    2 * fold * 4L (B-1)^2 * rep(B, L) in absolute value (the factor 2 is the constant offset that
    makes negative fold entries nonnegative), so the offset quotient needs that over p, doubled."""
    b = 2**w
    m = 2 * fold * 4 * l * (b - 1) ** 2
    bits = math.ceil(math.log2(m * rep(b, l) // P256 + 2))
    return math.ceil(bits / w)


def ec_columns(variant, w, l, lq):
    """Committed columns of one `ec` row and the range-checked limbs it pulls."""
    b = 2**w
    nbits = w * l
    ul = math.ceil(nbits / 52)
    # The largest product slot is s1's right side,
    #   fe (lam x1 + y2) + fd (3 x1^2 + a) + q1 p,
    # whose `PX.bd` is (L + 3L) (B-1)^2 + Lq (B-1) maxdigit(p) + 2 (B-1) <= (4L + Lq) (B-1)^2 + 2 (B-1).
    # Its coefficient list is as long as `offP`, L + Lq.
    if variant == "solinas":
        fold = max(sum(abs(x) for x in row) for row in fold_matrix(w, l))
        m_prod = 2 * fold * 4 * l * (b - 1) ** 2 + lq * (b - 1) ** 2 + 2 * (b - 1)
    else:
        fold = 1
        m_prod = (4 * l + lq) * (b - 1) ** 2 + 2 * (b - 1)
    ncoef = l + lq
    g = best_g(m_prod, b)
    pcb = carry_width(m_prod, b, g)
    pc = math.ceil(ncoef / g) - 1
    # Linear slots lx ly: fCD x1 + offLP = fCD x2 + k p with k < 2^6, so bd = 65 (B-1); the
    # coefficient list is as long as `offLP`, L + 1. Chained with the same g.
    lin_m = 65 * (b - 1)
    lcb = carry_width(lin_m, b, g)
    lc = math.ceil((l + 1) / g) - 1
    # Value columns: lam inv x3 y3 (L), q0..q3 (Lq), kx ky, x1 y1 x2 y2 gqx gqy, gqm, ua ub uan ubn.
    values = 4 * l + 4 * lq + 2 + 6 * l + 1 + 4 * ul
    if variant == "bits":
        bits = FLAGS + 4 * nbits + 4 * (w * lq) + 2 * 6 + 4 * pc * pcb + 2 * lc * lcb
        return {"cols": values + bits, "values": values, "bits": bits, "lookups": 0,
                "g": g, "carries": pc, "carry_bits": pcb, "fold": fold}
    # kx, ky (6 bits) and every carry are committed as W-bit limbs, the top limb pulled shifted
    # so that the carry keeps exactly cb bits (`slotFits` is computed for that width); one pull
    # per limb column.
    kcols = 2 * (math.ceil(6 / w) - 1)
    carry_cols = 4 * pc * math.ceil(pcb / w) + 2 * lc * math.ceil(lcb / w)
    lookups = 4 * l + 4 * lq + 2 + kcols + carry_cols
    return {"cols": values + kcols + FLAGS + carry_cols, "values": values, "bits": FLAGS,
            "lookups": lookups, "g": g, "carries": pc, "carry_bits": pcb, "fold": fold}


def report():
    pinned = ec_columns("bits", 13, 20, 21)
    print("calibration (bits, W=13, L=20, Lq=21):", pinned)
    assert (pinned["cols"], pinned["g"], pinned["carries"], pinned["carry_bits"]) == (3652, 3, 13, 21)
    rows_cur, rows_ant, pre_rows = 512, 256, 16
    fin_key_cells = 3592 * 2 + 2718 * 2
    # Antipa adds to `fin` (2 rows, counted with bits): the numbers v, w, a0, a1, y_R (20 limbs
    # and 260 bits each) and four product slots, v u2 = w + qn, v u1 = a + qn (mod n) and the
    # two of R's curve check (as `key` has c1, c2), each with a 21-limb quotient and 13 carries
    # of 21 bits. `v != 0` and the signs are a few more columns, not counted.
    fin_extra_bits = 5 * (20 + 260) + 4 * (21 + 273 + 13 * 21)

    def total(variant, w, l, lq, antipa):
        c = ec_columns(variant, w, l, lq)
        # Antipa: four 128-bit scalars on the bus, ceil(128 / 52) = 3 limbs each, now and next:
        # 24 columns where today has 4 x 5 = 20. The 16-entry table is indexed by the 4 bits that
        # replace the one-hot so sg sq sgq; it is a 16-row table counted with the `ec` row's columns.
        ul = math.ceil(w * l / 52)
        cols = c["cols"] + ((8 * math.ceil(128 / 52) - 4 * ul) if antipa else 0)
        rows = rows_ant if antipa else rows_cur
        ec = rows * cols + (pre_rows * cols if antipa else 0)
        # `fin` and `key` (two rows each) are counted at today's bit cost in every variant.
        fin = fin_key_cells + (2 * fin_extra_bits if antipa else 0)
        # Range table: an `EmitLogUpPull` is one lookup per source row against its own
        # multiplicity column, so today each range-checked limb column costs 2^w cells. With a
        # pull of many source terms sharing one multiplicity (not in the IR) it is 2^w once.
        # A pull has one source table, so the 16-row Antipa table pays for its own pulls too.
        tables = 2 if antipa else 1
        per_pull = 0 if variant == "bits" else tables * c["lookups"] * 2**w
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
    for antipa in (False, True):
        for w, l in ((4, 64), (8, 32), (16, 16)):
            lq = solinas_lq(w, l, max(sum(abs(x) for x in r) for r in fold_matrix(w, l)))
            cases.append(("solinas", w, l, lq, antipa))
    for args in cases:
        t = total(*args)
        print(f"{t['variant']:22s} {t['ec_rows']:5d} x {t['ec_cols']:5d}"
              f" {t['today_ir']:10,d} ({base / t['today_ir']:4.1f}x)"
              f" {t['shared_mult']:11,d} ({base / t['shared_mult']:4.1f}x) {t['lookups_per_row']:5d}"
              f"   carries {t['carries']}x{t['carry_bits']}b g={t['g']} Lq={args[3]}")


if __name__ == "__main__":
    report()
