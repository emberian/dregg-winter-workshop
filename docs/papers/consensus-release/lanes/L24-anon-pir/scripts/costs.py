#!/usr/bin/env python3
"""L24 cost arithmetic for the pqois anonymity layer.  Run: python3 -I costs.py

Every constant below is tagged with where it comes from:
  [L17]   lanes/L17-remedies/report.md (construction A sizes)
  [L13]   lanes/L13-generalizations/report.md §1.2 (construction B size)
  [W]     W-work/notes-writes.md (lane W; section given)
  [P]     P-work/notes-pir.md (lane P; section given)
  [F]     F-work/notes-fees.md (lane F; section given)
  [OUTFOX] paperbin 2412.19937 Table 6/7
  [ASSUMED] my assumption, not measured by anyone I read
Outputs are arithmetic on those constants: [INFERRED] throughout.
"""
from math import log2, ceil, comb

KB, MB, GB, TB = 1e3, 1e6, 1e9, 1e12

def fmt(b):
    for u, s in ((TB, "TB"), (GB, "GB"), (MB, "MB"), (KB, "kB")):
        if b >= u:
            return f"{b/u:.3g} {s}"
    return f"{b:.0f} B"

# ---------------------------------------------------------------- sealing sizes
def ct_A(n):            # [L17] 166 + 1,120 n bytes
    return 166 + 1120 * n
CT_B = 1088 + 16        # [L13 §1.2] 1,088 B + AEAD tag
EK = 1184               # ML-KEM-768 encapsulation key
PAYLOAD = 400           # [ASSUMED] plaintext transfer incl. an ML-DSA-44 signature would be ~2.6 kB;
                        # 400 B models a hash-authorised or aggregated payload. Cell sizes below are
                        # therefore given as classes, not derived from this.
CELL_B = 1536           # [ASSUMED] small cell class for B-sealed items ("L = 1.5 kB" in the briefs)

print("== 1. What is being carried ==")
for n in (100, 2000):
    print(f" n={n}: A ciphertext {fmt(ct_A(n))}; B ciphertext header {CT_B} B; "
          f"slot keys of all operators {fmt(n*EK)}")

# ---------------------------------------------------------------- tokens
print("\n== 2. Admission token carried by each submission: bytes per round ==")
tok = [
    ("shuffle-minted hash token (preimage)", 32, "1 hash + set lookup", "this report §5.2 [INFERRED]"),
    ("VOLEitH AES linkable ring sig, ring 2^12", 10180, "47 ms (max prover/verifier)", "[F §5.1(b)] 2025/113 Table 1, Fig 9"),
    ("lattice blind signature BLNS", 22000, "not implemented; pi1 verify 0.62 s at issuance", "[F §1.1] 2023/77 Table 3"),
    ("STARK linkable ring sig, ring <= 2^13", 29000, "0.3 ms", "[F §5.1(a)] 2024/553 Tables 2, 4 (conjectured soundness)"),
    ("STARK linkable ring sig, ring >= 2^14", 38000, "0.3 ms", "[F §5.1(a)]"),
    ("threshold lattice blind sig (T<=16)", 115000, "1.27 s", "[F §2.1] 2025/1566 Tables 1, 3"),
]
for name, size, ver, src in tok:
    row = "  ".join(f"M={M}: {fmt(M*size):>8}" for M in (1000, 4096, 65536))
    print(f" {name:<42} {size:>7} B  {row}   verify: {ver}   {src}")
print(f" for scale, payload cells of {CELL_B} B: " + "  ".join(f"M={M}: {fmt(M*CELL_B)}" for M in (1000, 4096, 65536)))

# ---------------------------------------------------------------- mint shuffle (switching network)
print("\n== 3. Off-path mint: AsynchroMix switching network over Shamir shares, n=100, t<n/3 ==")
print(" [W §4.4] measured: 4,096 x 32 B at n=100 in ~2 min (Python prototype, 5 continents);")
print("          'each input requires each server to transmit nearly 30 kilobytes' = 32*6*log2(k)^2 bytes")
RTT = 0.328  # [W §4.4] worst RTT 328 ms in that experiment
for T in (4096, 65536, 2**20):
    rounds = int(log2(T)) ** 2
    per_input = 32 * 6 * rounds
    print(f" T={T:>8} tokens: {rounds} rounds (>= {rounds*RTT:.0f} s at 328 ms/round), "
          f"{fmt(per_input)} sent per server per token, {fmt(per_input*T)} per server per batch")

# ---------------------------------------------------------------- same network for sealed bids (batch venue)
print("\n== 4. Batch venue: the same switching network on whole cells (sealed bids), n=100 ==")
for M in (256, 1024, 4096):
    rounds = int(log2(M)) ** 2
    for L in (CELL_B, ct_A(100)):
        per_input = L * 6 * rounds
        print(f" M={M:>5} L={fmt(L):>8}: {rounds} rounds (>= {rounds*RTT:.0f} s), "
              f"{fmt(per_input*M)} sent per server per batch, client upload {fmt(100*L)} (one Shamir share per validator)")

# ---------------------------------------------------------------- quadratic designs on the hot path
print("\n== 5. Hot path, quadratic designs: bytes of PRG / field work per server per round = M*S*L, S=M ==")
AES = 3.9 * GB   # [W Part 7] Riposte §6.1 OpenSSL AES figure used by lane W as the 'ideal' rate
for M in (1000, 4096, 65536):
    for L in (CELL_B, ct_A(100)):
        vol = M * M * L
        print(f" M={M:>6} L={fmt(L):>8}: {fmt(vol):>8}  = {vol/AES:,.1f} core-s at 3.9 GB/s "
              f"(published prototypes ran 8-60x slower [W Part 7])")

# ---------------------------------------------------------------- linear chain of permuters
print("\n== 6. Hot path, linear secret-shared shuffle chain (Clarion / 2024/1936 shape) ==")
def all_corrupt(n, f, k):
    return comb(f, k) / comb(n, k) if k <= f else 0.0
for n in (100, 2000):
    f = (n - 1) // 3
    for k in (3, 5, 21, 28, f + 1 if n == 100 else 40):
        p = all_corrupt(n, f, k)
        tag = "0 (deterministic)" if p == 0 else f"2^{log2(p):.1f}"
        print(f" n={n} chain of k={k}: P[all permuters corrupt] = {tag}; "
              f"hop traffic at M=4096: {fmt(4096*CELL_B)} per hop, {fmt(4096*CELL_B*k)} per round; "
              f"M=65536: {fmt(65536*CELL_B*k)} per round")

# ---------------------------------------------------------------- relay path (onion)
print("\n== 7. Relay path through validators (layered ML-KEM, Outfox-style) ==")
print(" [OUTFOX Table 7] ML-KEM-768: packet create 1.13 ms (4 layers), per-hop processing 244 us")
for n in (100, 2000):
    f = (n - 1) // 3
    for h in (2, 3, 5):
        p = all_corrupt(n, f, h)
        print(f" n={n} h={h} hops: +{h*(1088+32)} B per cell (one KEM ct + tag per layer [INFERRED]), "
              f"P[every hop corrupt] = {p:.4f}")

# ---------------------------------------------------------------- PIR for ticket keys
print("\n== 8. Private fetch of ticket keys (Table K), ramp-coded Shamir PIR over n=100, t=33 ==")
print(" [P §A6] c=u=24, k=100: 410 kB up, 493 kB down, 20.2 MB scanned per validator per query at M=4096")
GF = (1 * GB, 4 * GB)   # [P] assumed GF(2^8) multiply-accumulate rate per core; only measurement is 0.71 GiB/s (2011)
for M in (256, 1024, 4096):
    table = M * 100 * EK
    frag = table / 24
    per_slot = M * frag
    print(f" M={M:>5} tickets/slot: table {fmt(table)}, fragment {fmt(frag)}, upload {fmt(M*100)} (M bytes x 100 servers), "
          f"scan per validator per slot if every ticket is fetched: {fmt(per_slot)} "
          f"= {per_slot/GF[1]:.1f}-{per_slot/GF[0]:.1f} core-s [ASSUMED 1-4 GB/s]")
print(" every validator must also receive the other operators' ticket keys each slot: "
      + ", ".join(f"M={M}: {fmt(M*100*EK/24)} coded" for M in (256, 1024, 4096)))

# ---------------------------------------------------------------- one-time signature sizes
print("\n== 9. Winternitz one-time signature size (formulas of WOTS+ as in RFC 8391 §3.1.1, from memory) ==")
from math import floor
for nbytes in (16, 24, 32):
    for w in (16, 256):
        lw = int(log2(w))
        len1 = ceil(8 * nbytes / lw)
        len2 = floor(log2(len1 * (w - 1)) / lw) + 1
        ln = len1 + len2
        print(f" hash {nbytes} B, w={w:>3}: len={ln:>3} chains, signature {ln*nbytes:>5} B, "
              f"verify <= {ln*(w-1):>5} hash calls")

# ---------------------------------------------------------------- PIR settings that stay live with 33 silent validators
print("\n== 10. Ramp-coded Shamir PIR, k=100 contacted, t=33: liveness and correction ==")
print(" needs t+u+c-1 answers [P §A3, Henry 2016/598 Obs. 4]; spare = 100 - needed;")
print(" unique decoding in one query corrects floor(spare/2) wrong answers [P §A2: v < (k-t)/2 for the uncoded case]")
REC = 100 * EK
for (c, u) in ((24, 24), (17, 17), (1, 17), (1, 1)):
    need = 33 + u + c - 1
    spare = 100 - need
    down = 100 * REC / c
    for M in (1024, 4096):
        frag = M * REC / u
        print(f" c={c:>2} u={u:>2}: needs {need:>3} answers, tolerates {spare:>2} silent or {spare//2:>2} wrong; "
              f"download {fmt(down):>8}; M={M}: scan {fmt(frag):>8} per validator per query, "
              f"{fmt(M*frag):>8} per validator per slot if every ticket is fetched")

# ---------------------------------------------------------------- repeated use of a short relay chain
print("\n== 11. Short relay chain used repeatedly from one address (n=100, f=33) ==")
for h in (3, 5):
    p = all_corrupt(100, 33, h)
    q = comb(67, h) / comb(100, h)        # chain entirely honest
    print(f" h={h}: P[all corrupt]={p:.4f}; P[all honest]={q:.4f}; "
          f"if corrupt relays stall every mixed chain, P[all corrupt | chain completes]={p/(p+q):.3f}; "
          f"P[at least one all-corrupt chain in 20 uses]={1-(1-p)**20:.2f}, in 50 uses={1-(1-p)**50:.2f}")
print(f" P[last relay corrupt] = {33/100:.2f}")
