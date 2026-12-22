# Thresholds and communication model for exact ML-KEM-768 key generation in honest-majority MPC
# over F_3329 with (packed) Shamir sharing. All counts are field elements; 12 bits each on the wire.
# Model (see report section 5): HIM extraction (each party deals one sharing per n - t outputs),
# king-based openings (n-1 shares to the king, n-1 values back), active-with-abort factor ACT on everything.
from math import ceil, floor, sqrt
BYTES = 1.5            # 12-bit elements
ACT = 2.0              # active security with abort, CGH+18-style overhead (upper estimate)
S_COEF, E_COEF, Z_BYTES = 768, 768, 32
BITS_SE = 4 * (S_COEF + E_COEF)   # CBD_2: 4 bits per coefficient -> 6144
BITS_Z = 8 * Z_BYTES              # 256

def thresholds(n, f, ell):
    """Privacy-first packing: privacy threshold t = f, degree D = f + ell - 1."""
    D = f + ell - 1
    live = n - 2 * D - 1          # max silent/malicious parties for which honest parties alone can reconstruct degree-2D products
    rel_unique = (n - D - 1) // 2 # release: wrong shares correctable by unique RS decoding
    gs_ok = (n - f) ** 2 > n * D  # Guruswami-Sudan + KeyValid handles f wrong shares at release
    return dict(D=D, priv=D - ell + 1, full=D + 1, live=live, rel_unique=rel_unique, gs=gs_ok)

def liveness_first(n, f, ell):
    D = f                           # degree fixed by robustness at n = 3f+1
    return dict(D=D, priv=D - ell + 1, partial_from=D - ell + 2, full=D + 1)

def gap_f(n, ell):
    """Largest f with privacy f AND generation liveness against f: n >= 3f + 2 ell - 1."""
    return floor((n - 2 * ell + 1) / 3)

def per_key_elements(n, t, ell):
    """Total elements sent network-wide for one ML-KEM-768 key (passive), packing ell."""
    rnd = n * (n - 1) / (n - t)    # one random (packed) sharing via HIM
    opn = 2 * (n - 1)              # king opening
    nb = 4 * ceil((S_COEF + E_COEF) / ell) + 8 * ceil(Z_BYTES / ell)   # packed bit-sharings
    spares = 0 if ell == 1 else 3  # spare sharings for x = 0 slots (see report)
    nb += spares
    bits = nb * (2 * rnd + opn)    # random x, random zero-slot degree-2D mask, open x^2 + mask
    if ell == 1:
        # unpacked: division by public scalar, CBD, NTT and A-hat products are local; open t-hat (768) via king
        tail = S_COEF * (rnd + opn)                 # masked opening of t-hat
    else:
        nred = ceil(S_COEF / ell) + ceil(Z_BYTES / ell)          # degree reduction of released sharings
        red = nred * (2 * rnd + opn)                             # double sharing + king opening
        nin, nout = ceil((S_COEF + E_COEF) / ell), ceil(S_COEF / ell)
        pairs = (nin + nout) * rnd                               # (rho, L(rho)) pairs for t-hat
        opens = (nin + nout) * opn                               # open v - rho, then L(v)
        tail = red + pairs + opens
    return ACT * (bits + tail)

def release_bytes(ell):
    return (ceil(S_COEF / ell) + ceil(Z_BYTES / ell)) * BYTES

if __name__ == "__main__":
    print("=== thresholds at n = 3f+1, privacy-first packing (t = f, D = f + ell - 1)")
    for n, ells in ((16, (1, 2, 3)), (100, (1, 4, 8, 12, 17)), (2000, (1, 50, 100, 223, 333))):
        f = (n - 1) // 3
        for ell in ells:
            th = thresholds(n, f, ell)
            print(f"n={n:5d} f={f:4d} ell={ell:4d}: D={th['D']:4d} learn-nothing<= {th['priv']:4d} "
                  f"partial-from {th['priv']+1:4d} full-from {th['full']:4d} | gen live vs {th['live']:4d} silent "
                  f"| release unique-decode errs {th['rel_unique']:4d} | GS+KeyValid ok at f errs: {th['gs']}")
    print("\n=== liveness-first packing (D = f): early-decryption coalition sizes")
    for n, ells in ((16, (2, 3)), (100, (4, 12, 25)), (2000, (100, 223, 500))):
        f = (n - 1) // 3
        for ell in ells:
            lf = liveness_first(n, f, ell)
            print(f"n={n:5d} f={f:4d} ell={ell:4d}: learn-nothing<= {lf['priv']:4d}, partial from {lf['partial_from']:4d}, "
                  f"full from {lf['full']:4d}; chain safety breaks at {f+1}")
    print("\n=== corruption-gap form: both privacy and liveness at f' = floor((n-2ell+1)/3)")
    for n, ells in ((16, (2, 3)), (100, (4, 8, 12, 13)), (2000, (100, 223, 250))):
        for ell in ells:
            print(f"n={n:5d} ell={ell:4d}: f'={gap_f(n, ell):4d} (chain f={(n-1)//3})")
    print("\n=== cost per key (active-with-abort estimate)")
    TSKE_PK = 2.15 * 1024
    rows = []
    for n, ell in ((16, 1), (16, 3), (100, 1), (100, 12), (2000, 1), (2000, 223)):
        f = (n - 1) // 3
        tot = per_key_elements(n, f, ell) * BYTES
        per = tot / n
        rel = release_bytes(ell)
        tske_per = n * TSKE_PK          # naive dealing lower bound per validator (sent = received)
        tske_tot = n * n * TSKE_PK
        enp = 56e3 * (f + 1)            # ENP24 round-1 per party per key, 56*T kB [via L6]
        a_ct = n * 1088 + 0             # construction A ciphertext body, ML-KEM-768 wrapping per validator
        rows.append((n, ell, per, tot, rel, tske_per, tske_tot, enp, a_ct))
        print(f"n={n:5d} ell={ell:4d}: per validator {per/1e3:8.1f} kB/key, network {tot/1e6:8.2f} MB/key, "
              f"release {rel:7.1f} B/validator | TSKE naive {tske_per/1e3:8.1f} kB/validator ({tske_tot/1e6:9.1f} MB total), "
              f"ENP24 round1 {enp/1e6:6.2f} MB/party | A: ct {a_ct/1e3:7.1f} kB, release 64 B")
    print("\n=== per validator per day (keys/day: 7200 at 12 s, 216000 at 400 ms), one key per slot")
    for n, ell, per, tot, rel, tske_per, tske_tot, enp, a_ct in rows:
        for label, k in (("12s", 7200), ("400ms", 216000)):
            print(f"n={n:5d} ell={ell:4d} {label:5s}: MPC {per*k/1e9:8.3f} GB/day ({per*k*8/86400/1e6:7.3f} Mbit/s), "
                  f"release-in-votes {rel*k/1e6:7.2f} MB/day | TSKE naive {tske_per*k/1e9:9.2f} GB/day")
    print("\n=== release traffic received per validator per key (all n votes gossiped)")
    for n, ell in ((16, 1), (16, 3), (100, 1), (100, 12), (2000, 1), (2000, 223)):
        print(f"n={n:5d} ell={ell:4d}: {n*release_bytes(ell)/1e3:9.1f} kB/key received; A: {n*64/1e3:7.1f} kB; TSKE: {n*2.15*1024/1e3:8.1f} kB")
    print("\n=== unpacked generation + conversion of the released values (768 s coefficients + 32 z bytes) to packed storage")
    def m2(n, t, ell):
        rnd = n * (n - 1) / (n - t); opn = 2 * (n - 1)
        conv = (S_COEF + Z_BYTES) * ((1 + 1 / ell) * rnd + opn)   # pairs ([r_i] unpacked, [r] packed), open x_i - r_i
        return per_key_elements(n, t, 1) + ACT * conv
    for n, ell in ((16, 2), (100, 12), (2000, 223)):
        f = (n - 1) // 3
        D = f + ell - 1
        tot = m2(n, f, ell) * BYTES
        print(f"n={n:5d} ell={ell:4d} D={D}: per validator {tot/n/1e3:7.1f} kB/key, network {tot/1e6:8.2f} MB/key; "
              f"release {release_bytes(ell):6.1f} B sent, {n*release_bytes(ell)/1e3:7.1f} kB received; "
              f"GS+KeyValid decodes f errors: {(n-f)**2 > n*D}; full recovery needs {D+1} (safety breaks at {f+1})")
