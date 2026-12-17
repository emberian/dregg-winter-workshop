/-!
# Measured baselines beside our rows

Proofs of the same statements by other systems, measured on the same core as ours, with each
system's own security claim and where it comes from. The model does not price these; they are
the rows a cost table compares against.

`arxfloor`, 2026-12-17: persvati, one isolated Zen 5 core (bench-mode cpu 2, 4.0 GHz, box load
48 to 70), Plonky3 at `0d80373` (the tree's pin), witness and trace included; ours at `4498b7173`
on the Classical128 plan rows (rate 1/8). Logs: persvati
`/home/ember/mdpool/dww-arxfloor/run/{F1,P2,S-floor.q-*}.log`.
-/

namespace Dsig.Cost.Baselines

/-- One measured hash proof. Times in nanoseconds per compression or permutation. -/
structure HashRun where
  system : String
  hash : String
  instances : String
  proveNs : Nat
  proofBytes : Nat
  verifyUs : Nat
  security : String
  deriving Repr

def runs : List HashRun :=
  [ ⟨"p3-flock (FlockConfig::default, rate 1/2)", "BLAKE3", "2^16", 19300, 369664, 2750,
      "100 bits, the Flock paper's own analysis"⟩,
    ⟨"p3-flock (FlockConfig::default, rate 1/2)", "SHA-256", "2^15", 36700, 371712, 0,
      "100 bits, the Flock paper's own analysis"⟩,
    ⟨"p3-flock (FlockConfig::default, rate 1/2)", "Keccak-f", "2^14", 58100, 369664, 0,
      "100 bits, the Flock paper's own analysis"⟩,
    ⟨"Plonky3 STARK (KoalaBear, FRI, Poseidon2 Merkle)", "BLAKE3", "2^16", 292000, 3630000, 34000,
      "100 bits conjectured, 59 proven, by its own printout"⟩,
    ⟨"Plonky3 STARK (KoalaBear, FRI, Poseidon2 Merkle)", "Keccak-f", "10,922", 2590000, 1180000, 12600,
      "100 bits conjectured, 59 proven, by its own printout"⟩,
    ⟨"ours (slab, ArxCo, BinPcs plan row, rate 1/8)", "BLAKE3", "2^16", 109700, 382000, 0,
      "Classical128 under BinPcsPlan.Row.meets (conditional on CWYZ26_AffineBaseFoldSound)"⟩,
    ⟨"ours (slab, ArxCo, BinPcs plan row, rate 1/8)", "SHA-256", "2^15", 220700, 0, 0,
      "Classical128 under BinPcsPlan.Row.meets (conditional on CWYZ26_AffineBaseFoldSound)"⟩ ]

/- Where ours spends a BLAKE3 compression against Flock's (µs): commit 33.7 against 3.9, the
constraint argument 23.0 against 6.8 + 0.24, the opening 51.6 (15 of it grinding) against 7.8.
Our commit at `2^30` bits measures 2.07 ns per committed bit at rate 1/8 and 0.67 at rate 1/2
(`Dsig.Cost.Timing.run20261217`, same core): rate 1/2 alone would bring it to about 10.8 µs, still
2.8 times Flock's. -/

end Dsig.Cost.Baselines
