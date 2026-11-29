# Active security for the threshold Matrix-LWE side of the 3-custodian mesh

Code: `crates/dark-fhe-active` (`wf.rs`, `coheld.rs`, `gate.rs`, `decrypt.rs`, `party.rs`, `wire.rs`, `bin/fhe_active_3proc.rs`, `bin/bench_fhe_active.rs`).
Lean: `lean/Hfhss/ActiveFhe.lean`.
Results: `validation/results/fhe_active_malicious_suite.json`, `validation/results/fhe_active_bench.json`.

Scheme: `Q5 = 251 * 241 * 239 * 233 * 229`, `d_LWE = 2048`, ternary key shares `S_p` (`2048 x K`), as in `dark_pouw::bonsai_ternary_pouw`. Threat model: three custodians, at most one malicious, security with abort.

## 1. What the semi-honest path allowed

A custodian could use any key share, publish any body share `B_p = A S_p + Delta x_p + e_p` (wrong key, wrong message share, large noise) and feed any partial decryption `-A S_p W` into the joint rounding. A check on the decrypted value would not repair this: for one injected deviation the rounded value is right or wrong depending on the secret noise (`postcheck_depends_on_noise`), so the verifier's decision leaks it. This is the selective-failure pattern of ePrint 2026/3039.

## 2. Protocol

**Co-held components.** Every secret value custodian `p` uses is the sum of two components modulo `Q5`, one co-held with each peer.

| Value | How it is split |
|---|---|
| key share `S_p`, key-share error `E_p` | once, at key generation: one component from the pair seed, the other sent explicitly |
| noise `e_p` of a body share | both components derived from the pair seeds (`+-1` w.p. `1/16` each; six components give variance `3/4`, `|e| <= 6`) |
| decryption mask `rho_p` (uniform) and flooding `phi_p` (`|phi| <= B` per component) | both components derived from the pair seeds, bound to batch, ciphertext and weight |
| message share `x_p` | split by the client |

Noise and flooding are inside their bounds whenever one of the two holders is honest, with no range proof.

**Key generation.**
1. `p` commits to `S_p` with the lattice PCS (`s_root`) and distributes the components. Each co-holder announces a digest of its component.
2. `A_key` (`112 x 2048`) is derived from the three roots and the six digests.
3. `p` publishes `P_p = A_key S_p + E_p mod Q5` and a proof that it is such a sample with ternary `S_p` (the committed one) and ternary `E_p` (`wf.rs`). The 112 rows count against the sample budget of the key.
4. Everyone verifies the proof. The two co-holders check `A_key S' + E' = P_p` for their components by exchanging digests of their halves.

The components are fixed before `A_key`. If `S' != S_p` in some coordinate modulo one of the five primes, each row of `A_key` matches with probability at most `3 / 229` (`coheld_binding_three_targets`), so the co-held key is the proved one except with probability `(3/229)^112`.

**Fingerprints.** The two co-holders of `p` derive from their own pair seed a key that `p` does not know: `eta in Z_Q5^{K x 8}` and `xi in Z_Q5^{N x 8}`. When a weight `W` loads, each stores `S' eta` and `S' W xi` (`2048 x 8` residues each).

**Share encryption.** `p` publishes `B_p`. Each co-holder computes its half `A (S' eta) + (Delta x' + e') eta`, they exchange halves, and accept iff `B_p eta` is their sum. Only accepted body shares (`Checked<BodyShare>`) can be summed into the ciphertext.

**Partial decryption.** After the miner's product is publicly settled (`Settled`), `p` publishes `d_p = -A S_p W + rho_p + phi_p`. Each co-holder computes `-A (S' W xi) + (rho' + phi') xi`, and they accept iff `d_p xi` is the sum of the halves. This is the direct linear check of 2026/3039 with the hint `S_p W` in the role of the database: the verifier keeps a fingerprint of it and never forms `A S_p W`.

**Release.** A custodian sends the client its four mask components `rho` and the public value `Y5 + offset + d_0 + d_1 + d_2` only from the `Settled` product of this ciphertext and weight and from `Checked<PartialDec>` values for this decryption. The client opens if the three public values agree and both copies of each mask component agree.

For a published `Y + e` the residual of either check is `e key` (`fingerprint_residual_indep`): the decision does not depend on plaintext, noise or masks, and it is taken before any value that depends on the plaintext exists in the clear.

## 3. Lean (`Hfhss.ActiveFhe`)

| Statement | Theorem |
|---|---|
| The residual of the check on `d + e` is `e . xi`, the same in any two executions | `fingerprint_residual_indep`, `fingerprint_residual_same` |
| A deviation with a nonzero entry is accepted for at most one value of that key coordinate; jointly over `tau` columns at most one tuple | `fingerprint_forgery_le_one`, `fingerprint_tau_forgery_count` |
| `tau = 8` over `GF(229)`: one tuple in `229^8 > 2^62` | `fingerprint_tau8_forgery_f229` |
| An error nonzero modulo `Q5` is nonzero modulo one of its primes | `crt5_nonzero` |
| If the publisher knows the key there is no bound | `tooth_fingerprint_known_key` |
| The zero-check forces `{-1, 0, 1}`; eight digits give `|Z| <= 3280` | `trit_of_zerocheck`, `trit_of_zerocheck_field`, `digits8_bound` |
| Extractor: the congruence modulo the PCS prime is an integer identity, so the published entry is `a . s + e mod Q5` | `wf_extract_nowrap` |
| Without the range bound on the quotient the conclusion fails | `tooth_wf_without_range` |
| Components fixed before `A_key` | `coheld_binding_le_one`, `coheld_binding_three_targets` |
| Rounding is exact while `|e| + 6B < Delta / 4`, and off by one just above | `flood_round_correct`, `tooth_flood_out_of_bound` |
| A check after decryption depends on the noise | `postcheck_depends_on_noise` |

The fingerprint theorems are per prime field; the step from `Z_Q5` is `crt5_nonzero`. The model is one output row. The soundness of the sumchecks and of the PCS opening is not formalised here; `wf_extract_nowrap` is the statement about what an accepted opening implies.

## 4. Malicious-custodian suite (`fhe_active_3proc --suite`, real processes, `K = N = 256`, `T = 2`)

Custodian 1 deviates. "Weakened" switches off the one named check in all verifiers.

| Deviation | Strict verifiers | Weakened check | Weakened verifiers |
|---|---|---|---|
| malformed key share (`+2` on one error entry, committed error unchanged) | 0 and 2 reject the proof (`ColumnSumcheck`) | proof | accept |
| key-share component that is not the committed share | 0 and 2 reject (`KeyShareComponents`) | co-held check | accept |
| wrong body share (`+Delta` on one entry) | 0 and 2 reject (`BodyFingerprint`), no ciphertext is formed | fingerprint | accept; opened product off by up to 6 |
| wrong partial decryption (`+3 Delta` on one entry) | 0 and 2 reject (`PartialFingerprint`), nothing is released | fingerprint | accept; opened entry off by 3 |
| partial decryption replayed from the previous batch | 0 and 2 reject (`Stale`) | freshness | accept; opened product off by up to `1.7e7` |

The honest run opens the exact integer product in both batches. `tests/protocol.rs` runs the same cases in one process, plus a replay with a rewritten header (rejected by the fingerprint) and two plaintexts per deviation.

## 5. Measurements (`K = 6144`, `N = 5120`, `T = 96`; shared laptop, 2 threads)

| | |
|---|---:|
| key-share proof | `518,700 B` (`506.5 KiB`) |
| commit to `S_p` (`2^24` entries) | `1.33 s` |
| prove | `19.2 s` |
| verify | `0.29 s` |
| published key share `P_p` | `3.45 MB` |
| fingerprints per co-held component | `164 KB` (hint of the owner: `41.9 MB`) |
| owner: body share / co-holder: half + tag | `1533 ms` / `11.9 + 3.8 ms` |
| owner: partial decryption / co-holder: half + tag | `287 ms` / `2.0 + 1.4 ms` |
| bytes exchanged per check | `3,840 B` per half |

Proof size by part, per PCS opening (two openings): commitments `149 KiB` (26 rank-12 commitments of `5,856 B`), cross terms `43 KiB`, final witness `35` to `41 KiB`, sumcheck and tier evaluations `17.5 KiB`. Build-box figures are requested and will be recorded separately.

## 6. Open

- **Proof size.** The target was below `64 KiB`; the proof is `506.5 KiB`, about 20 times below the `~10 MiB` of ePrint 2026/3042 and 8 times above the target. A single opening costs `~255 KiB` in this PCS, so merging the two columns would not reach it. The commitments would have to shrink in `dsig-lattice-pcs` itself.
- **Hiding.** The PCS is binding only. The key-share proof exposes 99 witness-dependent extension-field elements in its sumchecks and evaluations, plus the PCS openings. It is an argument of knowledge, not a zero-knowledge proof.
- **Soundness of the proof system** is not formalised: the Lean covers what an accepted opening implies, the linear checks and the rounding.
- **Joint rounding.** The checked partial decryptions are opened to a client. The layer pipeline (`bonsai27b_full_layer0_3proc`, Mode B) keeps the result shared and needs the checked masked value as the input of its rounding gate; that connection is not made, and Mode B still runs on unchecked values.
- **Message shares** are taken from the client already split. Inside the pipeline they are MPC shares, and the split would have to come from the authenticated sharing.
- **Flooding.** The bound is enforced and the rounding is proved exact under it. No statement is made about how much the flooding hides: `B = 2^10` against `Delta = 2^16` is not statistical smudging.
- **Trust model.** Co-holding makes key secrecy honest-majority: two colluding custodians can reconstruct the third key share.
- **Retries.** Each aborted run gives a deviating owner one guess at a fingerprint key (`229^-8`). The keys are per key and weight; a deployment that retries after an abort must re-derive them.
