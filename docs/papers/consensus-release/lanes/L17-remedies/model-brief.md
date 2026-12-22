## Our model (read this first; it is the yardstick)
Primitive ("EPE"): encryption to a monotone access structure over atoms, atom = (authority, event-tag). Each atom has a public
encapsulation key published before the event (construction A: each operator commits a Merkle tree of per-slot ML-KEM-768 keys,
one key per (operator, slot)). When the event happens each authority RELEASES the atom's secret (a 64-byte seed) once, publicly,
independent of any ciphertext. Validators/authorities NEVER see ciphertexts and never do per-ciphertext partial decryption.
Anyone holding >= t releases for a slot opens every ciphertext sealed to that slot.
Current ciphertext: n x (1,088 B ML-KEM ct + 32 B share) + 166 B, i.e. 112,198 B at n=100, 2,240,198 B at n=2000, t = 2n/3 (67/100, 1334/2000).
Threat: static corruption of up to t-1 members; additionally honest members' per-slot seeds may be released below threshold
(so the adversary may hold up to t-1 secret keys for the slot); members register their own keys with no well-formedness check
(rogue keys). Release must be per (authority, event) and ciphertext-independent. Post-quantum required.
Negative results we want remedied:
 (1) shared-randomness multi-recipient compression (one u = A^T r + e1, per-member v_i) is broken: 3 rogue keys recover r;
     1,024 released honest seeds (below t=1334, n=2000) recover r by least squares over the integer equations e_i^T r - s_i^T e1 + e2_i.
 (2) No non-inclusion privacy: a slot key opens every ciphertext sealed to the slot, incl. ones the block left out. Known PQ
     batched threshold encryption (Tree-BTE RLWE, 2026/2463) is 0.89 MB/ciphertext, ~20 s per server per 1,024 batch.
 (3) Ciphertext linear in n ("trivial" construction in the silent-threshold literature, which seeks sublinear).
