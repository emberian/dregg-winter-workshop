# Prototype constructions: what is in Lean, and what a program runs

Every module of `dsig-v2/crates/dsig-dark-coord/src` and `dreggference/crates/dreggference-sdk/src` on 2026-12-22.
"Named" theorems are statements that exist in the file; whether the Rust is what they are about is the third column.

* **welded**: Rust and Lean check the same bytes in a test, or the Rust runs an artifact Lean emits.
* **model**: a Lean theorem about the construction, with no test that ties the Rust to it.
* **none**: no Lean.
* "L²" is `panzk-zkvm::solana_squared`.

## Promoted today

| Construction | Lean | Rust | In L² |
|---|---|---|---|
| Guardian recovery and device rotation | `PanZk.Bushel.GuardedWallet`: `release_sound`, `release_one_event`, `funds_need_quorum`, `finish_needs_guardians`, `freeze_revokes`, `policy_of_key`, `guarded_account` | `solana_squared/guarded_wallet.rs` | `VkDesc::GuardedWallet`, signed or stripped |
| The wallet model's recovery | `PanZk.Bushel.PqSmartWallet`: `other_posts_do_not_block`, `laneOf_inj` | none (`solana_squared/guarded_wallet.rs` runs the same recovery) | model of an L1 wallet |
| Sequential beacon | `Dsig.Crypto.PqSequentialBeacon`: `verify_output`, `beacon_unique`, `opening_sound`, `sequential`, `temporal_gate_output`, `clock_output`, `clock_rounds` | `dsig-dark-coord/src/pq_vdf.rs` | `solana_squared/clock.rs`, for a receiver that asks for it |
| PayWord streams | `PanZk.Zkvm.SolanaSquaredPayWord`: `settle_pays`, `settle_needs_word`, `settle_accepted`, `paid_is_settled`, `never_over_cap`, `outflow_before_expiry`, `channel_account` | `solana_squared/payword.rs` | `VkDesc::PayWord` |
| A payee by its name | `SolanaSquaredPayWord.one_owner` | `payword::{name_key, owned_by}` | the account at the name's key |

What the promotion changed:

* **The wallet could be stuck for good.** Anyone could post the one pending recovery request, and only a device quorum could
  end it. With the devices lost, a stranger's request held the slot and no guardian could help. Each poster now has a slot.
* **A beacon opening chose its own tree.** `verify_checkpoint_opening` read the depth from the opening and accepted places
  that no chunk has. It takes the chunk count from its caller now.
* The domain tag's comment left out the length that the code hashes.

## `dsig-dark-coord`

| Module | Lean | Tie | Used outside the crate |
|---|---|---|---|
| `active` | `DarkCoord.DarkFbaSound`: `spdz_mac_forgery_bound`, `beaver_triple_sacrifice_sound` | model | no |
| `authmesh_gate` | `PanZk.Bushel.AuthmeshPolicyGate`, `PanZk.Authmesh.DecisionSound` | model | sdk test |
| `cce` | `DarkCoord.CceSound`: `collision_free_profile_farkas_locked` | model | no |
| `circuit`, `witness`, `seal` | `DarkCoord.R1csGadgets`, `R1csBuilder` | through `tape_loader` | no |
| `committee` | `DarkCoord.CollabProverPrivacy` | model | no |
| `cuckoo_module_ble` | `Crypto.CuckooModuleBleRbe`: `cuckoo_ble_ind_cpa_security_bound`, `hiding_lnp_ble_escrow_grief_free_sound` | model | sdk naming, protocol lab |
| `dark_dispatch` | `ShieldedDispatch.planCircuit_sound`, `sumCircuit_sound`, `accepted_dispatch` | Lean's circuits, by shape | `solana_squared::shielded_dispatch` |
| `dark_fba` | `DarkCoord.FbaSound.batchTape_sound`, `FbaBatchSound.batchR_sound`, `DarkFbaSound.checkDarkFbaCert_sound` | welded through `tape_loader` | `dark_batch`, router |
| `gate_slot` | none of its own (`GuardedWallet.release_sound` is about the same schedule leaf with one key) | none | sdk naming |
| `gr128_flow_fba` | `Crypto.GaloisRingRlweFba`: `verifiable_partial_shift_detection_sound` | model | no |
| `lwe_estimator` | none | none | no |
| `pq_adaptor_sig` | `Crypto.RlweIpfeAndPqAdaptor`: `pq_adaptor_adapt_completeness`, `pq_adaptor_extract_sound` | model | router |
| `pq_ptlc` | `Crypto.PqPtlcUnboundedHops`: `ptlc_verified_hop_link_atomic_extract_or_msis` | model | router |
| `pq_vdf` | `Crypto.PqSequentialBeacon` | welded | L² clock, `sec_gated_release` |
| `prefix_market` | none | none | no |
| `proof` | none for the proof engine | none | no |
| `proof_workpool` | `Crypto.ProofWorkpool`: `atomic_proof_exchange_fairness` | model | no |
| `rlwe_ipfe` | `Crypto.RlweIpfeAndPqAdaptor`: `rlwe_ipfe_eval_correct`, `rlwe_ipfe_ind_cpa_prhl_reduction` | model | no |
| `sec_gated_release` | `Crypto.SecGatedRelease`: `sec_exact_integer_reconstruction`, `sec_gated_ind_cpa_prhl_reduction`; its temporal gate, `PqSequentialBeacon.temporal_gate_output` | model | sdk naming |
| `tape_loader` | `DarkCoord.ClearingR1csEmit.decodeR1csTape_encodeR1csTape` | welded: loads Lean's pinned bytes | no |
| `vole_psi` | `Crypto.AjtaiVerkleAndVolePsi`: `rbokvs_vole_psi_128_and_320_bounds` | model | no |

None of these but `pq_vdf` is reached from L². The next with a use there is `dark_fba` (its proof already settles in `dark_batch`).

## `dreggference-sdk`

Two modules have Lean of their own: `oblivious_naming` (`Dreggference.ObliviousNaming`: `obliviousNameCircuit_sound`,
`zero_reveal_name_syntax_and_gap_uniqueness_sound`, `pir_lookup_gap_verifies_existence_and_nonexistence`; welded, it runs the
emitted circuit) and `spine_vault` (`PanZk.Bushel.PrefixSpineSlabEmit.prefixSpineSlabCircuit_sound`; welded).
`coreceipt_flash` and `pool5_*` build instructions around circuits that Lean emits (`PanZk.Pool.*`), and have no Lean about
the builders.

| Modules | What they are | Lean |
|---|---|---|
| `bond_dispute`, `ed448_slash`, `fiat_escrow`, `hop_slash`, `operator_endpoint`, `pay_channel`, `pool_tab`, `pool5_association`, `pool5_ledger`, `pool5_memo`, `pool5_short`, `pq_receipt`, `pq_tab`, `root_refresh`, `scan_slash` | instruction builders for the closed `dreggference-program` | none |
| `calltree_delivery`, `capability_directory`, `delegated_watch`, `named_recipient`, `payment_intent`, `personal`, `preflight`, `provider_market`, `service_bill`, `service_watch`, `uniform_memo` | client policy and delivery | none |
| `dreggfi_router` | routing and planning over the above | none |
| `recovery_shards` | an encrypted archive cut in three, two of which restore it | none |

`pay_channel` and `pq_tab` build for a program that is closed on Devnet; on L² `payword` is what does their work.
**`recovery_shards` is not guardian recovery** and nothing here replaces it: it stores data, gives nobody authority, and
`personal/recovery`, `calltree_delivery` and the node's archive use it.

## Retired

* `DRGWIBE1`: gone in 1d91db532, with its wire format, court, daemon routes and wallet calls. `gate_slot` releases an escrow to
  one claimant in its place. The Lean model of the removed mode stays in `Crypto.WitnessKemAndPolicyRabe`, and its header says so.
* `coreceipt_flash`, `dreggference-p3` and the rest of `dreggfi-devnetd` are the same lane's
  (`opus-purge-drgwibe1-old-devnet-and-p3`), and were in the tree when this was written.

## Measured

On dregg-forge (16 vCPU, shared, not an isolated bench core), `measure` profile, three runs under the bench lock.

| | |
|---|---|
| A payment at the payee's meter | 5.6 to 5.8 million a second, one thread, 32 bytes each |
| 100,000 payments settled | one leg of one action; the batch with it, the funding and the refund received in 24 to 33 ms |
| A clock of two slots of 65,536 steps | made in 22 to 32 ms, replayed in 11 to 28 ms |
| The recovery tests: a batch of seven wallet moves and one with stripped signatures, proved and received | 0.9 to 1.0 s |

## Open

* **The ledger's slots are the proposer's word, on every network.** `Action::Tick` asks for nothing, and every delay in L² (the wallet's recovery,
  a channel's expiry, the gates') is counted in them. A node puts one tick in each batch, so there a delay is a number of batches, whether they take
  a second or a day; members make the batch again and refuse one that ticks more often, and the L1 program does not see it. L1's clock bounds another count, the slot of
  the batch's tip, which the ledger's delays do not read. Only a vault that is wound out has the ledger's slots go on with Solana's. `clock.rs` prices
  them for a receiver that keeps a clock, and only its test does.
* The step ledger (`solanaSquaredStepBook`) takes wallet and channel legs as claims, checked beside its proof, not in it.
* `sequential` has no probability in it, and nobody has measured the fastest hardware for one step.
* Names on L² go to whoever creates the account first. The zero-reveal registration circuit is not checked there.
* The guardians' ML-KEM keys are not looked at: a release is checked by its seed's hash and its path.
