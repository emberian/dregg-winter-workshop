-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.KeyFile

/-!
# Which program a verification key is of

`Guest.key` derives a key and searches while it does: `Opt.search` for each program's rewriting, `constDups`
for the words to merge. `verifyKeyCert elf plan cert K` decides that `K` is a key of the ELF from a
certificate `cert` that carries what the searches found, one rewriting per lifted program and the merged words.
It searches for nothing: it expands the plan from the ELF's own instructions, checks the rewritings, lays out
the key and compares it with `K` on the renamed words, each in one pass (tables are hashed).
`verifyKeyCert_halts`: a proof under a checked key proves a run of that ELF. `mkKeyOptCert_complete`: every key
that `Guest.key` derives has a certificate.

**The binding.** `BindsElfToVk He Hv ed vd` is a statement about two digests: a file of digest `ed` is an RV64
ELF, and some plan and certificate check a key whose bytes have digest `vd`. It is about public data, fixed when
the program is deployed, and `KeyBinding.check` decides it from a witness. Someone proves it once.
`vk_proof_halts_elf_of_binding_proof` is what a receiver has who holds the two digests, accepts that one proof
and then accepts a proof under `vd` with public words `io`: a file of digest `ed` is a program that on some
private input halts with code `0` having written `io`. The receiver runs no part of `rv-key` and trusts no
record of someone else's run; the ELF, the plan and the key are the witness of the binding's proof.
`certified_file_halts` is the same for a receiver who holds the ELF file.

`Hv` is the hash of the key's `SLCL` bytes, the digest every proof of `dsig_slab::slab_circuit` is bound to.
The bytes determine the key (`keyBytes_inj`), so the alternative the theorems leave is two byte strings,
both named, with one digest. A checked key need not be the one `Guest.key` derives, so the binding does not
give `Recomputed`; it gives `Stands` (`KeyBinding.Binds.stands`), which is all `registered_received` and a registry
(`SlabKey.accepts_means`) take from it.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig Dsig.Compiler.Arx
open Dsig.Compiler.SlabKey (Rels Key Refines Stands Recomputed keyBytes keyBytes_inj)

set_option autoImplicit false

/-! ## The certificate -/

/-- What the searches of `Guest.key` found: the rewriting of each lifted program, and the words of the raw
key to merge, each with the word it goes to. Neither is trusted. -/
structure KeyOptCert where
  progs : Array TOpt
  dups : List (Nat × Nat)

/-- The raw key of an ELF and a plan under the certificate's rewritings, checked. -/
def certRaw (e : Elf) (plan : List Piece) (cert : KeyOptCert) : Option Key :=
  (Guest.mk e plan).lifted.bind fun r => (expandWith cert.progs r).bind (Expanded.key e)

/-- **`K` is a key of the ELF**, from the certificate. -/
def verifyKeyCert (e : Elf) (plan : List Piece) (cert : KeyOptCert) (K : Key) : Bool :=
  (certRaw e plan cert).any fun K₀ =>
    let σ := (mergeDups K₀.base.numWords cert.dups).1
    squashOk idle (fun i => σ.getD i 0) K₀ K

/-- The certificate of a guest's key. -/
def mkKeyOptCert (g : Guest) : Option KeyOptCert :=
  g.lifted.bind fun r =>
    let os := searchOpts r
    (expandWith os r).bind fun x => (x.key g.elf).map fun K₀ => ⟨os, constDups K₀⟩

/-- **Every witness of a checked key proves a run of the ELF**, whatever plan and certificate it was checked
with: on some private input the program halts with code `0` having written the bytes that are the key's public
words. Who discharges `hR`, `hC`, `hM`: the node, as for `Guest.key_halts`. -/
theorem verifyKeyCert_halts {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e) {e : Elf}
    {plan : List Piece} {cert : KeyOptCert} {K : Key} (h : verifyKeyCert e plan cert K = true) {io : List Word}
    (hp : K.proves R io) : (Guest.mk e plan).Halts io := by
  obtain ⟨K₀, hraw, hsq⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 hraw
  obtain ⟨x, hx, hK⟩ := Option.bind_eq_some_iff.1 h1
  exact expandWith_halts hR hM hr hx hK (squashOk_refines (R := R) (idle_sat hC) hsq io hp)

/-- `verifyKeyCert_halts` at the node of `rvNode`, with nothing assumed of the node's relations. -/
theorem verifyKeyCert_halts_node {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) {e : Elf}
    {plan : List Piece} {cert : KeyOptCert} {K : Key} (h : verifyKeyCert e plan cert K = true) {io : List Word}
    (hp : K.proves (rvNode F node) io) : (Guest.mk e plan).Halts io :=
  verifyKeyCert_halts (rvNode_arxRel F node) (rvNode_arxComplete F node)
    (fun e => memRel_of_accepted hn (rvNode_memAccepted F node e)) h hp

/-- **Every derived key has a certificate.** -/
theorem mkKeyOptCert_complete {g : Guest} {K : Key} (h : g.key = some K) :
    ∃ cert, mkKeyOptCert g = some cert ∧ verifyKeyCert g.elf g.plan cert K = true := by
  obtain ⟨⟨x, K₀⟩, hraw, hsq⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx', hmap⟩ := Option.bind_eq_some_iff.1 hraw
  obtain ⟨K₁, hK, he⟩ := Option.map_eq_some_iff.1 hmap
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx'
  refine ⟨⟨searchOpts r, constDups K₁⟩, ?_, (Option.any_eq_true ..).2 ⟨K₁, ?_, squash_ok hsq⟩⟩
  · simp only [mkKeyOptCert, hr, Option.bind_some, hx, hK, Option.map_some]
  · simp only [certRaw, show (Guest.mk g.elf g.plan).lifted = some r from hr, Option.bind_some, hx, hK]

/-! ## The binding of two digests -/

/-- What shows that an ELF digest and a key digest belong together. -/
structure KeyBinding where
  file : ByteArray
  plan : List Piece
  cert : KeyOptCert
  key : Key

section Binding
variable {De Dv : Type} (He : ByteArray → De) (Hv : ByteArray → Dv)

/-- `w` shows that `vd` is the digest of a key of the program of digest `ed`: the file is an RV64 ELF, the key
is checked against it, and the key's bytes are the key's alone. -/
def KeyBinding.Binds (w : KeyBinding) (ed : De) (vd : Dv) : Prop :=
  He w.file = ed ∧ (∃ e, Elf.parse w.file = .ok e ∧ e.is64 = true ∧ verifyKeyCert e w.plan w.cert w.key = true) ∧
    w.key.FitsU32 ∧ Hv (keyBytes w.key) = vd

/-- **`vd` is the digest of a key of a program of digest `ed`.** -/
def BindsElfToVk (ed : De) (vd : Dv) : Prop := ∃ w : KeyBinding, w.Binds He Hv ed vd

/-- The program that decides a binding from its witness: what a proof of `BindsElfToVk` runs. -/
def KeyBinding.check [DecidableEq De] [DecidableEq Dv] (w : KeyBinding) (ed : De) (vd : Dv) : Bool :=
  decide (He w.file = ed) &&
    (match Elf.parse w.file with
      | .ok e => e.is64 && verifyKeyCert e w.plan w.cert w.key
      | .error _ => false) &&
    decide w.key.FitsU32 && decide (Hv (keyBytes w.key) = vd)

theorem KeyBinding.check_iff [DecidableEq De] [DecidableEq Dv] (w : KeyBinding) (ed : De) (vd : Dv) :
    w.check He Hv ed vd = true ↔ w.Binds He Hv ed vd := by
  unfold KeyBinding.check KeyBinding.Binds
  cases Elf.parse w.file <;> simp [and_assoc]

variable {He Hv}

/-- The key `Guest.key` derives for a file has a binding. -/
theorem binds_of_key {file : ByteArray} {e : Elf} (hf : Elf.parse file = .ok e) (h64 : e.is64 = true) {plan : List Piece}
    {K : Key} (hK : (Guest.mk e plan).key = some K) (hfit : K.FitsU32) :
    BindsElfToVk He Hv (He file) (Hv (keyBytes K)) := by
  obtain ⟨cert, -, hc⟩ := mkKeyOptCert_complete hK
  exact ⟨⟨file, plan, cert, K⟩, rfl, ⟨e, hf, h64, hc⟩, hfit, rfl⟩

/-- **A bound key digest names one key, and a proof under it is of the program**: a key `k` whose bytes have
the digest `vd` is the binding's key, so what it proves is a run of the bound file, or the bytes of the two keys
are a collision of `Hv`. Who discharges `hk` and `hfit`: the verifier that loaded `k` from bytes of digest
`vd`, all of whose fields are `u32`. -/
theorem certified_vk_links_to_elf {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e)
    {w : KeyBinding} {ed : De} {vd : Dv} (hw : w.Binds He Hv ed vd) {k : Key} (hfit : k.FitsU32) (hk : Hv (keyBytes k) = vd) :
    CollisionIn Hv [keyBytes k, keyBytes w.key] ∨
      ∃ e, Elf.parse w.file = .ok e ∧ e.is64 = true ∧ Refines (k.proves R) (Guest.mk e w.plan).Halts := by
  obtain ⟨-, ⟨e, he, h64, hc⟩, hwf, hv⟩ := hw
  rcases eq_or_collisionIn_pair (hk.trans hv.symm) with h | h
  · obtain rfl := keyBytes_inj hfit hwf h
    exact .inr ⟨e, he, h64, fun io hp => verifyKeyCert_halts hR hC hM hc hp⟩
  · exact .inl h

/-- **One proof of the binding, then only proofs under the digest.** The receiver holds the digests `ed` and
`vd`. `binding` is the soundness of the system in which the binding was proved, for the one proof made when the
program was deployed: `w` is its witness, or `BadBinding`. `run` is the soundness of the verifier of the guest's
proof: a key `k` of digest `vd` has a witness with the public words `io`, or `BadRun`. Then the file `w.file` of
digest `ed` is an RV64 program that on some private input halts with code `0` having written `io`'s bytes, or
the two keys' bytes collide under `Hv`. -/
theorem vk_proof_halts_elf_of_binding_proof {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e)
    {w : KeyBinding} {ed : De} {vd : Dv} {BadBinding BadRun : Prop} (binding : BadBinding ∨ w.Binds He Hv ed vd) {k : Key}
    {io : List Word} (run : BadRun ∨ (k.FitsU32 ∧ Hv (keyBytes k) = vd ∧ k.proves R io)) :
    BadBinding ∨ BadRun ∨ CollisionIn Hv [keyBytes k, keyBytes w.key] ∨
      (He w.file = ed ∧ ∃ e, Elf.parse w.file = .ok e ∧ e.is64 = true ∧ ∃ n, e.Writes n (io.map (·.setWidth 8))) := by
  rcases binding with hb | hw
  · exact .inl hb
  rcases run with hb | ⟨hfit, hk, hp⟩
  · exact .inr (.inl hb)
  rcases certified_vk_links_to_elf hR hC hM hw hfit hk with h | ⟨e, he, h64, href⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨hw.1, e, he, h64, href io hp⟩))

/-- `vk_proof_halts_elf_of_binding_proof` when the binding's proof shows only that a witness exists. The two keys
of a collision are then `k` and a key bound to the same pair of digests. -/
theorem bound_vk_halts {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e) {ed : De} {vd : Dv}
    {BadBinding BadRun : Prop} (binding : BadBinding ∨ BindsElfToVk He Hv ed vd) {k : Key} {io : List Word}
    (run : BadRun ∨ (k.FitsU32 ∧ Hv (keyBytes k) = vd ∧ k.proves R io)) :
    BadBinding ∨ BadRun ∨ (∃ w : KeyBinding, w.Binds He Hv ed vd ∧ CollisionIn Hv [keyBytes k, keyBytes w.key]) ∨
      ∃ file e, He file = ed ∧ Elf.parse file = .ok e ∧ e.is64 = true ∧ ∃ n, e.Writes n (io.map (·.setWidth 8)) := by
  rcases binding with hb | ⟨w, hw⟩
  · exact .inl hb
  rcases vk_proof_halts_elf_of_binding_proof hR hC hM (.inr hw : BadBinding ∨ _) run with h | h | h | ⟨hf, e, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨w, hw, h⟩))
  · exact .inr (.inr (.inr ⟨w.file, e, hf, h⟩))

/-- **For a receiver who holds the program's file**: the run is of that very file, or the file and the
binding's collide under `He`. The receiver's work on the file is its digest. -/
theorem certified_file_halts {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e) {w : KeyBinding}
    {file : ByteArray} {vd : Dv} {BadBinding BadRun : Prop} (binding : BadBinding ∨ w.Binds He Hv (He file) vd) {k : Key}
    {io : List Word} (run : BadRun ∨ (k.FitsU32 ∧ Hv (keyBytes k) = vd ∧ k.proves R io)) :
    BadBinding ∨ BadRun ∨ CollisionIn Hv [keyBytes k, keyBytes w.key] ∨ CollisionIn He [file, w.file] ∨
      ∃ e, Elf.parse file = .ok e ∧ e.is64 = true ∧ ∃ n, e.Writes n (io.map (·.setWidth 8)) := by
  rcases vk_proof_halts_elf_of_binding_proof hR hC hM binding run with h | h | h | ⟨hf, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rcases eq_or_collisionIn_pair hf.symm with e | hc
    · exact .inr (.inr (.inr (.inr (e ▸ h))))
    · exact .inr (.inr (.inr (.inl hc)))

end Binding

/-- **What a registry needs of a key, from its binding**: the entry that `SlabKey.accepts_means` and
`Stands.refines_or_collision` take, with no derivation run by the registry. -/
theorem KeyBinding.Binds.stands {De : Type} {He : ByteArray → De} {Hv : ByteArray → Digest50} {R : Rels} (hR : ArxRel R)
    (hC : ArxComplete R) (hM : ∀ e, MemRel R e) {w : KeyBinding} {ed : De} {vd : Digest50} (hw : w.Binds He Hv ed vd) :
    ∃ e, Elf.parse w.file = .ok e ∧ Stands R (fun k => Hv (keyBytes k)) (Guest.mk e w.plan).Halts vd w.key := by
  obtain ⟨-, ⟨e, he, -, hc⟩, -, hv⟩ := hw
  exact ⟨e, he, hv, fun io hp => verifyKeyCert_halts hR hC hM hc hp⟩

#assert_std_axioms verifyKeyCert_halts verifyKeyCert_halts_node mkKeyOptCert_complete KeyBinding.check_iff binds_of_key
  certified_vk_links_to_elf vk_proof_halts_elf_of_binding_proof bound_vk_halts certified_file_halts KeyBinding.Binds.stands

end RvLift.Arx
