-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.SpanRegions
import PanZk.Zkvm.SamasikaBook.Sound

/-!
# What a proof of a span says

* `samasikaSpan_sound`: an accepted proof of the span's book is `Spanned`: a run of at least one block from the header under the
  root before to the header under the root after, each block a `Link`, and the outputs the tape of all of them.
* `Run.append`: two runs that meet at a root are one, so a span of spans is a span, by whoever proves the blocks of both.
* `one_draw`: a key of the stake table has one output for a slot and a seed, and one signing key.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## An accepted proof -/

theorem samasikaSpanBook_anchors_ok : checkBookAnchors samasikaSpanBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

set_option maxRecDepth 4000 in
theorem samasikaSpanBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ samasikaSpanBook.srcs, RegionSatisfiesContract samasikaSpanBook sponge (spanContracts H Q) src := by
  intro src m
  simp only [samasikaSpanBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e | e | e | e <;> rw [e]
  · exact span_region
  · exact path_region hs samasikaSpanBook _ fun _ _ _ _ _ => Iff.rfl
  · exact wots_region hs samasikaSpanBook _ fun _ _ _ _ _ => Iff.rfl
  · exact step_region hs

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a span. -/
theorem samasikaSpanBook_semantics {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem samasikaSpanBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Spanned H Q (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) (outsAt mem rec.ret) :=
  prove_sembook_sound samasikaSpanBook 0 samasikaSpanBook_anchors_ok sponge (spanContracts H Q) (samasikaSpanBook_regions hs) mem rec sem
    entry ok

/-- **What an accepted proof of the span's book says.** Lanes satisfying their compiled circuits, the state entry satisfied on region
`0` with status `0`, and the link facts (as in `samasikaRegion_sound`). -/
theorem samasikaSpan_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ samasikaSpanBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit samasikaSpanAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord samasikaSpanAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts samasikaSpanAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Spanned H Q (dgAt (entryPreRoots.map we) 0) (dgAt (entrySettledRoots.map we) 0) ((stateEntryOuts samasikaSpanAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract samasikaSpanBook samasikaSpanAbi 0 obl samasikaSpanBook_anchors_ok sponge
    (spanContracts H Q) (samasikaSpanBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
  have o : (stateEntryOuts samasikaSpanAbi obl).map we = outsAt mem (we entryWRet0) := by
    simp only [stateEntryOuts, samasikaSpanAbi, outsAt, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)
  rw [e, o]
  exact hC

/-! ## Runs that meet -/

/-- **Two runs that meet at a root are one**, of the blocks of both, and the tape goes on from the first to the second. -/
theorem Run.append : ∀ {k k' : Nat} {pre mid post t t₁ t₂ : Dg}, Run H Q k pre t mid t₁ → Run H Q k' mid t₁ post t₂ →
    Run H Q (k' + k) pre t post t₂
  | 0, _, _, _, _, _, _, _, a, b => by obtain ⟨rfl, rfl⟩ := Run.zero.1 a; exact b
  | k + 1, _, _, _, _, _, _, _, a, b => by
    obtain ⟨m, h, h', taken, l, c, r⟩ := Run.succ.1 a
    exact Run.succ.2 ⟨m, h, h', taken, l, c, Run.append r b⟩

/-- A run's ends are headers' roots, when it has a block. -/
theorem Run.ends : ∀ {k : Nat} {pre post t t' : Dg}, Run H Q (k + 1) pre t post t' → (∃ h, Opens H Q h pre) ∧ ∃ h, Opens H Q h post
  | 0, _, _, _, _, a => by
    obtain ⟨m, h, h', _, l, _, r⟩ := Run.succ.1 a
    obtain ⟨rfl, _⟩ := Run.zero.1 r
    exact ⟨⟨h, l.before⟩, h', l.after⟩
  | k + 1, _, _, _, _, a => by
    obtain ⟨m, h, _, _, l, _, r⟩ := Run.succ.1 a
    exact ⟨⟨h, l.before⟩, (Run.ends r).2⟩

/-! ## One output a slot -/

/-- **A place of the stake table has one output for a slot and a seed**, and one key to sign its block with: the table commits a key,
the key a leaf a slot, and the leaf the secret and the signing key. -/
theorem one_draw (nb : ¬ Broken H Q) {seed stakes out out' w w' : Dg} {slot e r : Word} {i : Nat}
    (a : Draw H Q seed stakes slot e r out w i) (b : Draw H Q seed stakes slot e r out' w' i) : out = out' ∧ w = w' := by
  obtain ⟨ρ, root, table, s, t, ⟨k₁, ⟨l, hl, p⟩, k₂⟩, ⟨t₁, c, t₂, t₃⟩, ⟨_, _, o⟩, _⟩ := a
  obtain ⟨ρ', root', table', s', t', ⟨k₁', ⟨l', hl', p'⟩, k₂'⟩, ⟨t₁', c', t₂', t₃'⟩, ⟨_, _, o'⟩, _⟩ := b
  obtain ⟨rfl, _⟩ := block_inj nb t₂ t₂' (t₃.trans t₃'.symm)
  obtain ⟨m, hm, q⟩ := c
  obtain ⟨m', hm', q'⟩ := c'
  obtain ⟨kk, _⟩ := block_inj nb t₁ t₁' (path_inj nb (hm.trans hm'.symm) q q')
  obtain ⟨rfl, _⟩ := block_inj nb k₂ k₂' kk
  obtain ⟨rfl, rfl⟩ := block_inj nb k₁ k₁' (path_inj nb (hl.trans hl'.symm) p p')
  exact ⟨o.trans o'.symm, rfl⟩

/-! ## An honest producer -/

/-- **Whoever holds a slot's secrets leads it when its output wins.** With the slot's leaf under their key, the key in the stake
table, and a message whose digits meet the target, the lead the book asks for exists, signed as `signWots` signs: the only
condition on the message is the sum of its digits, which a nonce brings about. -/
theorem led_of_secrets {seed stakes ρ root table msg : Dg} {slot e r stake total : Word} {i : Nat} (xs : List Dg)
    (hx : xs.length = wotsChains.toNat)
    (leaf : Q ρ (keyWots H xs wotsChains Dg.zero) ∧
      Climb H Q keyDepth (keyPlace e r).toNat (H ρ (keyWots H xs wotsChains Dg.zero)) root ∧ Q root (keyTag (keyPeriod e)))
    (place : Q (vrfKey H root e) ⟨stake, 0#64, 0#64, 0#64⟩ ∧ Climb H Q stakeDepth i (stakeLeaf H (vrfKey H root e) stake) table ∧
      Q table ⟨total, 0#64, 0#64, 0#64⟩ ∧ stakesOf H table total = stakes)
    (asked : Q (evalTag slot) seed ∧ Q ρ (H (evalTag slot) seed))
    (win : wins (vrfOut H ρ seed slot) stake.toNat total.toNat = true)
    (hm : digitSum wotsChains.toNat msg 0#64 = wotsTarget) :
    Led H Q seed stakes slot e r (vrfOut H ρ seed slot) msg :=
  ⟨keyWots H xs wotsChains Dg.zero, i, ⟨ρ, root, table, stake, total, leaf, place, ⟨asked.1, asked.2, rfl⟩, win⟩,
    signs_of_secrets H xs msg hx hm⟩

theorem keyPlace_toNat (e r : Word) (hr : r.toNat < 2 ^ 20) : (keyPlace e r).toNat = e.toNat % 64 * 1048576 + r.toNat := by
  unfold keyPlace
  have h63 : (e &&& 63#64).toNat = e.toNat % 64 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod e.toNat 6
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h63, Nat.shiftLeft_eq]
  have := Nat.mod_lt e.toNat (show 0 < 64 by decide)
  omega

theorem keyPeriod_toNat (e : Word) : (keyPeriod e).toNat = e.toNat / 64 := by
  unfold keyPeriod
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **A key has one leaf a slot**: two slots of one span of epochs with the same leaf are the same slot. A place in an epoch is
below `2^20` (`epoch_fits`). -/
theorem keyPlace_inj {e e' r r' : Word} (hr : r.toNat < 2 ^ 20) (hr' : r'.toNat < 2 ^ 20) (p : keyPeriod e = keyPeriod e')
    (k : keyPlace e r = keyPlace e' r') : e = e' ∧ r = r' := by
  have p := congrArg BitVec.toNat p
  have k := congrArg BitVec.toNat k
  rw [keyPeriod_toNat, keyPeriod_toNat] at p
  rw [keyPlace_toNat e r hr, keyPlace_toNat e' r' hr'] at k
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- The digest that names the state book in a statement. -/
def samasikaSpanBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List samasikaSpanStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms samasikaSpanBook_semantics samasikaSpan_sound Run.append Run.ends one_draw led_of_secrets keyPlace_inj

end PanZk.Zkvm.Samasika.Book
