-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCCountArx

/-! # What an accepted transparent sequence leaves to prove

`FlatCSound.flat_sound` says what the compiled sequence `FlatC.verify` and the opening accept, from a
relation for each run and a count of each run whose relation fails. Here the four receivers give both.

* `Laid G a n j`: run `j` of the sequence is a run of one of them, on a statement that it takes, at the
  layout its caller writes.
* `Laid.Rel t`: its relation on the bits `t` of a table: every lane's rows hold (word rows), the wiring
  holds, every product is right (the multiplier), every constraint of the programs holds (the hash
  prover).
* `Laid.counted`: when that relation fails, the run is counted, with the receiver's own bound `Laid.err`.
* `receivers_sound`: **for a circuit and public words with no witness, the compiled sequence and the
  opening accept together on at most `l X / |S| + No / D` of the pairs of challenges and opening coins**,
  `X` a bound on the runs' `err`.

What is left as hypotheses: `hplan`, that the runs' relations on one table give a witness (the plan is
built in Rust), and `hopen`, the opening's theorem on claims that every member table fails. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots Dsig.Verifier.ArxCPosRun
open Dsig.Verifier.ArxCPosModel
open Dsig.Spine (coinPairs)
open Dsig.Compiler.SlabCircuit (SlabCircuit)
open Dsig.Compiler.ArxSkipSound (regOk)

set_option autoImplicit false

/-- The table of the bits `t`. -/
def bitsTab {F : Type} [LawfulCommRing F] (t : Nat → Bool) : Nat → F := fun x => bitVal (t x)

/-- The bits of the segment of `2^K` that the selector `sel` names. -/
def segBits (t : Nat → Bool) (K sel : Nat) : Nat → Bool := fun x => t (x + 2 ^ K * sel)

/-- The 64-bit words of a list of bits, the low bit first. -/
def wordsOf (t : Nat → Bool) (k : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun i => t (64 * k + i))).cast (by simp)

theorem wordsOf_bit (t : Nat → Bool) (y : Nat) : (wordsOf t (y / 64)).toNat.testBit (y % 64) = t y := by
  have h : y % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.testBit_toNat, wordsOf, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [h, Nat.div_add_mod]

theorem RunCounted.mono {F : Type} [LawfulField F] [DecidableEq F] {G : Game F} {T : Nat → F} {S : List F}
    {j a n X Y : Nat} (h : RunCounted G T S j a n X) (hXY : X ≤ Y) : RunCounted G T S j a n Y :=
  ⟨h.1, fun p hp => Nat.le_trans (h.2 p hp) (Nat.mul_le_mul_right _ hXY)⟩

variable {CF : Dsig.BinField.ChallengeField} [DecidableEq CF.E]

/-- **Run `j` is a run of one of the four receivers**, after `a` challenges and with `n` of its own. Each
case has the receiver's statement and environment, the layout that its caller writes, and what the caller
or the receiver checks of the statement; the kernel's constants are the ones the receivers' theorems name. -/
inductive Laid (pins : Dsig.Compiler.ArxPinned.Pinned CF) (G : Game CF.E) (a n j : Nat) : Type
  | rows (e : List CF.E → WordRowsCDyn.Env CF.E) (sel m : Nat) (h : WordRowsRun G a n j e sel m)
      (hnd : ∀ p, (e p).nd 2 ≠ zero ∧ (e p).nd 2 ≠ one)
  | wiring (e : WiringCDyn.Env CF.E) (P : List CF.E → List CF.E → Nat → List CF.E) (bw nB : UInt64)
      (hw : WiringCWords.WordsOk e.w) (hok : (WiringCWords.decode e.w).ok) (h : WiringRun G a n j e P bw nB)
      (L : WiringCover.Layout) (hL : L.ok) (hbits : L.bitVars = (WiringCWords.decode e.w).bitVars)
      (hnB : nB.toNat = ((WiringCWords.decode e.w).blocks L).length)
      (hblk : ∀ i, i < nB.toNat →
        (WiringC.blkOff (H := WiringCDyn.Model e) bw (UInt64.ofNat i)).toNat =
            (((WiringCWords.decode e.w).blocks L).getD i (0, 0)).1 ∧
          WiringCRun.vB e bw i = (((WiringCWords.decode e.w).blocks L).getD i (0, 0)).2)
  | mult (e : IntMulCSound.Env CF.E) (P : List CF.E → List CF.E → Nat → List CF.E) (sel m sel' m' : Nat)
      (hg : e.g = CF.generator) (hP : IntMulC.planOk (IntMulCSound.Model e) = true)
      (h : IntMulRun G a n j e P sel m sel' m')
  | arx (node pin : Nat → CF.E) (w : UInt64 → UInt64) (P : List CF.E → List CF.E → Nat → List CF.E)
      (selA mA selB mB : Nat → Nat) (hp : ∀ i, i < 8 → pin i = pins.point.getD i zero) (hc : pins.count = 8)
      (hn0 : node 0 = zero) (hn1 : node 1 = one) (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true)
      (h : ∀ A B, ArxRun pins A B G a n j node pin w P selA mA selB mB)

namespace Laid

variable {pins : Dsig.Compiler.ArxPinned.Pinned CF} {G : Game CF.E} {a n j : Nat}

/-- Part `i`'s sub-slot A in the table `t`. -/
def tabA (pins : Dsig.Compiler.ArxPinned.Pinned CF) (w : UInt64 → UInt64) (selA : Nat → Nat) (t : Nat → Bool) (i : Nat) :
    Nat → Bool :=
  segBits t (PP w + (vmOf w i - (cfgOf pins w (fun _ _ => false) fun _ _ => false).kv1)) (selA i)

/-- Part `i`'s sub-slot B in the table `t`. -/
def tabB (pins : Dsig.Compiler.ArxPinned.Pinned CF) (w : UInt64 → UInt64) (selB : Nat → Nat) (t : Nat → Bool) (i : Nat) :
    Nat → Bool :=
  let c := cfgOf pins w (fun _ _ => false) fun _ _ => false
  segBits t (c.sbv + c.hv + (vmOf w i - c.kv1)) (selB i)

/-- **The run's relation** on the bits `t` of a table. -/
def Rel : Laid pins G a n j → (Nat → Bool) → Prop
  | rows e sel _ _ _, t =>
    let T' := segOf (bitsTab (F := CF.E) t) (WordRowsCRun.nIn (e []) + WordRowsCRun.lanes (e [])) sel
    (∀ l, l < 2 ^ WordRowsCRun.lanes (e []) → ∀ q ∈ (WordRowsCWords.decode (e []).w).rows, ∀ b, b < 64 →
        WordRowsCRunSound.gateAt (WordRowsCWords.decode (e []).w)
          (WordRowsCRunSound.lane T' (WordRowsCRun.nIn (e [])) l) (64 * q + b) = zero) ∧
      ∀ l, l < 2 ^ WordRowsCRun.lanes (e []) → ∀ y, y < 2 ^ WordRowsCRun.nLin (e []) → ∀ s, s < 3 →
        WordRowsCRunSound.sideVal (WordRowsCRunSound.linSys (e []))
          (WordRowsCRunSound.lane T' (WordRowsCRun.nIn (e [])) l) s y = zero
  | wiring e _ _ _ _ _ _ _ _ _ _ _, t => (WiringCWords.decode e.w).Holds t
  | mult e _ sel _ _ _ _ _ _, t =>
    ∀ g, g < (IntMulCDyn.decode e.w).G → ∀ x, x < ((IntMulCDyn.decode e.w).grp g).count →
      (((IntMulCDyn.decode e.w).grp g).row x).Sat CF.bits (wordsOf (segBits t (6 + (IntMulCDyn.decode e.w).m) sel))
  | arx _ _ w _ selA _ selB _ _ _ _ _ _ _ _, t =>
    regOk (vsOf w) (ArxCPos.tabC (cfgOf pins w (tabA pins w selA t) (tabB pins w selB t))) = true

/-- The run's bound, the receiver's own: how many of the challenges of `S`, at a time, may let a false
statement pass. -/
noncomputable def err : Laid pins G a n j → Nat
  | rows e _ _ _ _ => WordRowsCRun.nAll (e []) + 3 * WordRowsCRun.nAll (e []) + WordRowsCRun.lanes (e []) +
      WordRowsCRun.nLin (e []) + 5 + 2 * WordRowsCRun.nIn (e [])
  | wiring e _ bw nB _ _ _ _ _ _ _ _ => (WiringCWords.decode e.w).mu + 2 * WiringCRunSound.vMax (WiringCRun.vB e bw) nB.toNat
  | mult e _ _ _ _ _ _ _ _ =>
    let p := IntMulCDyn.decode e.w
    Dsig.Spine.IntMulExponent.errorNumerator p.n p.m p.mm p.kb p.G p.K p.D0 p.D1
  | arx _ _ w _ _ _ _ _ _ _ _ _ _ _ _ =>
    ((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) + ((3 * nM w - 1) + 2 * PP w)

/-- **A run whose relation fails is counted**, for the table of the bits `t`. -/
theorem counted (r : Laid pins G a n j) (hj : j < G.nRuns) (t : Nat → Bool) (S : List CF.E) (hS : S.Nodup)
    (hr : ¬ r.Rel t) : RunCounted G (bitsTab t) S j a n r.err := by
  cases r with
  | rows e sel m h hnd =>
    refine wordRows_counted CF.char2 G (bitsTab t) hj h hnd S hS ?_
    refine Classical.byContradiction fun hno => hr ⟨fun l hl q hq b hb => ?_, fun l hl y hy s hs => ?_⟩
    · exact Classical.byContradiction fun hne => hno (.inl ⟨l, hl, q, hq, b, hb, hne⟩)
    · exact Classical.byContradiction fun hne => hno (.inr ⟨l, hl, y, hy, s, hs, hne⟩)
  | wiring e P bw nB hw hok h L hL hbits hnB hblk =>
    exact wiring_counted CF.char2 G hw hok hj h L hL hbits hnB hblk S hS t hr
  | mult e P sel m sel' m' hg hP h =>
    refine intMul_counted CF.char2 CF.bits_pos G (bitsTab t) (by rw [hg]; exact CF.generator_hasOrder) hP hj h
      (wordsOf (segBits t (6 + (IntMulCDyn.decode e.w).m) sel)) (segBits t (6 + (IntMulCDyn.decode e.w).mm) sel')
      (fun x _ => ?_) (fun x _ => ?_) S hS ?_
    · exact congrArg bitVal (wordsOf_bit (segBits t (6 + (IntMulCDyn.decode e.w).m) sel) x).symm
    · refine congrArg bitVal ?_
      show segBits t _ sel' x = segBits t _ sel' (64 * (x / 64) + x % 64)
      rw [Nat.div_add_mod]
    · refine Classical.byContradiction fun hno => hr fun g hg' x hx => ?_
      exact Classical.byContradiction fun hne => hno ⟨g, hg', x, hx, hne⟩
  | arx node pin w P selA mA selB mB hp hc hn0 hn1 hnd hok h =>
    refine arx_counted pins (tabA pins w selA t) (tabB pins w selB t) G (bitsTab t) hp hc hn0 hn1 hnd hok hj (h _ _)
      (fun i _ x _ => rfl) (fun _ i _ x _ => rfl) S hS ?_
    exact Bool.eq_false_iff.2 hr

end Laid

/-- **What the compiled sequence and the opening accept.** Let every run of a flat statement whose claims
are opened directly (`hend`) be a run of one of the four receivers (`laid`), `a j` challenges before it,
`n j` its own and `b j` after it, `N` in all. If the runs' relations on the bits of one table give a
witness of the circuit for its public words (`hplan`), and there is none, then `FlatC.verify` at the
model and the opening `openAcc` both accept on at most `l X / |S| + No / D` of the pairs of challenges in
`S^N` and opening coins: `l` the member tables of the committed word, `X` a bound on the runs' own
(`hX`), `No / D` the opening's on claims that every member fails (`hopen`). The prover's messages are any
functions of the challenges drawn before them. -/
theorem receivers_sound (pins : Dsig.Compiler.ArxPinned.Pinned CF) (G : Game CF.E)
    (hok : ∀ c, FlatC.wordsOk (MTk (G.E c)) = true) (hend : (G.E []).w 0 ≠ 1) (S : List CF.E) (hS : S.Nodup)
    (N X : Nat) (a n b : Nat → Nat) (hN : ∀ j, j < G.nRuns → a j + n j + b j = N)
    (laid : ∀ j, j < G.nRuns → Laid pins G (a j) (n j) j) (hX : ∀ j hj, (laid j hj).err ≤ X)
    {M Ω : Type} (members : List M) (tab : M → Nat → Bool) (circuit : SlabCircuit) (pub : List (BitVec 64))
    (hplan : ∀ m, m ∈ members → (∀ j hj, (laid j hj).Rel (tab m)) → ∃ w, circuit.Sat pub w)
    (Ωs : List Ω) (openAcc : List (List CF.E × CF.E) → Ω → Bool) (No D : Nat)
    (hopen : ∀ cs, (∀ m, m ∈ members → holdsAll (bitsTab (tab m)) cs = false) →
      (Ωs.filter (openAcc cs)).length * D ≤ No * Ωs.length)
    (hunsat : ¬ ∃ w, circuit.Sat pub w) :
    ((coinPairs (tuples S N) Ωs).filter fun p =>
        (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).ok &&
          openAcc (FlatC.verify (T := MTk (G.E p.1)) FlatSt.init).claims p.2).length * (D * S.length)
      ≤ (members.length * X * D + No * S.length) * (S.length ^ N * Ωs.length) := by
  refine flat_opening_count G hok hend S N X members (fun m => bitsTab (tab m)) (fun m hm => ?_) Ωs openAcc No D hopen
  have hex : ∃ j hj, ¬ (laid j hj).Rel (tab m) := Classical.byContradiction fun hno =>
    hunsat (hplan m hm fun j hj => Classical.byContradiction fun hr => hno ⟨j, hj, hr⟩)
  obtain ⟨j, hj, hr⟩ := hex
  exact ⟨j, a j, n j, b j, hN j hj, hj, ((laid j hj).counted hj (tab m) S hS hr).mono (hX j hj)⟩

#assert_std_axioms wordsOf_bit Laid.counted receivers_sound

end Dsig.Verifier.FlatCSound
