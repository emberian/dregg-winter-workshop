import Aikwua.StateChain
import Dsig.Emit.GuardrailSlab
import Dsig.Tactics.StdAxioms

/-! # `Aikwua.StateChainSlab`: the state chain's circuit

`stateChainCircuit` is a word circuit for one epoch's transition: 28 public words, and a trace that
holds the 128 samples as 32 words of eight bytes, both states, both salts and the enrolled key. Each
sample costs eight words: its two bytes, the power's comparison with the cap, the high flag, the two
running totals and the run of high flags in unary, whose fifth bit is refused. The nine hashes share
one uniform block of rounds.

`stateChain_sound`: a satisfying trace's own transition (`extract`) satisfies every clause of
`StateChainSpec` for the public words (`publicOf`), with no hypothesis on either.

`stateChain_genesis_to_tip` derives the running totals from a list of satisfying traces linked by
their public commitments. The collision alternative names the two inputs at one actual handoff.
-/

namespace Aikwua.StateChainSlab

open Aikwua.Envelope
open Aikwua.AntiKleptoPq
open Aikwua.StateChain
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabHashBank
open Dsig.Compiler.SlabKeccak (emitTurboShake12OneBlock)
open Dsig.Emit.GuardrailSlab (wordAt sub sub_vals tierW tierW_sound io ioWords wordAt_io sub_io ofNat_val inRange)

set_option autoImplicit false

/-! ## Samples in words -/

/-- Sample `j` of a word: bytes `2j` and `2j + 1`. -/
def sampleAt (v : BitVec 64) (j : Nat) : Sample :=
  ⟨UInt8.ofNat (v.toNat / 2 ^ (16 * j) % 256), UInt8.ofNat (v.toNat / 2 ^ (16 * j + 8) % 256)⟩

theorem sampleAt_power (v : BitVec 64) (j : Nat) : (sampleAt v j).power.toNat = v.toNat / 2 ^ (16 * j) % 256 := by
  simp [sampleAt]

theorem sampleAt_link (v : BitVec 64) (j : Nat) : (sampleAt v j).link.toNat = v.toNat / 2 ^ (16 * j + 8) % 256 := by
  simp [sampleAt]

/-- The first `n` samples of a run of words. -/
def samplesOf (words : Nat → BitVec 64) (n : Nat) : List Sample :=
  (List.range n).map fun i => sampleAt (words (i / 4)) (i % 4)

theorem samplesOf_succ (words : Nat → BitVec 64) (n : Nat) :
    samplesOf words (n + 1) = samplesOf words n ++ [sampleAt (words (n / 4)) (n % 4)] := by
  simp [samplesOf, List.range_succ]

theorem packWord_sampleAt (v : BitVec 64) : packWord (sampleAt v 0) (sampleAt v 1) (sampleAt v 2) (sampleAt v 3) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  simp only [packWord, sampleAt_power, sampleAt_link, BitVec.toNat_ofNat]
  omega

theorem batchWord_samplesOf (words : Nat → BitVec 64) {k n : Nat} (hk : 4 * k + 4 ≤ n) :
    batchWord (samplesOf words n) k = words k := by
  have at_ : ∀ j, j < 4 → (samplesOf words n).getD (4 * k + j) ⟨0, 0⟩ = sampleAt (words k) j := by
    intro j hj
    rw [samplesOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    show sampleAt (words ((4 * k + j) / 4)) ((4 * k + j) % 4) = _
    rw [show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]
  simp only [batchWord, at_ 0 (by decide), at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide)]
  exact packWord_sampleAt _

theorem batchChain_congr (meterId epoch : Nat) {f g : Nat → BitVec 64} : ∀ (n : Nat), (∀ i, i < 8 * n → f i = g i) →
    batchChain meterId epoch f n = batchChain meterId epoch g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [batchChain, batchChain, batchChain_congr meterId epoch n fun i hi => h i (by omega)]
    rw [List.map_congr_left fun j hj => h (8 * n + j) (by have := List.mem_range.1 hj; omega)]

/-! ## The scan as a fold -/

theorem encode_append : ∀ (xs ys : List Sample), encode (xs ++ ys) = encode xs ++ encode ys
  | [], _ => rfl
  | x :: xs, ys => by simp [encode, encode_append xs ys]

theorem batchEnergy_snoc (ss : List Sample) (s : Sample) : batchEnergy (ss ++ [s]) = batchEnergy ss + s.power.toNat := by
  simp [batchEnergy]

theorem batchHighLinks_snoc (ss : List Sample) (s : Sample) :
    batchHighLinks (ss ++ [s]) = batchHighLinks ss + if demoParams.linkHigh < s.link.toNat then 1 else 0 := by
  simp [batchHighLinks]

/-- The automaton's state after a batch is a run of `c` high samples. -/
def RunIs (ss : List Sample) (c : Nat) : Prop := runS demoParams (.pow 0) (encode ss) = .pow c ∧ c ≤ 4

theorem RunIs.nil : RunIs [] 0 := ⟨rfl, by decide⟩

theorem RunIs.within {ss : List Sample} {c : Nat} (h : RunIs ss c) : Within demoParams ss := by
  refine (runS_iff_within demoParams ss 0).1 ?_
  rw [List.replicate_zero, List.append_nil, h.1]
  exact fun e => nomatch e

theorem RunIs.snoc {ss : List Sample} {c : Nat} (h : RunIs ss c) {s : Sample} (hp : s.power.toNat ≤ 200)
    (hc : 65 ≤ s.link.toNat → c + 1 ≤ 4) : RunIs (ss ++ [s]) (if 65 ≤ s.link.toNat then c + 1 else 0) := by
  have e : runS demoParams (.pow 0) (encode (ss ++ [s])) = stepS demoParams (.lnk c) s.link := by
    rw [encode_append, runS_append, h.1]
    show stepS demoParams (stepS demoParams (.pow c) s.power) s.link = _
    rw [show stepS demoParams (.pow c) s.power = .lnk c from ite_eq_left hp]
  rw [RunIs, e]
  show (if 64 < s.link.toNat then (if c + 1 ≤ 4 then St.pow (c + 1) else .bad) else .pow 0) = _ ∧ _
  by_cases hl : 65 ≤ s.link.toNat
  · have := hc hl
    simp [hl, this, show 64 < s.link.toNat from hl]
  · simp [hl, show ¬ 64 < s.link.toNat from hl]

/-! ## Gadgets -/

/-- The byte of `v` at bit `s`. -/
def byteW (v : WWord) (s : Nat) : SlabM WWord := do
  let b ← allocPrivWord
  emitRow ⟨v.shift (.srl (UInt8.ofNat s)), SlabLin.const 0xFF#64, b.lin⟩
  return b

theorem and_ff (x : BitVec 64) : (x &&& 0xFF#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem byteW_sound (w : Nat → BitVec 64) (v : WWord) {s : Nat} (hs : s < 64) :
    SlabSound w (byteW v s) fun b => (b.val w).toNat = (v.val w).toNat / 2 ^ s % 256 := by
  unfold byteW
  apply (allocPrivWord_sound w).step; intro b _
  apply (emitRow_sound w _).step; intro _ h
  apply SlabSound.pure
  have hu : (UInt8.ofNat s).toNat = s := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat s (by omega)
  simp only [SlabAndRow.Sat, WWord.eval_shift, eval_const, WWord.eval_lin] at h
  rw [eval_srl _ _ (by omega), hu] at h
  rw [← BitVec.xor_eq_zero_iff.1 h, and_ff, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A run of `c` high samples in unary. -/
def runWord (c : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ c - 1)

/-- The low five bits all equal to the bit `h`. -/
def spread5 (h : WWord) : SlabLin :=
  (((h.lin.xor (h.shift (.sll 1))).xor (h.shift (.sll 2))).xor (h.shift (.sll 3))).xor (h.shift (.sll 4))

/-- One more flag: the run grows by one or starts again, and never reaches five. -/
def runW (h u : WWord) : SlabM WWord := do
  let r ← allocPrivWord
  emitRow ⟨spread5 h, (u.shift (.sll 1)).xor (SlabLin.const 1#64), r.lin⟩
  assertShiftRightZeroW r 4
  return r

theorem runW_sound (w : Nat → BitVec 64) (h u : WWord) {b : Prop} [Decidable b] {c : Nat}
    (hh : (h.val w).toNat = if b then 1 else 0) (hu : u.val w = runWord c) (hc : c ≤ 4) :
    SlabSound w (runW h u) fun r => r.val w = runWord (if b then c + 1 else 0) ∧ (b → c + 1 ≤ 4) := by
  unfold runW
  apply (allocPrivWord_sound w).step; intro r _
  apply (emitRow_sound w _).step; intro _ hr
  apply (assertShiftRightZeroW_sound w r 4 (by decide)).step; intro _ h4
  apply SlabSound.pure
  simp only [SlabAndRow.Sat, spread5, eval_xor, WWord.eval_shift, WWord.eval_lin, eval_const,
    eval_sll _ _ (by decide : (1 : UInt8).toNat < 64), eval_sll _ _ (by decide : (2 : UInt8).toNat < 64),
    eval_sll _ _ (by decide : (3 : UInt8).toNat < 64), eval_sll _ _ (by decide : (4 : UInt8).toNat < 64)] at hr
  have hr := (BitVec.xor_eq_zero_iff.1 hr).symm
  by_cases hb : b
  · rw [ite_eq_left hb] at hh ⊢
    have h1 : h.val w = 1#64 := BitVec.eq_of_toNat_eq hh
    rw [h1, hu] at hr
    have five : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases five with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hr.trans (by decide), fun _ => by decide⟩
    · exact ⟨hr.trans (by decide), fun _ => by decide⟩
    · exact ⟨hr.trans (by decide), fun _ => by decide⟩
    · exact ⟨hr.trans (by decide), fun _ => by decide⟩
    · rw [hr] at h4; exact absurd h4 (by decide)
  · rw [ite_eq_right hb] at hh ⊢
    have h0 : h.val w = 0#64 := BitVec.eq_of_toNat_eq hh
    rw [h0] at hr
    refine ⟨hr.trans ?_, fun hb' => absurd hb' hb⟩
    simp only [BitVec.zero_shiftLeft, BitVec.xor_zero, BitVec.zero_and]
    decide

/-- The running totals and the run, after some samples. -/
structure Scan where
  energy : WWord
  high : WWord
  run : WWord

/-- Read sample `j` of the word `v`. `cap` and `cut` hold 200 and 65. -/
def sampleW (cap cut v : WWord) (j : Nat) (st : Scan) : SlabM Scan := do
  let p ← byteW v (16 * j)
  let l ← byteW v (16 * j + 8)
  assertLeW p cap
  let h ← allocPrivWord
  tierW cut l h
  let energy ← addNoOverflowW st.energy p
  let high ← addNoOverflowW st.high h
  let run ← runW h st.run
  return ⟨energy, high, run⟩

/-- What a scan holds after the samples `ss`, from the totals `e0` and `h0`. -/
def Scan.Holds (st : Scan) (w : Nat → BitVec 64) (e0 h0 : Nat) (ss : List Sample) : Prop :=
  (st.energy.val w).toNat = e0 + batchEnergy ss ∧ (st.high.val w).toNat = h0 + batchHighLinks ss ∧
    ∃ c, RunIs ss c ∧ st.run.val w = runWord c

theorem Scan.initial (w : Nat → BitVec 64) (energy high zero : WWord) (hz : zero.val w = 0#64) :
    Scan.Holds ⟨energy, high, zero⟩ w (energy.val w).toNat (high.val w).toNat [] :=
  ⟨rfl, rfl, 0, RunIs.nil, hz⟩

theorem sampleW_sound (w : Nat → BitVec 64) {cap cut : WWord} (hcap : cap.val w = 200#64) (hcut : cut.val w = 65#64)
    (v : WWord) {j : Nat} (hj : j < 4) {st : Scan} {e0 h0 : Nat} {ss : List Sample} (hst : st.Holds w e0 h0 ss) :
    SlabSound w (sampleW cap cut v j st) fun o => o.Holds w e0 h0 (ss ++ [sampleAt (v.val w) j]) := by
  obtain ⟨he, hh, c, hrun, hu⟩ := hst
  unfold sampleW
  apply (byteW_sound w v (by omega : 16 * j < 64)).step; intro p hp
  apply (byteW_sound w v (by omega : 16 * j + 8 < 64)).step; intro l hl
  apply (assertLeW_sound w p cap).step; intro _ hle
  apply (allocPrivWord_sound w).step; intro h _
  apply (tierW_sound w cut l h).step; intro _ ht
  apply (addNoOverflowW_sound w st.energy p).step; intro energy hen
  apply (addNoOverflowW_sound w st.high h).step; intro high hhi
  rw [hcut, show (65#64 : BitVec 64).toNat = 65 from rfl] at ht
  rw [hcap, show (200#64 : BitVec 64).toNat = 200 from rfl] at hle
  apply (runW_sound w h st.run ht hu hrun.2).step; intro run ⟨hr, hc⟩
  apply SlabSound.pure
  have hp' : (sampleAt (v.val w) j).power.toNat = (p.val w).toNat := (sampleAt_power _ _).trans hp.symm
  have hl' : (sampleAt (v.val w) j).link.toNat = (l.val w).toNat := (sampleAt_link _ _).trans hl.symm
  refine ⟨?_, ?_, _, hrun.snoc (by rw [hp']; exact hle) (by rw [hl']; exact hc), by rw [hl']; exact hr⟩
  · show (energy.val w).toNat = _
    rw [← hen, he, batchEnergy_snoc, hp', Nat.add_assoc]
  · show (high.val w).toNat = _
    rw [← hhi, hh, ht, batchHighLinks_snoc, hl', Nat.add_assoc]; rfl

/-! ## The transition -/

/-- The 28 public words: meter, epoch, the two budgets, the enrolled leaf (4), the host's commitment
(4), the previous and next state commitments (4 each), the nullifier (4) and the attestation (4). -/
def pubWords : Nat := 28

def publicOf (l : List (BitVec 64)) : StateChainPublic where
  meterId := (io l 0).toNat
  epoch := (io l 1).toNat
  maxTotalEnergy := (io l 2).toNat
  maxTotalHighLinks := (io l 3).toNat
  enrolledPkLeaf := ioWords l 4 4
  hostNonceCommit := ioWords l 8 4
  prevStateCommit := ioWords l 12 4
  nextStateCommit := ioWords l 16 4
  nullifier := ioWords l 20 4
  attestationCommit := ioWords l 24 4

/-- The private wires a transition's statement is about. -/
structure TransitionW where
  samples : WVec 32
  prevEpoch : WWord
  prevEnergy : WWord
  prevHigh : WWord
  prevSalt : WVec 4
  nextSalt : WVec 4
  tr : WVec 4
  comA : WVec 4
  t1 : WVec 4
  sk : WVec 3
  nextEnergy : WWord
  nextHigh : WWord

/-- The transition a trace holds: its samples, its two states and its key. -/
def TransitionW.extract (t : TransitionW) (l : List (BitVec 64)) (w : Nat → BitVec 64) : ExtractedTransition where
  samples := samplesOf (fun k => (wordAt t.samples k).val w) batchSamples
  prevState := ⟨(io l 0).toNat, (t.prevEpoch.val w).toNat, (t.prevEnergy.val w).toNat, (t.prevHigh.val w).toNat,
    ioWords l 4 4, t.prevSalt.vals w⟩
  nextState := ⟨(io l 0).toNat, (io l 1).toNat, (t.nextEnergy.val w).toNat, (t.nextHigh.val w).toNat,
    ioWords l 4 4, t.nextSalt.vals w⟩
  meterKey := ⟨(io l 0).toNat, t.tr.vals w, t.comA.vals w, t.t1.vals w, t.sk.vals w⟩

/-- The hash slots: two states, the nullifier, the leaf, the attestation, four batch blocks. -/
def bank : Nat := pubWords
def hashes : Nat := 9

def body (p : WVec pubWords) : SlabM TransitionW := do
  let _ ← allocBank hashes
  let samples ← allocPrivVec 32
  let prevEpoch ← allocPrivWord
  let prevEnergy ← allocPrivWord
  let prevHigh ← allocPrivWord
  let prevSalt ← allocPrivVec 4
  let nextSalt ← allocPrivVec 4
  let tr ← allocPrivVec 4
  let comA ← allocPrivVec 4
  let t1 ← allocPrivVec 4
  let sk ← allocPrivVec 3
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let one ← allocPrivWord
  assertEqConstW one 1#64
  let cap ← allocPrivWord
  assertEqConstW cap 200#64
  let cut ← allocPrivWord
  assertEqConstW cut 65#64
  assertAddNoOverflowW prevEpoch one (wordAt p 1)
  let fin ← foldRangeM batchSamples ⟨prevEnergy, prevHigh, zero⟩ fun i st =>
    sampleW cap cut (wordAt samples (i / 4)) (i % 4) st
  assertLeW fin.energy (wordAt p 2)
  assertLeW fin.high (wordAt p 3)
  let leaf := sub p 4 4
  let prev ← hashW (slot bank 0) stateTag ((WVec.ofSingle (wordAt p 0) ++w WVec.ofSingle prevEpoch ++w
    WVec.ofSingle prevEnergy ++w WVec.ofSingle prevHigh) ++w leaf ++w prevSalt)
  assertEqVec (sub p 12 4) prev
  let next ← hashW (slot bank 1) stateTag ((WVec.ofSingle (wordAt p 0) ++w WVec.ofSingle (wordAt p 1) ++w
    WVec.ofSingle fin.energy ++w WVec.ofSingle fin.high) ++w leaf ++w nextSalt)
  assertEqVec (sub p 16 4) next
  let nul ← hashW (slot bank 2) nullifierTag ((WVec.ofSingle (wordAt p 0) ++w WVec.ofSingle (wordAt p 1)) ++w sk ++w prevSalt)
  assertEqVec (sub p 20 4) nul
  let key ← hashW (slot bank 3) enrolledPkTag (WVec.ofSingle (wordAt p 0) ++w (tr ++w comA ++w t1 ++w sk))
  assertEqVec leaf key
  let batch ← foldRangeM batchBlocks (WVec.ofSingle (wordAt p 0) ++w WVec.ofSingle (wordAt p 1) ++w WVec.ofSingle zero ++w
    WVec.ofSingle zero) fun k acc => hashW (slot bank (5 + k)) batchTag (acc ++w sub samples (8 * k) 8)
  let att ← hashW (slot bank 4) attestTag (sk ++w sub p 8 4 ++w batch ++w
    (WVec.ofSingle (wordAt p 1) ++w WVec.ofSingle (wordAt p 0)))
  assertEqVec (sub p 24 4) att
  return ⟨samples, prevEpoch, prevEnergy, prevHigh, prevSalt, nextSalt, tr, comA, t1, sk, fin.energy, fin.high⟩

theorem fold_noPub {α : Type} (d : Nat) (init : α) (b : Nat → α → SlabM α) (h : ∀ t a, NoPub (b t a)) :
    NoPub (foldRangeM d init b) := foldRangeM_pubIoRev d init b fun t a s => h t a s

theorem sampleW_noPub (cap cut v : WWord) (j : Nat) (st : Scan) : NoPub (sampleW cap cut v j st) := fun _ => rfl

theorem body_noPub (p : WVec pubWords) : NoPub (body p) := by
  unfold body
  repeat' first
    | with_reducible exact NoPub.pure _
    | with_reducible exact fold_noPub _ _ _ fun _ _ => sampleW_noPub _ _ _ _ _
    | with_reducible exact fold_noPub _ _ _ fun _ _ => hashW_pubIoRev _ _ _
    | with_reducible refine NoPub.bind ?_ fun _ => ?_
    | exact fun _ => rfl

theorem body_sound (w : Nat → BitVec 64) (p : WVec pubWords)
    (hbank : ∀ i, i < hashes → ∀ r ∈ emitTurboShake12OneBlock (slot bank i), r.Sat w) :
    SlabSound w (body p) fun t => StateChainSpec (publicOf (p.vals w)) (t.extract (p.vals w) w) := by
  have pw : ∀ j, j < 28 → (wordAt p j).val w = io (p.vals w) j := fun j hj => wordAt_io p w hj
  unfold body
  apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro _ _
  apply (allocPrivVec_sound w 32).step; intro samples _
  apply (allocPrivWord_sound w).step; intro prevEpoch _
  apply (allocPrivWord_sound w).step; intro prevEnergy _
  apply (allocPrivWord_sound w).step; intro prevHigh _
  apply (allocPrivVec_sound w 4).step; intro prevSalt _
  apply (allocPrivVec_sound w 4).step; intro nextSalt _
  apply (allocPrivVec_sound w 4).step; intro tr _
  apply (allocPrivVec_sound w 4).step; intro comA _
  apply (allocPrivVec_sound w 4).step; intro t1 _
  apply (allocPrivVec_sound w 3).step; intro sk _
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w zero 0#64).step; intro _ hzero
  apply (allocPrivWord_sound w).step; intro one _
  apply (assertEqConstW_sound w one 1#64).step; intro _ hone
  apply (allocPrivWord_sound w).step; intro cap _
  apply (assertEqConstW_sound w cap 200#64).step; intro _ hcap
  apply (allocPrivWord_sound w).step; intro cut _
  apply (assertEqConstW_sound w cut 65#64).step; intro _ hcut
  apply (assertAddNoOverflowW_sound w prevEpoch one _).step; intro _ hepoch
  apply (foldRangeM_sound batchSamples _ _
    (fun n st => Scan.Holds st w (prevEnergy.val w).toNat (prevHigh.val w).toNat
      (samplesOf (fun k => (wordAt samples k).val w) n))
    (Scan.initial w prevEnergy prevHigh zero hzero)
    fun n st _ hst => by
      rw [samplesOf_succ]
      exact sampleW_sound w hcap hcut _ (Nat.mod_lt _ (by decide)) hst).step
  intro fin ⟨henergy, hhigh, c, hrun, _⟩
  apply (assertLeW_sound w fin.energy _).step; intro _ hle1
  apply (assertLeW_sound w fin.high _).step; intro _ hle2
  apply (hashW_sound w _ stateTag _ (hbank 0 (by decide))).step; intro prev hprev
  apply (assertEqVec_sound w (sub p 12 4) prev).step; intro _ eprev
  apply (hashW_sound w _ stateTag _ (hbank 1 (by decide))).step; intro next hnext
  apply (assertEqVec_sound w (sub p 16 4) next).step; intro _ enext
  apply (hashW_sound w _ nullifierTag _ (hbank 2 (by decide))).step; intro nul hnul
  apply (assertEqVec_sound w (sub p 20 4) nul).step; intro _ enul
  apply (hashW_sound w _ enrolledPkTag _ (hbank 3 (by decide))).step; intro key hkey
  apply (assertEqVec_sound w (sub p 4 4) key).step; intro _ ekey
  apply (foldRangeM_sound batchBlocks _ _
    (fun n (v : WVec 4) => v.vals w = batchChain (io (p.vals w) 0).toNat (io (p.vals w) 1).toNat
      (fun k => (wordAt samples k).val w) n)
    (by
      simp only [WVec.vals_append, WVec.vals_ofSingle, List.cons_append, List.nil_append, batchChain, ofNat_val,
        hzero, pw 0 (by decide), pw 1 (by decide)])
    fun k acc hk hacc => (hashW_sound w _ batchTag _ (hbank (5 + k) (by
      have : k < 4 := hk
      show 5 + k < 9; omega))).weaken fun out ho => by
        rw [ho, WVec.vals_append, hacc, sub_vals, batchChain]; rfl).step
  intro batch hbatch
  apply (hashW_sound w _ attestTag _ (hbank 4 (by decide))).step; intro att hatt
  apply (assertEqVec_sound w (sub p 24 4) att).step; intro _ eatt
  apply SlabSound.pure
  rw [hone, pw 1 (by decide)] at hepoch
  rw [pw 2 (by decide)] at hle1
  rw [pw 3 (by decide)] at hle2
  rw [sub_io p w (by decide)] at eprev enext enul ekey eatt
  have hcommit : batchCommit (io (p.vals w) 0).toNat (io (p.vals w) 1).toNat
      (samplesOf (fun k => (wordAt samples k).val w) batchSamples) = batch.vals w := by
    rw [hbatch]
    refine batchChain_congr _ _ batchBlocks fun i hi => batchWord_samplesOf _ ?_
    have : i < 32 := hi
    show 4 * i + 4 ≤ 128
    omega
  simp only [WVec.vals_append, WVec.vals_ofSingle, List.cons_append, List.nil_append, pw 0 (by decide),
    pw 1 (by decide), sub_io p w (show 4 + 4 ≤ pubWords by decide), sub_io p w (show 8 + 4 ≤ pubWords by decide)]
    at hprev hnext hnul hkey hatt
  exact {
    samplesLen := by simp [TransitionW.extract, samplesOf]
    withinEnvelope := hrun.within
    meterIdPrev := rfl
    meterIdNext := rfl
    meterIdKey := rfl
    pkLeafPrev := rfl
    pkLeafNext := rfl
    pkLeafValid := by
      show turboShake1Block32 enrolledPkTag _ = ioWords (p.vals w) 4 4
      rw [ekey, hkey]
      simp only [TransitionW.extract, ofNat_val, List.append_assoc]
    epochStep := ⟨hepoch.symm, rfl⟩
    energyStep := henergy
    highLinksStep := hhigh
    energyBudget := hle1
    highLinksBudget := hle2
    prevCommitEq := by
      show turboShake1Block32 stateTag _ = ioWords (p.vals w) 12 4
      rw [eprev, hprev]
      simp only [stateInput, TransitionW.extract, ofNat_val, List.cons_append, List.nil_append]
    nextCommitEq := by
      show turboShake1Block32 stateTag _ = ioWords (p.vals w) 16 4
      rw [enext, hnext]
      simp only [stateInput, TransitionW.extract, ofNat_val, List.cons_append, List.nil_append]
    nullifierEq := by
      show turboShake1Block32 nullifierTag _ = ioWords (p.vals w) 20 4
      rw [enul, hnul]
      simp only [TransitionW.extract, publicOf, ofNat_val, List.cons_append, List.nil_append]
    attestationEq := by
      show turboShake1Block32 attestTag _ = ioWords (p.vals w) 24 4
      rw [eatt, hatt]
      simp only [TransitionW.extract, publicOf, ofNat_val, hcommit, List.append_assoc] }

def stateChainCircuit : SlabCircuit := withBank pubWords body bank hashes

/-- The private wires of `stateChainCircuit`. -/
def wires : TransitionW := wiresOf pubWords body

/-- The transition a trace of `stateChainCircuit` holds. -/
def extract (l : List (BitVec 64)) (w : Nat → BitVec 64) : ExtractedTransition := wires.extract l w

/-- **A satisfying trace is a valid transition.** For any public words `l` and any trace `w` the circuit
accepts, the transition read off `w` satisfies `StateChainSpec` for `l`'s statement: the 128 samples are
within the envelope, the epoch advances by one, both totals grow by exactly the batch's and stay within
their budgets, and the six digests are those of the two states, the key, the nullifier and the
attestation over the batch. -/
theorem stateChain_sound {l : List (BitVec 64)} {w : Nat → BitVec 64} (h : stateChainCircuit.Sat l w) :
    StateChainSpec (publicOf l) (extract l w) :=
  withBank_sound (Q := fun t => StateChainSpec (publicOf l) (t.extract l w)) body_noPub
    (fun p hp hbank => by subst hp; exact body_sound w p hbank) h

/-- **Consecutive transitions share their state.** When one satisfying trace's next commitment is the
other's previous one, the states are equal, or their two hash inputs collide. -/
theorem stateChain_links {l l' : List (BitVec 64)} {w w' : Nat → BitVec 64} (h : stateChainCircuit.Sat l w)
    (h' : stateChainCircuit.Sat l' w') (hlink : (publicOf l).nextStateCommit = (publicOf l').prevStateCommit) :
    (extract l w).nextState = (extract l' w').prevState ∨
      Dsig.CollisionIn tsHash [stateInput (extract l w).nextState, stateInput (extract l' w').prevState] := by
  refine stateCommit_binding ?_ ?_ ?_
  · exact ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, by simp [extract, TransitionW.extract, ioWords]⟩
  · exact ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, by simp [extract, TransitionW.extract, ioWords]⟩
  · rw [(stateChain_sound h).nextCommitEq, (stateChain_sound h').prevCommitEq]; exact hlink

/-! ## From the verifier's public commitments to the private history

The archive and the accounting theorem use chronological order. The induction uses newest first,
as in `MultiEpochChain`, so each cons adds one epoch to a verified prefix. The ledger also checks
host nonces, tiers and replay sets. Accounting needs only the predecessor check and circuit
satisfaction. The opening of the enrolled genesis commitment is explicit. -/

structure EpochTrace where
  words : List (BitVec 64)
  witness : Nat → BitVec 64

def EpochTrace.read (e : EpochTrace) : StateChainPublic × ExtractedTransition :=
  (publicOf e.words, extract e.words e.witness)

def publicTip (initial : Digest) : List EpochTrace → Digest
  | [] => initial
  | e :: _ => e.read.1.nextStateCommit

def extractedTip (initial : MeterState) : List EpochTrace → MeterState
  | [] => initial
  | e :: _ => e.read.2.nextState

def LinkedTraces (initial : Digest) : List EpochTrace → Prop
  | [] => True
  | e :: es => LinkedTraces initial es ∧ stateChainCircuit.Sat e.words e.witness ∧
      e.read.1.prevStateCommit = publicTip initial es

/-- Replay the commitment checks from the public statements alone, returning the head. -/
def replay (initial : Digest) : List StateChainPublic → Option Digest
  | [] => some initial
  | p :: ps =>
    match replay initial ps with
    | none => none
    | some prev => if p.prevStateCommit = prev then some p.nextStateCommit else none

/-- Commitment checks in the ticket order of `Archive::reopen`, starting with epoch one. -/
def archiveReplay (initial : Digest) (ps : List StateChainPublic) : Option Digest :=
  ps.foldlM (fun prev p =>
    if p.prevStateCommit = prev then some p.nextStateCommit else none) initial

theorem archiveReplay_reverse (initial : Digest) (ps : List StateChainPublic) :
    archiveReplay initial ps.reverse = replay initial ps := by
  unfold archiveReplay
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, List.foldlM_append, ih, replay]
    cases replay initial ps with
    | none => rfl
    | some prev => by_cases eq : p.prevStateCommit = prev <;> simp [eq]

theorem replay_links {initial head : Digest} {es : List EpochTrace}
    (sat : ∀ e ∈ es, stateChainCircuit.Sat e.words e.witness)
    (h : replay initial (es.map fun e => publicOf e.words) = some head) :
    LinkedTraces initial es ∧ publicTip initial es = head := by
  induction es generalizing head with
  | nil => exact ⟨trivial, Option.some.inj h⟩
  | cons e es ih =>
    rw [List.map_cons, replay] at h
    cases hp : replay initial (es.map fun t => publicOf t.words) with
    | none => simp [hp] at h
    | some prev =>
      obtain ⟨links, tip⟩ := ih (fun t ht => sat t (List.mem_cons_of_mem e ht)) hp
      by_cases eq : (publicOf e.words).prevStateCommit = prev
      · simp only [hp, eq, ↓reduceIte, Option.some.injEq] at h
        exact ⟨⟨links, sat e (List.mem_cons_self ..), eq.trans tip.symm⟩, h⟩
      · simp [hp, eq] at h

/-- Only adjacent openings (including the first transition against genesis) can witness failure. -/
def LinkCollision (initial : MeterState) : List EpochTrace → Prop
  | [] => False
  | e :: es => Dsig.CollisionIn tsHash
      [stateInput e.read.2.prevState, stateInput (extractedTip initial es)] ∨ LinkCollision initial es

/-- Changing the pinned commitment invalidates every nonempty history with the old anchor. -/
theorem LinkedTraces.reject_other_anchor {a b : Digest} {es : List EpochTrace}
    (h : LinkedTraces a es) (hne : es ≠ []) (hab : a ≠ b) : ¬ LinkedTraces b es := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e es ih =>
    intro other
    rw [LinkedTraces] at h other
    cases es with
    | nil => exact hab (h.2.2.symm.trans other.2.2)
    | cons _ _ => exact ih h.1 (by simp) other.1

/-- Derive the private-state equalities at all links, with no assumption about the extracted states. -/
theorem LinkedTraces.to_chain {initial : MeterState} (hi : initial.Inv) {es : List EpochTrace}
    (h : LinkedTraces (stateCommit initial) es) :
    (MultiEpochChain initial (es.map EpochTrace.read) (extractedTip initial es) ∧
      (extractedTip initial es).Inv ∧ stateCommit (extractedTip initial es) = publicTip (stateCommit initial) es) ∨
    LinkCollision initial es := by
  induction es with
  | nil => exact .inl ⟨rfl, hi, rfl⟩
  | cons e es ih =>
    rw [LinkedTraces] at h
    obtain ⟨ht, hs, hp⟩ := h
    rw [LinkCollision]
    rcases ih ht with ⟨chain, inv, tip⟩ | col
    · have spec : StateChainSpec e.read.1 e.read.2 := stateChain_sound hs
      have prev : e.read.2.prevState.Inv :=
        ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _,
          by simp [EpochTrace.read, extract, TransitionW.extract, ioWords]⟩
      rcases stateCommit_binding prev inv (spec.prevCommitEq.trans (hp.trans tip.symm)) with link | col
      · have next : e.read.2.nextState.Inv :=
          ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _,
            by simp [EpochTrace.read, extract, TransitionW.extract, ioWords]⟩
        exact .inl ⟨⟨_, chain, link, spec, rfl⟩, next, spec.nextCommitEq⟩
      · exact .inr (.inl col)
    · exact .inr (.inr col)

/-- Accounting for the state opening the public head, from a zeroed, four-word-salted genesis
with a 32-bit meter ID. The traces and both sums are in chronological order. -/
theorem stateChain_genesis_to_tip (meter : UInt32) (leaf salt : Vector (BitVec 64) 4)
    (es : List EpochTrace) (head : Digest)
    (sat : ∀ e ∈ es, stateChainCircuit.Sat e.words e.witness)
    (h : archiveReplay (stateCommit (genesisState meter.toNat leaf.toList salt.toList))
      (es.map fun e => publicOf e.words) = some head) :
    let g := genesisState meter.toNat leaf.toList salt.toList
    let tip := extractedTip g es.reverse
    (stateCommit tip = head ∧ tip.meterId = meter.toNat ∧
      tip.epoch = es.length ∧
      tip.totalEnergy = (es.map fun e => batchEnergy e.read.2.samples).sum ∧
      tip.totalHighLinks = (es.map fun e => batchHighLinks e.read.2.samples).sum ∧
      ∀ e ∈ es, Within demoParams e.read.2.samples ∧
        e.read.2.nextState.totalEnergy ≤ e.read.1.maxTotalEnergy ∧
        e.read.2.nextState.totalHighLinks ≤ e.read.1.maxTotalHighLinks) ∨
    LinkCollision g es.reverse := by
  intro g tip
  have hi : g.Inv :=
    ⟨Nat.lt_trans meter.toBitVec.isLt (by decide : 2 ^ 32 < 2 ^ 64),
      Nat.two_pow_pos 64, Nat.two_pow_pos 64, Nat.two_pow_pos 64, by simp [g, genesisState]⟩
  have hr : replay (stateCommit g) (es.reverse.map fun e => publicOf e.words) = some head := by
    rw [← archiveReplay_reverse, List.map_reverse, List.reverse_reverse]
    exact h
  obtain ⟨links, last⟩ := replay_links (es := es.reverse) (by simpa using sat) hr
  rcases links.to_chain hi with ⟨chain, _, opened⟩ | col
  · obtain ⟨mid, epoch, energy, high, budgets⟩ := stateChain_multi_epoch_sound _ _ _ _ _ chain
    exact .inl ⟨opened.trans last, mid, by simpa using epoch,
      by simpa [List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse] using energy,
      by simpa [List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse] using high,
      fun e he => budgets e.read (List.mem_map_of_mem (List.mem_reverse.mpr he))⟩
  · exact .inr col

#assert_std_axioms Scan.initial archiveReplay_reverse replay_links LinkedTraces.reject_other_anchor
  LinkedTraces.to_chain stateChain_genesis_to_tip

#guard inRange stateChainCircuit
#guard stateChainCircuit.pubIoWords == List.range pubWords

end Aikwua.StateChainSlab
