import PanZk.Zkvm.TransparentDuplex
import PanZk.Zkvm.SemVmTranscriptSound
import Dsig.Tactics.StdAxioms

/-! # The transparent child's opening: what its transcript chain reads

`SemVmTranscript.txPlan_sound` gives, call lane by call lane, a permutation
step of the padded block each lane absorbs from the opening's arena and the
checks of its drawn-from blocks. Over the real sponge (`TransparentDuplex.
realSponge`, the relation a parent trace's book satisfies) a permutation step
is `Keccak-p[1600, rounds]` (`permStep_real`), so the chain determines every
state: `txCalls_real` says that, for call lanes that absorb the arena's words
in order and number their drawn-from blocks in order (`Contig`), the arena's
copies of the drawn blocks are the rate words of the word-duplex run of the
lanes' schedule (`laneCalls`) from the start state (`TransparentDuplex.
squeezedFrom`), the arena's constant words are the stream's, the grinding word
of the block that holds it is clear under the grinding mask, and every sampled
query word is its rate word under the query mask. -/

namespace PanZk.Zkvm.TransparentOpeningSound

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentReplay (padBlock PermStep drawn drawn_cons absorbed absorbed_cons)
open PanZk.Zkvm.TransparentDuplex (perm realSponge permStep_real squeezedFrom padBlock_length perm_length)

set_option autoImplicit false

/-- The duplex schedule of call lanes: block length and whether it is drawn from. -/
def laneCalls (ls : List CallLane) : List (Nat × Bool) := ls.map fun l => (l.inLen, l.squeezeIdx.isSome)

/-- Call lanes that absorb the stream's words in order from word `aOff` and
number their drawn-from blocks in order from `sCnt`. -/
def Contig : List CallLane → Nat → Nat → Prop
  | [], _, _ => True
  | l :: ls, aOff, sCnt => l.inOff = aOff ∧ (∀ s, l.squeezeIdx = some s → s = sCnt) ∧
      Contig ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

/-- `Contig` as a decision, for an emitter to run on the plan it writes. -/
def contigB : List CallLane → Nat → Nat → Bool
  | [], _, _ => true
  | l :: ls, aOff, sCnt => l.inOff == aOff && (match l.squeezeIdx with | some s => s == sCnt | none => true) &&
      contigB ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

theorem contig_of_contigB : ∀ (ls : List CallLane) (aOff sCnt : Nat), contigB ls aOff sCnt = true → Contig ls aOff sCnt
  | [], _, _, _ => trivial
  | l :: ls, aOff, sCnt, h => by
    simp only [contigB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, fun s hs => ?_, contig_of_contigB ls _ _ h3⟩
    rw [hs] at h2
    simpa using h2

/-- **The transcript chain over the real sponge.** With `W` the arena's words
from cell `0`, call lanes `ls` that meet `TxCall` one after another from the
25-word state `st` (`txPlan_sound`) and absorb and draw in order from `aOff`,
`sCnt` (`Contig`): every word of a drawn-from block's copy in the arena
(`oBase + 18 s + j`) is word `17 s + j` of the word-duplex run of
`laneCalls ls` on `W` from `st` (`squeezedFrom (perm rounds)`), every constant
word of the stream is `W`'s, the grinding word of the block that holds it is
clear under `powMask`, and every query `(w, i)` of block `s` is its rate word
under `bitsMask` at `W (qBase + w)`. -/
theorem txCalls_real (rounds : Nat) (dom : UInt8) (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : Array SW)
    (ar : TxArena) (chals : List Chal) (bitsMask powMask : BitVec 64) :
    ∀ (ls : List CallLane) (st : List (BitVec 64)) (aOff sCnt : Nat),
      TxCalls (realSponge rounds dom) heap a ar chals bitsMask powMask ls st → Contig ls aOff sCnt →
      let W := heapStream heap 0#64
      let D := squeezedFrom (perm rounds) W (laneCalls ls) st aOff sCnt
      (∀ s j, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → j < 17 → W (ar.oBase + 18 * s + j) = D (17 * s + j)) ∧
      (∀ i < absorbed (laneCalls ls), ∀ v, swAt a (aOff + i) = .c v → W (aOff + i) = v) ∧
      (∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → (blockWords chals s).1 = some 0 →
        D (17 * s) &&& powMask = 0#64) ∧
      (∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → ∀ q ∈ (blockWords chals s).2, q.1 < 17 →
        D (17 * s + q.1) &&& bitsMask = W (qBase ar (blockWords chals s).2 + q.1))
  | [], _, _, _, _, _ => by
    simp only [laneCalls, List.map_nil, drawn, List.filter_nil, List.length_nil, absorbed, List.sum_nil]
    refine ⟨fun s j h1 h2 => absurd h2 (by omega), fun i hi => absurd hi (by omega),
      fun s h1 h2 => absurd h2 (by omega), fun s h1 h2 => absurd h2 (by omega)⟩
  | l :: ls, st, aOff, sCnt, ⟨out, _, ⟨hP, hC, hS⟩, hrest⟩, ⟨hoff, hsq, hcon⟩ => by
    dsimp only
    have hout : out = perm rounds (padBlock st (fun k => heapStream heap 0#64 (aOff + k)) l.inLen) := by
      rw [← hoff]; exact (permStep_real rounds dom _ out (padBlock_length ..)).mp hP
    obtain ⟨R1, R2, R3, R4⟩ := txCalls_real rounds dom heap a ar chals bitsMask powMask ls out _ _ hrest hcon
    have hlc : laneCalls (l :: ls) = (l.inLen, l.squeezeIdx.isSome) :: laneCalls ls := rfl
    have hd : drawn (laneCalls (l :: ls)) = (if l.squeezeIdx.isSome then 1 else 0) + drawn (laneCalls ls) := by
      rw [hlc, drawn_cons]
    have ha : absorbed (laneCalls (l :: ls)) = l.inLen + absorbed (laneCalls ls) := by rw [hlc, absorbed_cons]
    generalize hsc : sCnt + (if l.squeezeIdx.isSome = true then 1 else 0) = sN at R1 R3 R4
    have hD : ∀ n, squeezedFrom (perm rounds) (heapStream heap 0#64) (laneCalls (l :: ls)) st aOff sCnt n =
        if l.squeezeIdx.isSome = true ∧ 17 * sCnt ≤ n ∧ n < 17 * sCnt + 17 then out.getD (n - 17 * sCnt) 0#64
        else squeezedFrom (perm rounds) (heapStream heap 0#64) (laneCalls ls) out (aOff + l.inLen) sN n := by
      intro n
      rw [hlc, ← hsc]
      simp only [squeezedFrom, hout]
    -- the block a drawn-from index names: this lane's, or a later lane's
    have hcase : ∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls (l :: ls)) →
        (s = sCnt ∧ l.squeezeIdx = some sCnt) ∨ (sN ≤ s ∧ s < sN + drawn (laneCalls ls)) := by
      intro s h1 h2
      rw [hd] at h2
      cases hb : l.squeezeIdx with
      | none =>
        rw [hb] at hsc h2
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] at hsc h2
        right; omega
      | some s' =>
        have := hsq s' hb
        subst this
        rw [hb] at hsc h2
        simp only [Option.isSome_some, ite_true] at hsc h2
        by_cases he : s = s'
        · exact Or.inl ⟨he, rfl⟩
        · right; omega
    have hnot : ∀ n, 17 * sN ≤ n → ¬(l.squeezeIdx.isSome = true ∧ 17 * sCnt ≤ n ∧ n < 17 * sCnt + 17) := by
      rintro n hn ⟨hb, -, h3⟩
      rw [hb, ite_eq_left rfl] at hsc
      omega
    refine ⟨fun s j h1 h2 hj => ?_, fun i hi v hv => ?_, fun s h1 h2 hp => ?_, fun s h1 h2 q hq hq17 => ?_⟩
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [(hS _ hs').1 j hj, hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩]
        congr 1; omega
      · rw [R1 s j h3 h4 hj, hD, ite_eq_right (hnot _ (by omega))]
    · rw [ha] at hi
      by_cases hil : i < l.inLen
      · rw [← hoff] at hv ⊢; exact hC i hil v hv
      · have := R2 (i - l.inLen) (by omega) v (by rw [show aOff + l.inLen + (i - l.inLen) = aOff + i by omega]; exact hv)
        rwa [show aOff + l.inLen + (i - l.inLen) = aOff + i by omega] at this
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩, Nat.sub_self]
        exact (hS _ hs').2.1 hp
      · rw [hD, ite_eq_right (hnot _ (by omega))]
        exact R3 s h3 h4 hp
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩, show 17 * s + q.1 - 17 * s = q.1 by omega]
        exact (hS _ hs').2.2 q hq hq17
      · rw [hD, ite_eq_right (hnot _ (by omega))]
        exact R4 s h3 h4 q hq hq17

#assert_std_axioms contig_of_contigB txCalls_real

end PanZk.Zkvm.TransparentOpeningSound
