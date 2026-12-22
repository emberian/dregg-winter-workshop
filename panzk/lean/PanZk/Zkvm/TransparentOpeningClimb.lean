import PanZk.Zkvm.TransparentOpeningClimbLane

/-! # The opening's climb chains reach the stages' roots

Along a stage's climb chain (`SpTri.region_ind`) every status-0 climb record (`ClimbLane`, from
`TransparentOpeningClimbLane.tri_climbProg`) is one step of the model's queue climb `qrun`
(`climb_step`, `climb_chain`), with three bounds carried so 64-bit arithmetic matches the model's
naturals: every queued index is at least the current half; the tail plus the levels left stays
below 2^64; the level plus the half never grows.

`climb_root`: if a stage's queue holds its leaves `(2^h + q, d)` with positions nonempty, increasing
and below `2^h`, then `rootFromOpening` of those leaves and the siblings is the stage's root.
`opening_climbs`, `opening_roots`: from the derivation of the opening's entry only, for every
stage, whenever the queue items the climb chain starts on are its leaves as above, `rootFromOpening`
of the leaves and the siblings as `arenaProof` reads them is the root digest. -/

namespace PanZk.Zkvm.TransparentOpeningClimb

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SpGrows (simpleX xouts)
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentDuplex (perm)
open Dsig.Spine.BinPcsVerify (le64 Bytes hashNode climbOne)
open Dsig.Emit (KeccakState keccakP12 getLaneKs xorByteKs xorLaneKs squeezeByteList keccakRate)
open Dsig.Emit.Duplex (wordBytes wordsBytes)
open PanZk.WitnessedCall.Text (lanesOf perm_lane absorbFin turboShake_eq squeeze_eq)
open PanZk.Zkvm.SemVmTranscript (placed placed_wordsBytes xorBytesFrom lane_xorBytesFrom getLane_xorLane)

set_option autoImplicit false

/-! ## Along the chain: the queue climb `qrun` -/

/-- Queue item `j`: the node index and the digest in the four cells from `pQ + 4 j`. -/
def itemAt (dw : Nat) (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (j : Nat) : Item :=
  ((cellWord H (pQ + BitVec.ofNat 64 (4 * j)) 0).toNat, digW dw fun k => cellWord H (pQ + BitVec.ofNat 64 (4 * j)) (1 + k))

/-- The queue from head `hp` to tail `tp`. -/
def climbQ (dw : Nat) (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) : List Item :=
  (List.range (tp - hp)).map fun i => itemAt dw H pQ (hp + i)

/-- Sibling `j`: the digest in the three cells from `pSib + 3 j`. -/
def sibAt (dw : Nat) (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (j : Nat) : Bytes :=
  digW dw fun k => cellWord H (pSib + BitVec.ofNat 64 (3 * j)) k

/-- The siblings from position `sp` to the count `nsib`. -/
def sibsOf (dw : Nat) (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) : List Bytes :=
  (List.range (nsib - sp)).map fun i => sibAt dw H pSib (sp + i)

/-- The levels the queue's nodes still climb: the sum of their indices' logarithms. -/
def phi (Q : List Item) : Nat := (Q.map fun x => Nat.log2 x.1).sum

theorem climbQ_cons {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) (h : hp < tp) :
    climbQ dw H pQ hp tp = itemAt dw H pQ hp :: climbQ dw H pQ (hp + 1) tp := by
  unfold climbQ
  rw [show tp - hp = (tp - (hp + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem climbQ_snoc {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) (h : hp ≤ tp) :
    climbQ dw H pQ hp (tp + 1) = climbQ dw H pQ hp tp ++ [itemAt dw H pQ tp] := by
  unfold climbQ
  rw [show tp + 1 - hp = (tp - hp) + 1 by omega, List.range_succ, List.map_append, List.map_singleton]
  congr 3; omega

theorem sibsOf_cons {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) (h : sp < nsib) :
    sibsOf dw H pSib sp nsib = sibAt dw H pSib sp :: sibsOf dw H pSib (sp + 1) nsib := by
  unfold sibsOf
  rw [show nsib - sp = (nsib - (sp + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem sibsOf_nil {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) (h : nsib ≤ sp) :
    sibsOf dw H pSib sp nsib = [] := by
  simp [sibsOf, show nsib - sp = 0 by omega]

theorem phi_cons (x : Item) (Q : List Item) : phi (x :: Q) = Nat.log2 x.1 + phi Q := by
  simp [phi]

theorem phi_append (Q R : List Item) : phi (Q ++ R) = phi Q + phi R := by
  simp [phi, List.sum_append]

theorem log2_half (n : Nat) (h : 2 ≤ n) : Nat.log2 (n / 2) + 1 = Nat.log2 n := by
  rw [Nat.log2_def n]; simp [h]

theorem shl2_ofNat (x : BitVec 64) : x <<< 2 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem idx3_ofNat (x : BitVec 64) : (x <<< 1) + x = BitVec.ofNat 64 (3 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  omega

theorem ofNat4_succ (j : Nat) : BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]

/-- **What the chain gives a status-`0` lane** on head `a0`, tail `a1` and carried words `cs`: when the
queue from head to tail is nonempty, its node indices are at least `2` and at least the half, its
tail with its levels fits below `2 ^ 64`, and the level with the half below `2 ^ 63`, the queue climb
from the lane's level and half on the queue and the siblings from its position ends at the stage's
root with every sibling consumed. -/
def ClimbG (dw : Nat) (H : BitVec 64 → BitVec 64 × BitVec 64) (tree rootPos : Nat) (a0 a1 : BitVec 64)
    (cs : List (BitVec 64)) : Prop :=
  a0.toNat < a1.toNat →
  (∀ x ∈ climbQ dw H (cs.getD 1 0#64) a0.toNat a1.toNat, 2 ≤ x.1 ∧ (cs.getD 5 0#64).toNat ≤ x.1) →
  a1.toNat + phi (climbQ dw H (cs.getD 1 0#64) a0.toNat a1.toNat) < 2 ^ 64 →
  (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat < 2 ^ 63 →
  ∃ f, qrun (.turboShake (8 * dw)) tree f (cs.getD 4 0#64).toNat (cs.getD 5 0#64).toNat (climbQ dw H (cs.getD 1 0#64) a0.toNat a1.toNat)
    (sibsOf dw H (cs.getD 2 0#64) (cs.getD 0 0#64).toNat (cs.getD 3 0#64).toNat) =
      some (digW dw fun k => heapStream H 0#64 (rootPos + k), [])

theorem climb_close {ms : Dsig.Spine.BinPcsVerify.MerkleSuite} {tree lvl half cl ch : Nat} {Q rest : List Item} {S S' : List Bytes} {x : Item} {R : Bytes}
    (hstep : qstep ms tree lvl half Q S = some (rest, x, S', cl, ch)) (hfin : x.1 = 1 → x.2 = R ∧ S' = [])
    (hnext : x.1 ≠ 1 → ∃ f, qrun ms tree f cl ch (rest ++ [x]) S' = some (R, [])) :
    ∃ f, qrun ms tree f lvl half Q S = some (R, []) := by
  by_cases h1 : x.1 = 1
  · obtain ⟨h2, h3⟩ := hfin h1
    exact ⟨1, by simp [qrun, hstep, h1, h2, h3]⟩
  · obtain ⟨f, hf⟩ := hnext h1
    exact ⟨f + 1, by simp [qrun, hstep, h1, hf]⟩

theorem toNat_add_small (x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem climbQ_split {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (a b c : Nat) (hab : a ≤ b)
    (hbc : b ≤ c) : climbQ dw H pQ a c = climbQ dw H pQ a b ++ climbQ dw H pQ b c := by
  unfold climbQ
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem qstep_merge (ms : Dsig.Spine.BinPcsVerify.MerkleSuite) (tree lvl half n : Nat) (d e : Bytes) (r : List Item)
    (S : List Bytes) :
    qstep ms tree lvl half ((n, d) :: (n ^^^ 1, e) :: r) S =
      some (r, (n / 2, hashNode ms tree (if n / 2 < half then lvl + 1 else lvl)
        (n / 2 - if n / 2 < half then half / 2 else half) d e), S,
        if n / 2 < half then lvl + 1 else lvl, if n / 2 < half then half / 2 else half) := by
  simp only [qstep, beq_self_eq_true, ite_true]
  split <;> simp_all

theorem qstep_single (ms : Dsig.Spine.BinPcsVerify.MerkleSuite) (tree lvl half n : Nat) (d : Bytes) (r : List Item)
    (S : List Bytes) (hr : ∀ m e r', r = (m, e) :: r' → m ≠ n ^^^ 1) :
    qstep ms tree lvl half ((n, d) :: r) S =
      (climbOne ms tree (if n / 2 < half then lvl + 1 else lvl) (if n / 2 < half then half / 2 else half) n d S).map
        fun (x, s) => (r, x, s, if n / 2 < half then lvl + 1 else lvl, if n / 2 < half then half / 2 else half) := by
  cases r with
  | nil => simp only [qstep]; split <;> simp_all
  | cons y r' =>
    obtain ⟨m, e⟩ := y
    have hm : (m == n ^^^ 1) = false := by simpa using hr m e r' rfl
    simp only [qstep, hm, Bool.false_eq_true, ite_false]
    split <;> simp_all

theorem getLsbD0 (N : BitVec 64) : N.getLsbD 0 = decide (N.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

set_option maxHeartbeats 4000000 in
/-- **One lane of the chain.** A lane's `ClimbLane`, and `ClimbG` of every lane it calls, give its
own `ClimbG`. -/
theorem climb_step (E : Env) {dw : Nat} (rid tree rootPos : Nat) (htree : tree < 2 ^ 64) (hL : ClimbLane E rid tree rootPos dw)
    (hIH : ∀ a0 a1 cs, Called E (BitVec.ofNat 64 rid) a0 a1 cs → ClimbG dw E.heap tree rootPos a0 a1 cs) :
    ClimbG dw E.heap tree rootPos (E.w 0) (E.w 1) [E.w 2, E.w 3, E.w 4, E.w 5, E.w 6, E.w 7] := by
  unfold ClimbG
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  intro hlt hQ hphi hlv
  unfold ClimbLane at hL
  dsimp only at hL
  generalize hNdef : cellWord E.heap (E.w 3 + E.w 0 <<< 2) 0 = N at hL
  obtain ⟨hS1, hT0, hT1, hroot, hnext⟩ := hL
  rw [climbQ_cons _ _ _ _ hlt] at hQ hphi ⊢
  have hitem : itemAt dw E.heap (E.w 3) (E.w 0).toNat =
      (N.toNat, digW dw fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)) := by
    simp only [itemAt, ← shl2_ofNat, hNdef]
  rw [hitem] at hQ hphi ⊢
  have hn := hQ _ List.mem_cons_self
  simp only at hn
  rw [phi_cons] at hphi
  simp only at hphi
  have hlogn : 1 ≤ Nat.log2 N.toNat := by have := log2_half N.toNat hn.1; omega
  have htp : (E.w 1).toNat + 1 < 2 ^ 64 := by omega
  have hon : (N >>> 1).toNat = N.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhalf2 : (E.w 7 >>> 1).toNat = (E.w 7).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlvl1 : (E.w 6 + 1#64).toNat = (E.w 6).toNat + 1 := toNat_add_small _ 1 (by omega)
  let cl := if N.toNat / 2 < (E.w 7).toNat then (E.w 6).toNat + 1 else (E.w 6).toNat
  let ch := if N.toNat / 2 < (E.w 7).toNat then (E.w 7).toNat / 2 else (E.w 7).toNat
  have hcl : (if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 6 + 1#64 else E.w 6).toNat = cl := by
    simp only [hon, cl, decide_eq_true_eq]; split <;> simp [hlvl1]
  have hchv : (if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7).toNat = ch := by
    simp only [hon, ch, decide_eq_true_eq]; split <;> simp [hhalf2]
  have hch_le : ch ≤ N.toNat / 2 := by
    simp only [ch]; split
    · exact Nat.div_le_div_right hn.2
    · omega
  have hidx : (N >>> 1 - if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7).toNat =
      N.toNat / 2 - ch := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hchv, hon]; exact hch_le), hchv, hon]
  have htreeN : (BitVec.ofNat 64 tree).toNat = tree := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htree]
  simp only [htreeN, hcl, hidx] at hT1 hroot
  generalize hMB : (decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) &&
      decide (cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) 0 = N ^^^ 1#64)) = MB at hS1 hT1 hroot hnext
  have hhp1 : (E.w 0 + 1#64).toNat = (E.w 0).toNat + 1 := toNat_add_small _ 1 (by omega)
  have htp1 : (E.w 1 + 1#64).toNat = (E.w 1).toNat + 1 := toNat_add_small _ 1 htp
  have hhb : E.w 3 + E.w 0 <<< 2 + 4#64 = E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1)) := by
    rw [shl2_ofNat, BitVec.add_assoc, ofNat4_succ]
  have hta : E.w 3 + E.w 1 <<< 2 = E.w 3 + BitVec.ofNat 64 (4 * (E.w 1).toNat) := by rw [shl2_ofNat]
  have hsa : E.w 4 + (E.w 2 <<< 1 + E.w 2) = E.w 4 + BitVec.ofNat 64 (3 * (E.w 2).toNat) := by rw [idx3_ofNat]
  have hitemT : itemAt dw E.heap (E.w 3) (E.w 1).toNat =
      (N.toNat / 2, digW dw fun k => cellWord E.heap (E.w 3 + E.w 1 <<< 2) (1 + k)) := by
    simp only [itemAt, ← hta, hT0, hon]
  have hchh : ch ≤ (E.w 7).toNat := by simp only [ch]; split <;> omega
  have hclose : ∀ (hpnB spB : BitVec 64), (E.w 0).toNat + 1 ≤ hpnB.toNat → hpnB.toNat ≤ (E.w 1).toNat →
      N.toNat / 2 ≠ 1 →
      Called E (BitVec.ofNat 64 rid) hpnB (E.w 1 + 1#64) [spB, E.w 3, E.w 4, E.w 5,
        if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 6 + 1#64 else E.w 6,
        if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7] →
      ∃ f, qrun (.turboShake (8 * dw)) tree f cl ch (climbQ dw E.heap (E.w 3) hpnB.toNat (E.w 1).toNat ++
        [(N.toNat / 2, digW dw fun k => cellWord E.heap (E.w 3 + E.w 1 <<< 2) (1 + k))])
        (sibsOf dw E.heap (E.w 4) spB.toNat (E.w 5).toNat) = some (digW dw fun k => heapStream E.heap 0#64 (rootPos + k), []) := by
    intro hpnB spB h1 h2 h3 hc
    have G := hIH _ _ _ hc
    unfold ClimbG at G
    simp only [List.getD_cons_succ, List.getD_cons_zero] at G
    rw [htp1, climbQ_snoc _ _ _ _ h2, hitemT, hcl, hchv] at G
    have hsplit := climbQ_split (dw := dw) E.heap (E.w 3) ((E.w 0).toNat + 1) hpnB.toNat (E.w 1).toNat h1 h2
    have hlh := log2_half N.toNat hn.1
    refine G (by omega) (fun x hx => ?_) ?_ ?_
    · rcases List.mem_append.mp hx with hx | hx
      · have := hQ x (List.mem_cons_of_mem _ (by rw [hsplit]; exact List.mem_append_right _ hx))
        exact ⟨this.1, by omega⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨by omega, hch_le⟩
    · rw [phi_append, phi_cons, show phi [] = 0 from rfl]
      rw [hsplit, phi_append] at hphi
      simp only
      omega
    · simp only [cl, ch]; split <;> omega
  have hS0 : (E.w 2).toNat = (E.w 5).toNat → sibsOf dw E.heap (E.w 4) (E.w 2).toNat (E.w 5).toNat = [] :=
    fun h => sibsOf_nil _ _ _ _ (by omega)
  have hon1 : N.toNat / 2 = 1 → N >>> 1 = 1#64 := fun h => BitVec.eq_of_toNat_eq (by rw [hon, h]; rfl)
  have hon1' : N.toNat / 2 ≠ 1 → N >>> 1 ≠ 1#64 := fun h e => h (by rw [← hon, e]; rfl)
  -- a lone node: the next sibling
  have hsingle : MB = false → (∀ m e r', climbQ dw E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat = (m, e) :: r' →
      m ≠ N.toNat ^^^ 1) → ∃ f, qrun (.turboShake (8 * dw)) tree f (E.w 6).toNat (E.w 7).toNat
        ((N.toNat, digW dw fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)) ::
          climbQ dw E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat)
        (sibsOf dw E.heap (E.w 4) (E.w 2).toNat (E.w 5).toNat) = some (digW dw fun k => heapStream E.heap 0#64 (rootPos + k), []) := by
    intro hF hr
    subst hF
    have hsp := hS1 rfl
    simp only [Bool.false_eq_true, ite_false] at hT1 hroot hnext
    let D := digW dw fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
    let sb := sibAt dw E.heap (E.w 4) (E.w 2).toNat
    let OUT := if N.toNat % 2 == 0 then hashNode (.turboShake (8 * dw)) tree cl (N.toNat / 2 - ch) D sb
      else hashNode (.turboShake (8 * dw)) tree cl (N.toNat / 2 - ch) sb D
    have hsel : hashNode (.turboShake (8 * dw)) tree cl (N.toNat / 2 - ch)
        (digW dw fun k => if N.getLsbD 0 = true then cellWord E.heap (E.w 4 + (E.w 2 <<< 1 + E.w 2)) k
          else cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k))
        (digW dw fun k => if N.getLsbD 0 = true then cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
          else cellWord E.heap (E.w 4 + (E.w 2 <<< 1 + E.w 2)) k) = OUT := by
      simp only [OUT, D, sb, sibAt, ← hsa, getLsbD0]
      by_cases hodd : N.toNat % 2 = 1
      · simp [hodd]
      · have h0 : N.toNat % 2 = 0 := by omega
        simp [h0]
    rw [hsel] at hT1 hroot
    have hsp1 : (E.w 2 + 1#64).toNat = (E.w 2).toNat + 1 := toNat_add_small _ 1 (by omega)
    rw [sibsOf_cons _ _ _ _ hsp]
    refine climb_close (rest := climbQ dw E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat)
      (x := (N.toNat / 2, OUT)) (S' := sibsOf dw E.heap (E.w 4) ((E.w 2).toNat + 1) (E.w 5).toNat) (cl := cl) (ch := ch)
      ?_ (fun h1 => ?_) fun h1 => ?_
    · rw [qstep_single _ _ _ _ _ _ _ _ hr]
      simp [climbOne, OUT, cl, ch, D, sb]
    · obtain ⟨h2, h3⟩ := hroot (hon1 h1)
      refine ⟨h2.symm, sibsOf_nil _ _ _ _ ?_⟩
      have := congrArg BitVec.toNat h3
      rw [hsp1] at this; omega
    · have := hclose (E.w 0 + 1#64) (E.w 2 + 1#64) (by omega) (by omega) h1 (hnext (hon1' h1))
      rw [hhp1, hsp1, hT1] at this
      exact this
  by_cases hB : (E.w 0).toNat + 1 < (E.w 1).toNat
  · have hc2 := climbQ_cons (dw := dw) E.heap (E.w 3) _ _ hB
    have hit1 : itemAt dw E.heap (E.w 3) ((E.w 0).toNat + 1) =
        ((cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) 0).toNat,
          digW dw fun k => cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) (1 + k)) := rfl
    by_cases hm : (cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) 0).toNat = N.toNat ^^^ 1
    · have hMBt : MB = true := by
        rw [← hMB, hhp1, hhb]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hB, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_xor, hm]; rfl)⟩
      subst hMBt
      simp only [ite_true] at hT1 hroot hnext
      rw [hhb] at hT1 hroot
      rw [hc2, hit1, hm]
      have hhp2 : (E.w 0 + 2#64).toNat = (E.w 0).toNat + 2 := toNat_add_small _ 2 (by omega)
      refine climb_close (qstep_merge _ tree (E.w 6).toNat (E.w 7).toNat N.toNat _ _ _ _) (fun h1 => ?_) fun h1 => ?_
      · obtain ⟨h2, h3⟩ := hroot (hon1 h1)
        exact ⟨h2.symm, hS0 (congrArg BitVec.toNat h3)⟩
      · have := hclose (E.w 0 + 2#64) (E.w 2) (by omega) (by omega) h1 (hnext (hon1' h1))
        rw [hhp2, hT1] at this
        exact this
    · refine hsingle ?_ fun m e r' h => ?_
      · rw [← hMB, hhp1, hhb]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr fun h => hm (by rw [h, BitVec.toNat_xor]; rfl)
      · rw [hc2, hit1] at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rw [← h.1.1]; exact hm
  · refine hsingle ?_ fun m e r' h => ?_
    · rw [← hMB, hhp1]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl hB
    · simp [climbQ, show (E.w 1).toNat - ((E.w 0).toNat + 1) = 0 by omega] at h

attribute [local irreducible] SP.regionC in
/-- **The climb chain.** In a book whose sources with the id `rid` are the climb region of stage
`tree`, every status-`0` record of it meets `ClimbG`: along its calls of the next lane
(`SpTri.region_ind`), each lane's run gives `ClimbLane` (`tri_climbProg`) and so `ClimbG` from the
lane it calls (`climb_step`). -/
theorem climb_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (rid tree : Nat) (st : QpStage)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = climbSrc rid tree st {})
    (htree : tree < 2 ^ 64) (hdw : 4 ≤ st.dw ∧ st.dw ≤ 6) :
    ∀ r : SRec, BookSem b heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r → r.region = BitVec.ofNat 64 rid →
      r.status = 0#64 → ClimbG st.dw heap tree st.rootPos r.arg0 r.arg1 r.carry := by
  refine region_ind b heap _ rid s!"binpcs_climb{tree}" 1 6 (climbProg rid tree st {})
    (fun src hs hid => (hsrc src hs hid).trans (climbSrc_eq _ _ _ _)) _ ?_
  intro r _ _ hcl E hE1 hE2 _ _ hIH htri
  let Hin : Prop := ∀ i < 2 + 6, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 8) n ∧ Hin)
    (fun _ _ _ => ClimbLane E rid tree st.rootPos st.dw ∧ Hin)
    (tri_frame E (tri_climbProg E hE2 rid tree st hdw) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have hc := climb_step E rid tree st.rootPos htree hlane fun a0 a1 cs ⟨f, rep, hmem, hst0⟩ => by
    have := hIH _ _ _ _ _ _ hmem rfl hst0
    rw [hE1]; exact this
  rw [hE1] at hc
  have hcarry : [E.w 2, E.w 3, E.w 4, E.w 5, E.w 6, E.w 7] = r.carry := by
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    have hi : i < 6 := by simpa using h1
    have := hin (2 + i) (by omega)
    rw [getD_append_ge _ _ _ _ (by simp), show 2 + i - [r.arg0, r.arg1].length = i by simp,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    rw [← this]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    all_goals rfl
  rw [hin 0 (by omega), hin 1 (by omega), hcarry] at hc
  exact hc

open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
theorem increasing_lt : ∀ (a : Nat) (l : List Nat), increasing (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, h => absurd h List.not_mem_nil
  | a, b :: l, h, x, hx => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (increasing_lt b l h.2 x hx)

open Dsig.Spine.BinPcsVerify (increasing) in
theorem increasing_length (B : Nat) : ∀ (l : List Nat) (lo : Nat), lo ≤ B → increasing l = true →
    (∀ x ∈ l, lo ≤ x ∧ x < B) → l.length + lo ≤ B
  | [], lo, hlo, _, _ => by simpa using hlo
  | a :: l, lo, _, hinc, hb => by
    have ha := hb a List.mem_cons_self
    have hl : increasing l = true := by
      cases l with
      | nil => simp [increasing]
      | cons b l => simp only [increasing, Bool.and_eq_true] at hinc; exact hinc.2
    have := increasing_length B l (a + 1) (by omega) hl fun x hx =>
      ⟨increasing_lt a l hinc x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]; omega

theorem climbQ_length {dw : Nat} (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (a b : Nat) :
    (climbQ dw H pQ a b).length = b - a := by simp [climbQ]

theorem phi_leaves (h : Nat) : ∀ (leaves : List Item), (∀ x ∈ leaves, x.1 < 2 ^ h) →
    phi (leaves.map fun (i, d) => (2 ^ h + i, d)) = leaves.length * h
  | [], _ => by simp [phi]
  | x :: l, hl => by
    rw [List.map_cons, phi_cons, phi_leaves h l fun y hy => hl y (List.mem_cons_of_mem _ hy), List.length_cons,
      Nat.succ_mul]
    have hx := hl x List.mem_cons_self
    have : Nat.log2 (2 ^ h + x.1) = h :=
      (Nat.log2_eq_iff (by have := Nat.two_pow_pos h; omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
    simp only [this]; omega

open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
/-- **A stage's climb chain reaches its root.** A status-`0` lane of the climb chain on head `0`,
tail `K`, sibling position `0`, level `1` and half `2 ^ (h - 1)` (`ClimbG`), whose queue holds the
leaves `(2 ^ h + q, d)` of nonempty, increasing positions `q < 2 ^ h` for a tree of height `h` in
`1 .. 56`, makes `rootFromOpening` of the leaves and the siblings the stage's root
(`qrun_iff_rootFromOpening`). -/
theorem climb_root {dw : Nat} (heap : BitVec 64 → BitVec 64 × BitVec 64) (tree h rootPos K : Nat) (pQ pSib nsib : BitVec 64)
    (leaves : List Item)
    (hG : ClimbG dw heap tree rootPos 0#64 (BitVec.ofNat 64 K) [0#64, pQ, pSib, nsib, 1#64, BitVec.ofNat 64 (2 ^ (h - 1))])
    (h0 : 0 < h) (h56 : h ≤ 56) (hQ : climbQ dw heap pQ 0 K = leaves.map fun (i, d) => (2 ^ h + i, d))
    (hne : leaves ≠ []) (hinc : increasing (leaves.map (·.1)) = true) (hlt : ∀ x ∈ leaves, x.1 < 2 ^ h) :
    rootFromOpening (.turboShake (8 * dw)) tree h leaves (sibsOf dw heap pSib 0 nsib.toNat) =
      some (digW dw fun k => heapStream heap 0#64 (rootPos + k)) := by
  have hKl : K = leaves.length := by
    have := congrArg List.length hQ
    rw [climbQ_length, List.length_map] at this; omega
  have hlen := increasing_length (2 ^ h) (leaves.map (·.1)) 0 (Nat.zero_le _) hinc fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.zero_le _, hlt y hy⟩
  rw [List.length_map] at hlen
  have hh : 2 ^ h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h56
  have hh1 : 2 ^ (h - 1) ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) (by omega : h - 1 ≤ 55)
  have hK64 : K < 2 ^ 64 := by omega
  unfold ClimbG at hG
  simp only [List.getD_cons_succ, List.getD_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK64,
    Nat.mod_eq_of_lt (show 2 ^ (h - 1) < 2 ^ 64 by omega)] at hG
  rw [hQ] at hG
  have hphi := phi_leaves h leaves hlt
  have hlpos : 0 < leaves.length := List.length_pos_iff.mpr hne
  obtain ⟨f, hf⟩ := hG (by simp; omega)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h2 : 2 ≤ 2 ^ h := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) h0; simpa using this
      have h3 : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
      simp only; omega)
    (by
      rw [hphi, ← hKl]
      have : K * h ≤ 2 ^ 56 * 56 := Nat.mul_le_mul (by omega) h56
      omega)
    (by simp; omega)
  simp only [show (0 : Nat) % 2 ^ 64 = 0 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl] at hf
  exact (qrun_iff_rootFromOpening _ tree h h0 (by omega) leaves _ _ hne hinc hlt).mp ⟨f, hf⟩

/-! ## The stages' climb chains, from the derivation -/

theorem flatMap_two_odd {α β : Type} (f g : α → β) : ∀ (l : List α) (i : Nat) (hi : i < l.length),
    (l.flatMap fun a => [f a, g a])[2 * i + 1]? = some (g l[i])
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => rfl
  | a :: l, i + 1, hi => by
    rw [List.flatMap_cons, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
    exact flatMap_two_odd f g l i (by simpa using hi)

/-- Every stage of a row's plan hashes at the row's digest width. -/
theorem qpStages_getD_dw (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (p : SemVmTranscript.TxPlan) (s : Nat)
    (hs : s < (qpStages r p).length) : ((qpStages r p).getD s default).dw = SemVmTranscript.digestWords r := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
  simp [qpStages]

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan) in
/-- The opening's source after the entry, transcript chain, query list and stage `s`'s leaf chain is
stage `s`'s climb chain. -/
theorem openingBook_climb (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (o s : Nat)
    (hs : s < r.folds.length) :
    (openingBook r desc o).srcs[4 + 2 * s]? =
      some (climbSrc (o + 4 + 2 * s) s ((qpStages r (openingPlan r)).getD s default) {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  have hl : s < (qpStages r (openingPlan r)).zipIdx.length := by
    rw [List.length_zipIdx, TransparentOpeningEntry.qpStages_length]; exact hs
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by
    rw [TransparentOpeningEntry.flatMap_two_length]; simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, show 4 + 2 * s - (0 + 1 + 1 + 1) = 2 * s + 1 by omega]
  rw [flatMap_two_odd _ _ _ s hl]
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, show s < (qpStages r (openingPlan r)).length by
    rw [TransparentOpeningEntry.qpStages_length]; exact hs]

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord) in
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions) in
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv opening_stages) in
/-- **Every stage's climb chain, from the derivation.** For the book the emitter writes, in an
accepted run over the real sponge, the opening's entry makes every stage's calls (`StageCall`, with
`Ks` the counts the leaf chains return, `Ks 0` the count at `kCell`), and the first lane of stage
`s`'s climb chain, on head `0`, tail `Ks s`, sibling position `0`, the header's queue pointer,
sibling pointer and sibling count, level `1` and half `2 ^ (h - 1)`, meets `ClimbG`
(`climb_chain`). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_climbs (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ Ks : Nat → BitVec 64, Ks 0 = (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1 ∧
      ∀ s < r.folds.length, StageCall heap
        (fun k a0 a1 cs => ∃ f ret fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (fun k a0 a1 cs ret => ∃ f fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (openingPlan r).arena (qpStages r (openingPlan r)) (4 + nRegions steps)
        (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 Ks s ∧
      ClimbG (SemVmTranscript.digestWords r) heap s ((qpStages r (openingPlan r)).getD s default).rootPos 0#64 (Ks s)
        [0#64, hv heap (openingPlan r).arena s 5, hv heap (openingPlan r).arena s 3, hv heap (openingPlan r).arena s 2,
          1#64, BitVec.ofNat 64 (2 ^ (((qpStages r (openingPlan r)).getD s default).h - 1))] := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  obtain ⟨Ks, hK0, hst⟩ := opening_stages steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus
  refine ⟨Ks, hK0, fun s hs => ⟨hst s hs, ?_⟩⟩
  obtain ⟨-, -, f, ret, fuel, hrec⟩ := hst s hs
  have e := openingBook_climb r desc (4 + nRegions steps) s hs
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have hsrc : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
      BitVec.ofNat 64 (4 + nRegions steps + 4 + 2 * s) →
      src = climbSrc (4 + nRegions steps + 4 + 2 * s) s ((qpStages r (openingPlan r)).getD s default) {} :=
    fun src hs' hid => by
      have := hb (4 + 2 * s) (by rw [hop]; exact hlt) src hs'
        (by rw [show 4 + nRegions steps + (4 + 2 * s) = 4 + nRegions steps + 4 + 2 * s by omega]; exact hid)
      rw [this]
      simp only [hop]
      rw [e]
  have hs64 : s < 2 ^ 64 := by simp only at hsize; omega
  have hdw := qpStages_getD_dw r (openingPlan r) s (by rw [TransparentOpeningEntry.qpStages_length]; exact hs)
  rw [← hdw]
  exact climb_chain _ heap _ s _ hsrc hs64 (by rw [hdw]; exact SemVmTranscript.digestWords_le r) _ hrec rfl rfl

/-- The siblings the climb reads are the opening's siblings as `arenaProof` reads them
(`TransparentOpeningSound.stageOpening`): digest `i` at the word `2 (pSib + 3 i)`. -/
theorem sibsOf_eq (dw : Nat) (heap : BitVec 64 → BitVec 64 × BitVec 64) (pSib nsib : BitVec 64) :
    sibsOf dw heap pSib 0 nsib.toNat = (List.range nsib.toNat).map fun i =>
      TransparentOpeningSound.digestW dw (heapStream heap 0#64) (2 * (pSib.toNat + 3 * i)) := by
  unfold sibsOf
  simp only [Nat.sub_zero, Nat.zero_add]
  apply List.map_congr_left
  intro i _
  unfold sibAt TransparentOpeningSound.digestW digW
  apply TransparentOpeningSound.flatMap_congr
  intro k _
  rw [← SemVmTranscript.cellWord_ofNat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord) in
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions) in
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv) in
open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
/-- **Every stage's opening reaches its root, given its queue.** For the book the emitter writes, in
an accepted run over the real sponge, with `Ks` the counts the leaf chains return (`StageCall`):
for every stage `s` (height `h`, root at `rootPos`), whenever the `Ks s` items of its queue are
leaves `(2 ^ h + q, d)` of nonempty, increasing positions `q < 2 ^ h`, `rootFromOpening` of the
leaves and the stage's siblings as `arenaProof` reads them is the root digest at `rootPos`
(`opening_climbs`, `climb_root`, `sibsOf_eq`). The queue's contents are what the stage's leaf
chain checks. Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_roots (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening)
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ Ks : Nat → BitVec 64, Ks 0 = (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1 ∧
      ∀ s < r.folds.length, StageCall heap
        (fun k a0 a1 cs => ∃ f ret fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (fun k a0 a1 cs ret => ∃ f fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (openingPlan r).arena (qpStages r (openingPlan r)) (4 + nRegions steps)
        (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 Ks s ∧
      ∀ leaves : List Item,
        climbQ (SemVmTranscript.digestWords r) heap (hv heap (openingPlan r).arena s 5) 0 (Ks s).toNat =
          leaves.map (fun (i, d) => (2 ^ ((qpStages r (openingPlan r)).getD s default).h + i, d)) →
        leaves ≠ [] → increasing (leaves.map (·.1)) = true →
        (∀ x ∈ leaves, x.1 < 2 ^ ((qpStages r (openingPlan r)).getD s default).h) →
        rootFromOpening (.turboShake r.target.digestBytes) s ((qpStages r (openingPlan r)).getD s default).h leaves
          ((List.range (hv heap (openingPlan r).arena s 2).toNat).map fun i =>
            TransparentOpeningSound.digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64)
              (2 * ((hv heap (openingPlan r).arena s 3).toNat + 3 * i))) =
          some (TransparentOpeningSound.digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64)
            ((qpStages r (openingPlan r)).getD s default).rootPos) := by
  obtain ⟨-, -, -, hh, -⟩ := TransparentOpeningQuery.queryChecked_facts _ _
    (TransparentOpeningQuery.opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨Ks, hK0, hst⟩ := opening_climbs steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus
  refine ⟨Ks, hK0, fun s hs => ⟨(hst s hs).1, fun leaves hq hne hinc hlt => ?_⟩⟩
  have hmem : (qpStages r (openingPlan r)).getD s default ∈ qpStages r (openingPlan r) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [TransparentOpeningEntry.qpStages_length]; exact hs)]
    exact List.getElem_mem _
  obtain ⟨h1, h56⟩ := hh _ hmem
  have hG := (hst s hs).2
  rw [(by simp : Ks s = BitVec.ofNat 64 (Ks s).toNat)] at hG
  rw [← sibsOf_eq, ← SemVmTranscript.digestWords_bytes r]
  exact climb_root heap s _ _ (Ks s).toNat _ _ _ leaves hG (by omega) h56 hq hne hinc hlt

#assert_std_axioms qpStages_getD_dw flatMap_two_odd openingBook_climb opening_climbs sibsOf_eq opening_roots

#assert_std_axioms increasing_lt increasing_length climbQ_length phi_leaves climb_root climb_chain climb_close toNat_add_small climbQ_split qstep_merge qstep_single getLsbD0 climb_step climbQ_cons climbQ_snoc sibsOf_cons sibsOf_nil phi_cons phi_append log2_half shl2_ofNat
  idx3_ofNat ofNat4_succ

end PanZk.Zkvm.TransparentOpeningClimb
