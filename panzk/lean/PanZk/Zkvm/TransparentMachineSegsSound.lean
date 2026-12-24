-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem
import PanZk.Zkvm.TransparentOpeningLeaf

/-! # The segments of a verifier's program

`segs_sound`: a run of the chain over `m` segment records says of each that its loads, its gates and its word checks hold
(`SegHolds`), each segment on a register file of its own, given what the three regions it calls say (`LoadsSound`,
`GatesSound`, `WordsSound`). -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SpTri PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord maskOf_bit)
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.TransparentOpeningClimb PanZk.Zkvm.TransparentOpeningLeaf PanZk.Zkvm.TransparentOpeningLeaf0
open PanZk.Zkvm.TransparentOpeningQuery (CalledR)
open Dsig.BinField

set_option autoImplicit false

/-- Entry `i` of the record at cell `rec_`. -/
def entry (heap : Heap) (rec_ i : Nat) : Nat := (word heap (2 * rec_ + i)).toNat

/-- The gates of the record at cell `rec_` of a main block. -/
def segGates (heap : Heap) (main rec_ : Nat) : List Gate :=
  (wordsOf heap (2 * (main + entry heap rec_ 2)) (2 * (main + entry heap rec_ 3))).map gateOf

/-- The registers it loads. -/
def segLoads (heap : Heap) (rec_ : Nat) : Nat := 2 * (entry heap rec_ 1 - entry heap rec_ 0)

/-- **A segment holds** on the register file at cell `file`: its loads, its gates and its word checks. -/
def SegHolds (heap : Heap) (main arena rec_ file : Nat) : Prop :=
  (∀ j < segLoads heap rec_, fileAt heap file j =
    valueAt heap (loadAt (2 * main) (2 * arena) (word heap (2 * (main + entry heap rec_ 0) + j)))) ∧
  GatesHold (F := bin320) (fileAt heap file) (segLoads heap rec_) (segGates heap main rec_) ∧
  ∀ j < entry heap rec_ 5 - entry heap rec_ 4,
    word heap (2 * main + (word heap (2 * (main + entry heap rec_ 4 + j))).toNat) = word heap (2 * (main + entry heap rec_ 4 + j) + 1)

/-- A record's cells are small, it loads something, and so are the addresses its word checks name. -/
def SegFits (heap : Heap) (main rec_ : Nat) : Prop :=
  entry heap rec_ 0 < entry heap rec_ 1 ∧ (∀ i < 6, entry heap rec_ i < 2 ^ 40) ∧
    ∀ j < entry heap rec_ 5 - entry heap rec_ 4, (word heap (2 * (main + entry heap rec_ 4 + j))).toNat < 2 ^ 59

/-- The registers `m` records from cell `rec_` may take. -/
def room (heap : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, rec_ => segLoads heap rec_ + 2 * (entry heap rec_ 3 - entry heap rec_ 2) + room heap m (rec_ + 4)

section Lane

variable (E : Env)

theorem tri_callRI (I : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I) (h0 : a0 ∈ I)
    (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.callC c k a0 a1 cs) (fun a n _ => Ids (a :: I) n ∧
      ((E.w c).getLsbD 0 = true → CalledR E (E.w k) (E.w a0) (E.w a1) (cs.map E.w) (E.w a))) :=
  tri_conseq E (tri_emit E (.call c k a0 a1 cs false) rfl rfl _) (fun _ _ h => h)
    fun a n e ⟨hI, hn, hsat⟩ => ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hn]; show x < x + 1; omega
      · have := hI x hx; rw [hn]; show x < a + 1; omega, fun hb => by
      obtain ⟨f, rep, hmem, hst, hret⟩ := hsat (hI c hc) (hI k hk) (hI a0 h0) (hI a1 h1) (fun x hx => hI x (hcs x hx)) hb
      exact ⟨f, rep, hmem, hst, hret.symm⟩⟩

/-- What a lane of the chain does, on its record's six words `c`. -/
structure SegLane (E : Env) (p n main arena file : BitVec 64) (c : Nat → BitVec 64) : Prop where
  run : ∃ r1 r2 : BitVec 64,
    CalledR E (BitVec.ofNat 64 loadsId) (main + c 0) (main + c 1) [main <<< 1, arena <<< 1, file] r1 ∧
    ((c 2).toNat < (c 3).toNat → CalledR E (BitVec.ofNat 64 gatesId) (main + c 2) (main + c 3) [file, r1] r2) ∧
    ((c 4).toNat < (c 5).toNat → ∃ r, CalledR E (BitVec.ofNat 64 wordsId) (main + c 4) (main + c 5) [main <<< 1] r) ∧
    ((p + 4#64).toNat < n.toNat → ∃ r, CalledR E (BitVec.ofNat 64 segsId) (p + 4#64) n
      [main, arena, if (c 2).toNat < (c 3).toNat then r2 else r1] r)

/-- A value id of a list, or the first argument's. -/
theorem getD_mem0 (l J : List Nat) (h : 0 ∈ J) (i : Nat) : l.getD i 0 ∈ l ++ J := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact List.mem_append_right _ h
  | some v => exact List.mem_append_left _ (List.mem_of_getElem? hi)

/-- The region's program, its record's words named. -/
def segsProg : SP Nat := do
  let one ← SP.const 1#64
  let self ← SP.const (BitVec.ofNat 64 segsId)
  let rec_ ← readCells one 0 3
  let w ← SP.shl 2 1; let aw ← SP.shl 3 1
  let kl ← SP.const (BitVec.ofNat 64 loadsId)
  let a0 ← SP.add 2 (rec_.getD 0 0)
  let a1 ← SP.add 2 (rec_.getD 1 0)
  let r1 ← SP.callC one kl a0 a1 [w, aw, 4]
  let g ← SP.ltu (rec_.getD 2 0) (rec_.getD 3 0)
  let kg ← SP.const (BitVec.ofNat 64 gatesId)
  let a2 ← SP.add 2 (rec_.getD 2 0)
  let a3 ← SP.add 2 (rec_.getD 3 0)
  let r2 ← SP.callC g kg a2 a3 [4, r1]
  let r ← SP.mux g r2 r1
  let c ← SP.ltu (rec_.getD 4 0) (rec_.getD 5 0)
  let kw ← SP.const (BitVec.ofNat 64 wordsId)
  let a4 ← SP.add 2 (rec_.getD 4 0)
  let a5 ← SP.add 2 (rec_.getD 5 0)
  let _ ← SP.callC c kw a4 a5 [w]
  let p1 ← SP.addK 0 4#64
  let more ← SP.ltu p1 1
  let _ ← SP.callNext more self p1 1 [2, 3, r]
  pure one

theorem segsSrc_eq : segsSrc = SP.regionC segsId "verifier_segments" 1 3 segsProg := rfl

/-- What is in the ids stays in them. -/
theorem up {x : Nat} {I J : List Nat} (h : x ∈ I ∨ False) (hs : I <:+ J := by simp [List.suffix_cons_iff]) : x ∈ J :=
  hs.subset (h.resolve_right id)

theorem tri_segsProg : Tri E (fun n _ => Ids [0, 1, 2, 3, 4] n) segsProg
    (fun _ _ _ => SegLane E (E.w 0) (E.w 1) (E.w 2) (E.w 3) (E.w 4) (cellWord E.heap (E.w 0))) := by
  unfold segsProg
  refine tri_thenK E (tri_constI E _ _) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_thenK E (tri_readCellsI E _ one 0 3 (by simp) (by simp)) fun rs => ?_
  have m : ∀ i, rs.getD i 0 ∈ rs ++ [self, one, 0, 1, 2, 3, 4] ∨ False := fun i => Or.inl (getD_mem0 rs _ (by simp) i)
  refine tri_thenK E (tri_shiftI E _ 2 _ (by simp)) fun w => ?_
  refine tri_thenK E (tri_shiftI E _ 3 _ (by simp)) fun aw => ?_
  refine tri_thenK E (tri_constI E _ _) fun kl => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 0))) fun a0 => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 1))) fun a1 => ?_
  refine tri_thenK E (tri_callRI E _ one kl a0 a1 [w, aw, 4] (by simp) (by simp) (by simp) (by simp) (by simp)) fun r1 => ?_
  refine tri_thenK E (tri_ltuI E _ _ _ (up (m 2)) (up (m 3))) fun g => ?_
  refine tri_thenK E (tri_constI E _ _) fun kg => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 2))) fun a2 => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 3))) fun a3 => ?_
  refine tri_thenK E (tri_callRI E _ g kg a2 a3 [4, r1] (by simp) (by simp) (by simp) (by simp) (by simp)) fun r2 => ?_
  refine tri_thenK E (tri_muxI E _ g r2 r1 (by simp) (by simp) (by simp)) fun r => ?_
  refine tri_thenK E (tri_ltuI E _ _ _ (up (m 4)) (up (m 5))) fun c => ?_
  refine tri_thenK E (tri_constI E _ _) fun kw => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 4))) fun a4 => ?_
  refine tri_thenK E (tri_addI E _ 2 _ (by simp) (up (m 5))) fun a5 => ?_
  refine tri_thenK E (tri_callRI E _ c kw a4 a5 [w] (by simp) (by simp) (by simp) (by simp) (by simp)) fun rwd => ?_
  refine tri_thenK E (tri_addKI E _ 0 _ (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextRI E _ more self p1 1 [2, 3, r] (by simp) (by simp) (by simp) (by simp) (by simp)) fun rn => ?_
  refine tri_ret E _ fun n e _ hn hmore hp1 hw ha5 ha4 hkw hc hr hg2 ha3 ha2 hkg hg h1 ha1 ha0 hkl haw hw' hrs hself hone => ?_
  have hcell : ∀ i < 6, E.w (rs.getD i 0) = cellWord E.heap (E.w 0) i := hrs.2 (by rw [hone]; rfl)
  simp only [List.map_cons, List.map_nil] at h1 hg2 hw hn
  rw [hkl, ha0, ha1, hw', haw, hcell 0 (by omega), hcell 1 (by omega)] at h1
  rw [hkg, ha2, ha3, hcell 2 (by omega), hcell 3 (by omega), hg, maskOf_bit, hcell 2 (by omega), hcell 3 (by omega)] at hg2
  rw [hkw, ha4, ha5, hcell 4 (by omega), hcell 5 (by omega), hc, maskOf_bit, hcell 4 (by omega), hcell 5 (by omega), hw'] at hw
  rw [hself, hmore, maskOf_bit, hp1, hr, hg, maskOf_bit, hcell 2 (by omega), hcell 3 (by omega)] at hn
  refine ⟨E.w r1, E.w r2, h1 (by rw [hone]; rfl), fun h => hg2 (by simpa using h), fun h => ⟨_, hw (by simpa using h)⟩,
    fun h => ⟨E.w rn, ?_⟩⟩
  have := hn (by simpa using h)
  simp only [decide_eq_true_eq] at this
  exact this

end Lane

/-! ## The chain -/

theorem ofNat_shl1 (n : Nat) : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ofNat_small (n : Nat) (h : n < 18446744073709551616) : (BitVec.ofNat 64 n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem eq_entry (heap : Heap) (rec_ i : Nat) : cellWord heap (BitVec.ofNat 64 rec_) i = BitVec.ofNat 64 (entry heap rec_ i) := by
  rw [cellWord_ofNat]; unfold entry word; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem taken_le (gs : List Gate) : taken gs ≤ gs.length := List.length_filter_le ..

theorem segGates_length (heap : Heap) (main rec_ : Nat) :
    (segGates heap main rec_).length = 2 * (entry heap rec_ 3 - entry heap rec_ 2) := by
  simp only [segGates, wordsOf, List.length_map, List.length_range]; omega

/-- **The segments.** A run of the chain over `m` records from cell `rec_`, the first on the register file at `file`: each
holds, on a file of its own. -/
theorem segs_sound (b : SemBook) (heap : Heap) (sponge : Sponge) (hs : Has b segsId segsSrc) (hl : Has b loadsId loadsSrc)
    (hg : Has b gatesId gatesSrc) (hw : Has b wordsId wordsSrc) (Hl : LoadsSound b heap sponge) (Hg : GatesSound b heap sponge)
    (Hw : WordsSound b heap sponge) (main arena : Nat) (hmain : main < 1099511627776) (harena : arena < 1099511627776) :
    ∀ (m rec_ file : Nat) (r : SRec), 0 < m → rec_ + 4 * m < 1099511627776 → 4 ∣ file →
      file + 4 * room heap m rec_ < 1099511627776 → (∀ j < m, SegFits heap main (rec_ + 4 * j)) →
      Ran b heap sponge segsId rec_ (rec_ + 4 * m)
        [BitVec.ofNat 64 main, BitVec.ofNat 64 arena, BitVec.ofNat 64 file] r →
      ∃ files : Nat → Nat, ∀ j < m, SegHolds heap main arena (rec_ + 4 * j) (files j)
  | 0, _, _, _, h, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | m + 1, rec_, file, r, _, hrec, h4, hroom, hfit, R => by
    obtain ⟨-, E, hE1, hE2, -, hcalls, htri⟩ := region_tri b heap sponge segsId "verifier_segments" 1 3 segsProg
      (fun s hm hid => (hs s hm hid).trans segsSrc_eq) r R.derives R.region R.status
    obtain ⟨_, _, _, ⟨⟨r1, r2, C1, C2, C3, C4⟩, hin'⟩, -⟩ := htri _ _ (tri_frame E (tri_segsProg E)
      (fun _ _ => ∀ i < 2 + 3, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) fun _ _ _ _ _ _ h => h) fun hin0 =>
        ⟨fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, hin0⟩
    subst hE1
    have hin : ∀ i < 5, E.w i = ([BitVec.ofNat 64 rec_, BitVec.ofNat 64 (rec_ + 4 * (m + 1)), BitVec.ofNat 64 main,
        BitVec.ofNat 64 arena, BitVec.ofNat 64 file] : List (BitVec 64)).getD i 0#64 := by
      rw [← R.arg0, ← R.arg1]
      have : [r.arg0, r.arg1, BitVec.ofNat 64 main, BitVec.ofNat 64 arena, BitVec.ofNat 64 file] = [r.arg0, r.arg1] ++ r.carry := by
        rw [R.carry]; rfl
      rw [this]; exact hin'
    have w0 := hin 0 (by omega); have w1 := hin 1 (by omega); have w2 := hin 2 (by omega)
    have w3 := hin 3 (by omega); have w4 := hin 4 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at w0 w1 w2 w3 w4
    simp only [w0, w1, w2, w3, w4] at C1 C2 C3 C4
    simp only [eq_entry, ← BitVec.ofNat_add, ofNat_shl1] at C1 C2 C3 C4
    have hf0 := hfit 0 (Nat.succ_pos m)
    rw [Nat.mul_zero, Nat.add_zero] at hf0
    obtain ⟨hlt, hsm, hwd⟩ := hf0
    have s0 := hsm 0 (by omega); have s1 := hsm 1 (by omega); have s2 := hsm 2 (by omega)
    have s3 := hsm 3 (by omega); have s4 := hsm 4 (by omega); have s5 := hsm 5 (by omega)
    have h40 : (2 : Nat) ^ 40 = 1099511627776 := by decide
    have h59 : (2 : Nat) ^ 59 = 576460752303423488 := by decide
    rw [h40] at s0 s1 s2 s3 s4 s5
    rw [h59] at hwd
    have ran : ∀ (k a0 a1 : Nat) (cs : List (BitVec 64)) (ret : BitVec 64),
        CalledR E (BitVec.ofNat 64 k) (BitVec.ofNat 64 a0) (BitVec.ofNat 64 a1) cs ret →
          ∃ r', Ran b E.heap sponge k a0 a1 cs r' ∧ r'.ret = ret := fun k a0 a1 cs ret ⟨f, rep, hmem, hst, hret⟩ =>
      ⟨_, ⟨hcalls _ _ _ _ _ _ hmem, rfl, rfl, rfl, rfl, hst⟩, hret⟩
    simp only [room, segLoads] at hroom
    -- The loads.
    obtain ⟨l, Rl, el⟩ := ran _ _ _ _ _ C1
    obtain ⟨retl, vals⟩ := Hl hl _ _ _ _ _ l (by omega) (by omega) (by omega) (by omega) h4 (by omega) Rl
    rw [el] at retl
    -- The gates.
    have G : GatesHold (F := bin320) (fileAt E.heap file) (segLoads E.heap rec_) (segGates E.heap main rec_) ∧
        (if (BitVec.ofNat 64 (entry E.heap rec_ 2)).toNat < (BitVec.ofNat 64 (entry E.heap rec_ 3)).toNat then r2 else r1) =
          BitVec.ofNat 64 (file + 4 * (segLoads E.heap rec_ + taken (segGates E.heap main rec_))) := by
      rw [ofNat_small _ (by omega), ofNat_small _ (by omega)] at C2 ⊢
      by_cases hc : entry E.heap rec_ 2 < entry E.heap rec_ 3
      · rw [ite_eq_left hc]
        obtain ⟨g, Rg, eg⟩ := ran _ _ _ _ _ (C2 hc)
        have e1 : r1 = BitVec.ofNat 64 (file + 4 * segLoads E.heap rec_) := by rw [retl]; unfold segLoads; congr 1; omega
        rw [e1] at Rg
        obtain ⟨retg, hold⟩ := Hg hg _ _ _ _ g (by omega) (by omega) (by omega) (by unfold segLoads; omega) h4 Rg
        exact ⟨hold, eg ▸ retg⟩
      · rw [ite_eq_right hc]
        have e0 : segGates E.heap main rec_ = [] := List.length_eq_zero_iff.mp (by rw [segGates_length]; omega)
        rw [e0]
        exact ⟨trivial, by rw [retl]; unfold segLoads taken; simp only [List.filter_nil, List.length_nil]; congr 1; omega⟩
    obtain ⟨Ghold, Gret⟩ := G
    -- The word checks.
    have W : ∀ j < entry E.heap rec_ 5 - entry E.heap rec_ 4, word E.heap (2 * main +
        (word E.heap (2 * (main + entry E.heap rec_ 4 + j))).toNat) = word E.heap (2 * (main + entry E.heap rec_ 4 + j) + 1) := by
      intro j hj
      rw [ofNat_small _ (by omega), ofNat_small _ (by omega)] at C3
      obtain ⟨_, cw⟩ := C3 (by omega)
      obtain ⟨w, Rw, -⟩ := ran _ _ _ _ _ cw
      exact Hw hw _ _ _ w (by omega) (by omega) (by omega) (fun i hi => by have := hwd i (by omega); omega) Rw j (by omega)
    have here : SegHolds E.heap main arena rec_ file := ⟨fun j hj => by
      have := vals j (by unfold segLoads at hj; omega)
      unfold fileAt
      exact this, Ghold, W⟩
    -- The records after it.
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ => file, fun j hj => by
        obtain rfl : j = 0 := by omega
        exact here⟩
    · have e4 : BitVec.ofNat 64 rec_ + 4#64 = BitVec.ofNat 64 (rec_ + 4) := (BitVec.ofNat_add ..).symm
      rw [Gret] at C4
      rw [ofNat_small (rec_ + 4 * (m + 1)) (by omega)] at C4
      obtain ⟨_, cs⟩ := C4 (by first | (rw [e4, ofNat_small _ (by omega)]; omega) | (rw [ofNat_small _ (by omega)]; omega))
      obtain ⟨s, Rs, -⟩ := ran _ _ _ _ _ (by first | exact cs | (rw [e4] at cs; exact cs))
      have ht := taken_le (segGates E.heap main rec_)
      rw [segGates_length] at ht
      rw [show rec_ + 4 * (m + 1) = rec_ + 4 + 4 * m by omega] at Rs
      obtain ⟨files, hfiles⟩ := segs_sound b E.heap sponge hs hl hg hw Hl Hg Hw main arena hmain harena m (rec_ + 4) _ s hm
        (by omega) (by omega) (by unfold segLoads; omega)
        (fun j hj => by have := hfit (j + 1) (by omega); rwa [show rec_ + 4 * (j + 1) = rec_ + 4 + 4 * j by omega] at this) Rs
      refine ⟨fun j => if j = 0 then file else files (j - 1), fun j hj => ?_⟩
      by_cases h0 : j = 0
      · subst h0; exact here
      · dsimp only
        rw [ite_eq_right h0]
        have := hfiles (j - 1) (by omega)
        rwa [show rec_ + 4 + 4 * (j - 1) = rec_ + 4 * j by omega] at this

#assert_std_axioms segs_sound

end PanZk.Zkvm.TransparentMachine
