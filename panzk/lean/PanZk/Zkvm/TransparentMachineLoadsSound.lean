-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineReg
import PanZk.Zkvm.TransparentOpeningLeaf

/-! # The loads and the word checks of a segment

`words_sound`: a status-`0` record of the region `wordsSrc` compares, for each cell of its range, the word of the main
block that the cell's first word names with the cell's second word, or with the word of the block that this one names.
`loads_sound`: one of `loadsSrc` has, for each word of its range, the register at its place equal to the value the word
names, and returns the cell after its last register. A lane's facts are `WordsLane` and `LoadsLane`; the chains follow by
induction along the calls. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (extAt)
open PanZk.Zkvm.TransparentReplay (maskOf_bit toNat_small)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_andI tri_addI tri_ltuI tri_shiftI tri_muxI
  tri_addKI tri_notI tri_bit0I maskOf_not tri_neqI tri_orAllI tri_trapI tri_callNextI zip_getD_mem
  getD_mem_of tri_readCells_ids)
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI)
open PanZk.Zkvm.TransparentOpeningLeaf (tri_callNextRI)
open PanZk.Zkvm.TransparentOpeningField (tri_pure_bind)
open Dsig.BinField

set_option autoImplicit false

/-- **`arenaWordsDyn`** from any word address: when the reader is enabled, the heap's words from it. -/
theorem tri_dynI (E : Env) (I : List Nat) (en wa k : Nat) (hen : en ∈ I) (hwa : wa ∈ I) :
    Tri E (fun n _ => Ids I n) (arenaWordsDyn en wa k) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = k ∧
      ((E.w en).getLsbD 0 = true → ∀ j < k, E.w (ws.getD j 0) = word E.heap ((E.w wa).toNat + j)))) := by
  have hmono : ∀ J : List Nat, Mono fun n (_ : Nat) => Ids J n := fun _ _ _ _ _ h _ hI x hx => by
    have := hI x hx; omega
  by_cases hb : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_frame E (tri_arenaWordsDyn E en wa k (E.w wa).toNat none hb (by simp) (E.w wa).isLt (.inl rfl)) _
      (hmono I)) (fun n _ hI => ⟨⟨hI en hen, hI wa hwa⟩, hI⟩) fun ws n _ ⟨⟨hl, hlt, hv⟩, hI⟩ =>
        ⟨fun x hx => (List.mem_append.mp hx).elim (hlt x) (hI x), hl, fun _ => hv⟩
  · unfold arenaWordsDyn
    dsimp only
    refine tri_bind E (tri_conseq E (tri_constI E I 0#64) (fun _ _ h => h) fun _ _ _ h => h.1) fun z => ?_
    refine tri_bind E (tri_conseq E (tri_shiftI E _ wa _ (List.mem_cons_of_mem _ hwa)) (fun _ _ h => h)
      fun _ _ _ h => h.1) fun ca => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells_ids E en ca ((k + 2) / 2)) _ (hmono (ca :: z :: I)))
      (fun n _ hI => ⟨⟨hI en (by simp [hen]), hI ca (by simp)⟩, hI⟩) fun _ _ _ h => h) fun ws => ?_
    refine tri_conseq E (tri_frame E (tri_muxMap E wa (fun i => ws.getD (i + 1) z) (fun i => ws.getD i z) (List.range k)) _
      (hmono I)) (fun n _ ⟨⟨_, hws⟩, hI⟩ => ⟨⟨hI wa (by simp [hwa]), fun i _ => ?_⟩, fun x hx => hI x (by simp [hx])⟩)
      fun rs n _ ⟨⟨hl, hrs, _⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (hrs x) (hI x), by simp [hl],
        fun h => absurd h hb⟩
    have hz : ∀ x ∈ z :: ws, x < n := fun x hx => (List.mem_cons.mp hx).elim (fun e => hI x (by simp [e])) (hws x)
    exact ⟨hz _ (getD_mem_of (by simp) fun x hx => by simp [hx]), hz _ (getD_mem_of (by simp) fun x hx => by simp [hx])⟩

/-! ## Address words -/

theorem srl62_bit (x : BitVec 64) : ((PanZk.Zkvm.WordCompile.ShiftOp.srl 62).eval x).getLsbD 0 = x.getLsbD 62 := by
  show (x >>> 62).getLsbD 0 = _
  rw [BitVec.getLsbD_ushiftRight]

theorem toNat_lo (x : BitVec 64) : (x &&& 0xFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 48 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 48

/-- The address in the block from word `main` that the low `48` bits of `x` name, as a number. -/
theorem toNat_addr (main : Nat) (x : BitVec 64) (hm : main < 2 ^ 60) :
    (BitVec.ofNat 64 main + (x &&& 0xFFFFFFFFFFFF#64)).toNat = main + x.toNat % 2 ^ 48 := by
  rw [BitVec.toNat_add, toNat_lo, toNat_small main (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The next lane's cell, and whether there is one. -/
theorem next_cell (p n : Nat) (hp : p < n) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) ∧
      ((BitVec.ofNat 64 p + 1#64).toNat < (BitVec.ofNat 64 n).toNat ↔ p + 1 < n) := by
  have e : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := (BitVec.ofNat_add ..).symm
  exact ⟨e, by rw [e, toNat_small _ (by omega), toNat_small _ (by omega)]⟩

/-! ## The word checks -/

def wordsProg : SP Nat := do
  let one ← SP.const 1#64
  let self ← SP.const (BitVec.ofNat 64 wordsId)
  let p ← SP.arg0; let n ← SP.arg1
  let main ← SP.carryIn 0
  let lo ← SP.const 0xFFFFFFFFFFFF#64
  let (t, w) ← SP.consRead one p
  let v ← arenaWordsDyn one (← SP.add main (← SP.and t lo)) 1
  let same ← SP.bit0 (← SP.shr t 62)
  let u ← arenaWordsDyn same (← SP.add main (← SP.and w lo)) 1
  let want ← SP.mux same (u.getD 0 0) w
  SP.trapIf (← neqWords v [want])
  let p1 ← SP.addK p 1#64
  let more ← SP.ltu p1 n
  let _ ← SP.callNext more self p1 n [main]
  pure one

theorem wordsSrc_eq : wordsSrc = SP.regionC wordsId "verifier_words" 1 1 wordsProg := rfl

/-- What a lane of `wordsSrc` establishes, its cell `E.w 0`, the range's end `E.w 1` and the block's word address `E.w 2`. -/
def WordsLane (E : Env) : Prop :=
  let t := (E.heap (E.w 0)).1
  let w := (E.heap (E.w 0)).2
  word E.heap (E.w 2 + (t &&& 0xFFFFFFFFFFFF#64)).toNat =
    (if t.getLsbD 62 then word E.heap (E.w 2 + (w &&& 0xFFFFFFFFFFFF#64)).toNat else w) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 wordsId) (E.w 0 + 1#64) (E.w 1) [E.w 2])

theorem tri_wordsProg (E : Env) :
    Tri E (fun n _ => Ids (List.range 3) n) wordsProg (fun _ _ _ => WordsLane E) := by
  unfold wordsProg
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_thenK E (tri_constI E _ _) fun lo => ?_
  refine tri_thenK E (tri_consReadI E _ one 0 (by simp) (by simp)) fun r => ?_
  rcases r with ⟨t, w⟩
  dsimp only
  refine tri_thenK E (tri_andI E _ t lo (by simp) (by simp)) fun tl => ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) tl (by simp) (by simp)) fun a => ?_
  refine tri_thenK E (tri_dynI E _ one a 1 (by simp) (by simp)) fun v => ?_
  refine tri_thenK E (tri_shiftI E _ t _ (by simp)) fun s => ?_
  refine tri_thenK E (tri_bit0I E _ s (by simp)) fun same => ?_
  refine tri_thenK E (tri_andI E _ w lo (by simp) (by simp)) fun wl => ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) wl (by simp) (by simp)) fun a' => ?_
  refine tri_thenK E (tri_dynI E _ same a' 1 (by simp) (by simp)) fun u => ?_
  refine tri_thenK E (tri_muxI E _ same (u.getD 0 0) w (by simp) (getD_mem_of (by simp) fun x hx => by simp [hx])
    (by simp)) fun want => ?_
  refine tri_thenK E (tri_neqI E _ v [want] fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp only [List.mem_singleton] at hx; subst hx; simp) fun bad => ?_
  refine tri_thenK E (tri_trapI E _ bad (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextI E _ more self p1 1 [2 + 0] (by simp) (by simp) (by simp) (by simp) (by simp))
    fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  intro h_call h_more h_p1 h_trap h_bad h_want ⟨h_ul, h_u⟩ h_a' h_wl h_same h_s ⟨h_vl, h_v⟩ h_a h_tl h_r h_lo h_self h_one
  simp only [show (2 : Nat) + 0 = 2 from rfl] at h_call h_a h_a'
  have hb : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  obtain ⟨ht, hw⟩ := h_r hb
  have hs : (E.w same).getLsbD 0 = (E.heap (E.w 0)).1.getLsbD 62 := by rw [h_same, maskOf_bit, h_s, srl62_bit, ht]
  refine ⟨?_, fun hlt => ?_⟩
  · have := h_bad h_trap _ (zip_getD_mem v [want] 0 (by omega) (by simp))
    rw [h_v hb 0 (by omega), h_a, h_tl, h_lo, ht, Nat.add_zero] at this
    refine this.trans ?_
    show E.w want = _
    rw [h_want, hs]
    split
    · rw [h_u (by rw [hs]; assumption) 0 (by omega), h_a', h_wl, h_lo, hw, Nat.add_zero]
    · exact hw
  · have := h_call (by rw [h_more, h_p1, maskOf_bit]; simpa using hlt)
    rwa [h_self, h_p1] at this

attribute [local irreducible] SP.regionC in
/-- **The word checks hold**, in every book, over every heap and sponge. -/
theorem words_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : WordsSound b heap sponge := by
  intro hhas p n main r hpn hn hmain hran
  dsimp only
  have key := region_ind b heap sponge wordsId "verifier_words" 1 1 wordsProg
    (fun src hs hid => (hhas src hs hid).trans wordsSrc_eq)
    (fun r => ∀ p, p < n → r.arg0 = BitVec.ofNat 64 p → r.arg1 = BitVec.ofNat 64 n → r.carry = [BitVec.ofNat 64 main] →
      ∀ j < n - p, word heap (main + (word heap (2 * (p + j))).toNat % 2 ^ 48) =
        if (word heap (2 * (p + j))).getLsbD 62 then word heap (main + (word heap (2 * (p + j) + 1)).toNat % 2 ^ 48)
        else word heap (2 * (p + j) + 1)) ?_
  · exact key r hran.derives hran.region hran.status p hpn hran.arg0 hran.arg1 hran.carry
  intro r _ _ _ E hE1 _ _ _ hIH htri p hpn ha0 ha1 hc
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri _ _
    (tri_frame E (tri_wordsProg E) (fun _ _ => ∀ i < 2 + 1, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64)
      fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 p := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  have h2 : E.w 2 = BitVec.ofNat 64 main := by rw [hin 2 (by omega), hc]; rfl
  obtain ⟨hw, hcall⟩ := hlane
  rw [h0, h1, h2] at hcall
  rw [h0, h2, hE1, (heap_word _ _).1, (heap_word _ _).2, toNat_addr _ _ hmain, toNat_addr _ _ hmain] at hw
  intro j hj
  cases j with
  | zero => exact hw
  | succ j =>
    obtain ⟨e, hiff⟩ := next_cell p n hpn hn
    obtain ⟨f, rep, hmem, hst⟩ := hcall (hiff.mpr (by omega))
    have := hIH _ _ _ _ _ _ hmem rfl hst (p + 1) (by omega) e rfl rfl j (by omega)
    rwa [show p + 1 + j = p + (j + 1) by omega] at this

/-! ## The loads -/

def loadsProg : SP Nat := do
  let one ← SP.const 1#64; let two ← SP.const 2#64
  let self ← SP.const (BitVec.ofNat 64 loadsId)
  let p ← SP.arg0; let n ← SP.arg1
  let main ← SP.carryIn 0; let pr ← SP.carryIn 1
  let lo ← SP.const 0xFFFFFFFFFFFF#64
  let (x, y) ← SP.consRead one p
  let mut r := pr
  let mut bads : List Nat := []
  for w in [x, y] do
    let more ← SP.not (← SP.bit0 (← SP.shr w 62))
    let ws ← arenaWordsDyn one (← SP.add main (← SP.and w lo)) 3
    let w1 ← SP.and more (ws.getD 1 0)
    let w2 ← SP.and more (ws.getD 2 0)
    bads := bads ++ [← neqWords [ws.getD 0 0, w1, w2] (← readReg one r)]
    r ← SP.add r two
  SP.trapIf (← orAll bads)
  let p1 ← SP.addK p 1#64
  let more ← SP.ltu p1 n
  let ret ← SP.callNext more self p1 n [main, r]
  SP.mux more ret r

theorem loadsSrc_eq : loadsSrc = SP.regionC loadsId "verifier_loads" 1 2 loadsProg := rfl

/-- The register at the cell `r` has the three words that the load's word `w` names: those from its address, or with bit `62`
the first of them and two zeros. -/
def Loaded (heap : Heap) (main w r : BitVec 64) : Prop :=
  ∀ t, r = BitVec.ofNat 64 t → 2 ∣ t → t < 2 ^ 60 →
    let a := (main + (w &&& 0xFFFFFFFFFFFF#64)).toNat
    word heap (2 * t) = word heap a ∧
      ∀ j < 2, word heap (2 * t + (j + 1)) = if w.getLsbD 62 then 0#64 else word heap (a + (j + 1))

/-- What a lane of `loadsSrc` establishes, its cell `E.w 0`, the range's end `E.w 1`, the block's word address `E.w 2` and the
cell of its first register `E.w 3`; `ret` is what it returns. -/
def LoadsLane (E : Env) (ret : BitVec 64) : Prop :=
  Loaded E.heap (E.w 2) (E.heap (E.w 0)).1 (E.w 3) ∧
  Loaded E.heap (E.w 2) (E.heap (E.w 0)).2 (E.w 3 + 2#64) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → ∃ f rep, (Query.call (BitVec.ofNat 64 loadsId) (E.w 0 + 1#64) (E.w 1) f
    [E.w 2, E.w 3 + 2#64 + 2#64], rep) ∈ E.log ∧ rep.getD 2 0#64 = 0#64 ∧ ret = rep.getD 0 0#64) ∧
  (¬(E.w 0 + 1#64).toNat < (E.w 1).toNat → ret = E.w 3 + 2#64 + 2#64)

/-- One load, from the facts of its operations. -/
theorem loaded_of (heap : Heap) (w : Nat → BitVec 64) (main x s c m l a lo w1 w2 b r : Nat) (ws rs : List Nat)
    (hlo : w lo = 0xFFFFFFFFFFFF#64) (hs : w s = (PanZk.Zkvm.WordCompile.ShiftOp.srl 62).eval (w x))
    (hc : w c = maskOf ((w s).getLsbD 0)) (hm : w m = ~~~w c) (hl : w l = w x &&& w lo) (ha : w a = w main + w l)
    (hws : ∀ j < 3, w (ws.getD j 0) = word heap ((w a).toNat + j))
    (h1 : w w1 = w m &&& w (ws.getD 1 0)) (h2 : w w2 = w m &&& w (ws.getD 2 0)) (hrl : rs.length = 3)
    (hrs : ∀ t, w r = BitVec.ofNat 64 t → 2 ∣ t → t < 2 ^ 60 → ∀ j < 3, w (rs.getD j 0) = word heap (2 * t + j))
    (hb : (w b).getLsbD 0 = false)
    (hne : (w b).getLsbD 0 = false → ∀ p ∈ [ws.getD 0 0, w1, w2].zip rs, w p.1 = w p.2) :
    Loaded heap (w main) (w x) (w r) := by
  intro t ht hd hlt
  have key := fun j (hj : j < 3) => hne hb _ (zip_getD_mem [ws.getD 0 0, w1, w2] rs j hj (by omega))
  have k0 : w (ws.getD 0 0) = w (rs.getD 0 0) := key 0 (by omega)
  have k1 : w w1 = w (rs.getD 1 0) := key 1 (by omega)
  have k2 : w w2 = w (rs.getD 2 0) := key 2 (by omega)
  have hmv : w m = maskOf (!(w x).getLsbD 62) := by rw [hm, hc, maskOf_not, hs, srl62_bit]
  rw [hws 0 (by omega), hrs t ht hd hlt 0 (by omega), ha, hl, hlo] at k0
  rw [h1, hmv, TransparentReplay.maskOf_and, hws 1 (by omega), hrs t ht hd hlt 1 (by omega), ha, hl, hlo] at k1
  rw [h2, hmv, TransparentReplay.maskOf_and, hws 2 (by omega), hrs t ht hd hlt 2 (by omega), ha, hl, hlo] at k2
  refine ⟨k0.symm, fun j hj => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [← k1]; cases (w x).getLsbD 62 <;> rfl
  · rw [← k2]; cases (w x).getLsbD 62 <;> rfl

theorem tri_loadsProg (E : Env) :
    Tri E (fun n _ => Ids (List.range 4) n) loadsProg (fun a _ _ => LoadsLane E (E.w a)) := by
  unfold loadsProg
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.nil_append, List.cons_append]
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 2#64) fun two => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_thenK E (tri_constI E _ _) fun lo => ?_
  refine tri_thenK E (tri_consReadI E _ one 0 (by simp) (by simp)) fun xy => ?_
  rcases xy with ⟨x, y⟩
  dsimp only
  refine tri_thenK E (tri_shiftI E _ x _ (by simp)) fun s => ?_
  refine tri_thenK E (tri_bit0I E _ s (by simp)) fun c => ?_
  refine tri_thenK E (tri_notI E _ c (by simp)) fun m => ?_
  refine tri_thenK E (tri_andI E _ x lo (by simp) (by simp)) fun l => ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) l (by simp) (by simp)) fun a => ?_
  refine tri_thenK E (tri_dynI E _ one a 3 (by simp) (by simp)) fun ws => ?_
  refine tri_thenK E (tri_andI E _ m (ws.getD 1 0) (by simp) (getD_mem_of (by simp) fun x hx => by simp [hx]))
    fun u => ?_
  refine tri_thenK E (tri_andI E _ m (ws.getD 2 0) (by simp) (getD_mem_of (by simp) fun x hx => by simp [hx]))
    fun v => ?_
  refine tri_thenK E (tri_readReg E _ one (2 + 1) (by simp) (by simp)) fun rs => ?_
  refine tri_thenK E (tri_neqI E _ [ws.getD 0 0, u, v] rs fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact getD_mem_of (by simp) fun x hx => by simp [hx]
    · simp
    · simp
    · simp [hx]) fun bad => ?_
  refine tri_thenK E (tri_addI E _ (2 + 1) two (by simp) (by simp)) fun r1 => ?_
  refine tri_thenK E (tri_shiftI E _ y _ (by simp)) fun s' => ?_
  refine tri_thenK E (tri_bit0I E _ s' (by simp)) fun c' => ?_
  refine tri_thenK E (tri_notI E _ c' (by simp)) fun m' => ?_
  refine tri_thenK E (tri_andI E _ y lo (by simp) (by simp)) fun l' => ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) l' (by simp) (by simp)) fun a' => ?_
  refine tri_thenK E (tri_dynI E _ one a' 3 (by simp) (by simp)) fun ws' => ?_
  refine tri_thenK E (tri_andI E _ m' (ws'.getD 1 0) (by simp) (getD_mem_of (by simp) fun x hx => by simp [hx]))
    fun u' => ?_
  refine tri_thenK E (tri_andI E _ m' (ws'.getD 2 0) (by simp) (getD_mem_of (by simp) fun x hx => by simp [hx]))
    fun v' => ?_
  refine tri_thenK E (tri_readReg E _ one r1 (by simp) (by simp)) fun rs' => ?_
  refine tri_thenK E (tri_neqI E _ [ws'.getD 0 0, u', v'] rs' fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact getD_mem_of (by simp) fun x hx => by simp [hx]
    · simp
    · simp
    · simp [hx]) fun bad' => ?_
  refine tri_thenK E (tri_addI E _ r1 two (by simp) (by simp)) fun r2 => ?_
  refine tri_thenK E (tri_orAllI E _ [bad, bad'] (by simp)) fun bads => ?_
  refine tri_thenK E (tri_trapI E _ bads (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextRI E _ more self p1 1 [2 + 0, r2] (by simp) (by simp) (by simp) (by simp)
    (by simp)) fun ret => ?_
  refine tri_conseq E (tri_muxI E _ more ret r2 (by simp) (by simp) (by simp)) (fun _ _ h => h) fun out _ _ ⟨_, h_out⟩ => ?_
  intro h_call h_more h_p1 h_trap h_bads
    h_r2 h_bad' ⟨h_rl', h_rs'⟩ h_v' h_u' ⟨_, h_ws'⟩ h_a' h_l' h_m' h_c' h_s'
    h_r1 h_bad ⟨h_rl, h_rs⟩ h_v h_u ⟨_, h_ws⟩ h_a h_l h_m h_c h_s h_xy h_lo h_self h_two h_one
  simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl] at h_call h_a h_a' h_r1 h_rs
  have hb : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  obtain ⟨hx, hy⟩ := h_xy hb
  have hz := h_bads h_trap
  have e1 : E.w r1 = E.w 3 + 2#64 := by rw [h_r1, h_two]
  have e2 : E.w r2 = E.w 3 + 2#64 + 2#64 := by rw [h_r2, e1, h_two]
  have hm : (E.w more).getLsbD 0 = decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) := by rw [h_more, h_p1, maskOf_bit]
  refine ⟨?_, ?_, fun hlt => ?_, fun hlt => ?_⟩
  · rw [← hx]
    exact loaded_of E.heap E.w 2 x s c m l a lo u v bad 3 ws rs h_lo h_s h_c h_m h_l h_a (h_ws hb) h_u h_v h_rl (h_rs hb)
      (hz bad (by simp)) h_bad
  · rw [← hy, ← e1]
    exact loaded_of E.heap E.w 2 y s' c' m' l' a' lo u' v' bad' r1 ws' rs' h_lo h_s' h_c' h_m' h_l' h_a' (h_ws' hb) h_u'
      h_v' h_rl' (h_rs' hb) (hz bad' (by simp)) h_bad'
  · have hm' : (E.w more).getLsbD 0 = true := by rw [hm]; exact decide_eq_true hlt
    obtain ⟨fu, rep, hmem, hst, hret⟩ := h_call hm'
    rw [h_self, h_p1, List.map_cons, List.map_cons, List.map_nil, e2] at hmem
    exact ⟨fu, rep, hmem, hst, by rw [h_out, hm']; exact hret.symm⟩
  · rw [h_out, hm, decide_eq_false hlt, e2]; rfl

theorem valueAt_words (heap : Heap) (t : Nat) :
    valueAt heap t = bin192.ofLimbs [(word heap t).toNat, (word heap (t + 1)).toNat, (word heap (t + 2)).toNat] := rfl

/-- A load gives its register the value `loadVal`. -/
theorem loaded_value (heap : Heap) (main t : Nat) (w : BitVec 64) (hm : main < 2 ^ 60) (h2 : 2 ∣ t) (ht : t < 2 ^ 60)
    (h : Loaded heap (BitVec.ofNat 64 main) w (BitVec.ofNat 64 t)) : valueAt heap (2 * t) = loadVal heap main w := by
  obtain ⟨h0, hv⟩ := h t rfl h2 ht
  have v1 := hv 0 (by omega)
  have v2 := hv 1 (by omega)
  rw [toNat_addr _ _ hm] at h0 v1 v2
  rw [valueAt_words, h0, v1, v2]
  unfold loadVal
  cases w.getLsbD 62 <;> rfl

attribute [local irreducible] SP.regionC in
/-- **The loads give the registers their values**, in every book, over every heap and sponge. -/
theorem loads_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : LoadsSound b heap sponge := by
  intro hhas p n main pr r hpn hn hmain h2 hpr hran
  have key := region_ind b heap sponge loadsId "verifier_loads" 1 2 loadsProg
    (fun src hs hid => (hhas src hs hid).trans loadsSrc_eq)
    (fun r => ∀ p pr, p < n → 2 ∣ pr → pr + 4 * (n - p) < 2 ^ 60 →
      r.arg0 = BitVec.ofNat 64 p → r.arg1 = BitVec.ofNat 64 n → r.carry = [BitVec.ofNat 64 main, BitVec.ofNat 64 pr] →
      r.ret = BitVec.ofNat 64 (pr + 4 * (n - p)) ∧
        ∀ j < 2 * (n - p), valueAt heap (2 * pr + 4 * j) = loadVal heap main (word heap (2 * p + j))) ?_
  · exact key r hran.derives hran.region hran.status p pr hpn h2 hpr hran.arg0 hran.arg1 hran.carry
  intro r _ _ _ E hE1 _ _ _ hIH htri p pr hpn h2 hpr ha0 ha1 hc
  obtain ⟨_, _, _, ⟨hlane, hin⟩, hret⟩ := htri _ _
    (tri_frame E (tri_loadsProg E) (fun _ _ => ∀ i < 2 + 2, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64)
      fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have w0 : E.w 0 = BitVec.ofNat 64 p := (hin 0 (by omega)).trans ha0
  have w1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  have w2 : E.w 2 = BitVec.ofNat 64 main := by rw [hin 2 (by omega), hc]; rfl
  have w3 : E.w 3 = BitVec.ofNat 64 pr := by rw [hin 3 (by omega), hc]; rfl
  obtain ⟨l0, l1, hcall, hlast⟩ := hlane
  have e2 : BitVec.ofNat 64 pr + 2#64 = BitVec.ofNat 64 (pr + 2) := (BitVec.ofNat_add ..).symm
  have e4 : BitVec.ofNat 64 (pr + 2) + 2#64 = BitVec.ofNat 64 (pr + 4) := (BitVec.ofNat_add ..).symm
  rw [hret, w0, w1, w3, e2, e4] at hlast hcall
  rw [w2] at hcall
  rw [hE1, w0, w2, w3, (heap_word _ _).1] at l0
  rw [hE1, w0, w2, w3, (heap_word _ _).2, e2] at l1
  have v0 := loaded_value heap main pr _ hmain h2 (by omega) l0
  have v1 := loaded_value heap main (pr + 2) _ hmain (by omega) (by omega) l1
  obtain ⟨e, hiff⟩ := next_cell p n hpn hn
  have rest : r.ret = BitVec.ofNat 64 (pr + 4 * (n - p)) ∧ ∀ j < 2 * (n - (p + 1)),
      valueAt heap (2 * (pr + 4) + 4 * j) = loadVal heap main (word heap (2 * (p + 1) + j)) := by
    by_cases hlt : p + 1 < n
    · obtain ⟨f, rep, hmem, hst, hr⟩ := hcall (hiff.mpr hlt)
      obtain ⟨g1, g2⟩ := hIH _ _ _ _ _ _ hmem rfl hst (p + 1) (pr + 4) hlt (by omega) (by omega) e rfl rfl
      exact ⟨by rw [hr, show pr + 4 * (n - p) = pr + 4 + 4 * (n - (p + 1)) by omega]; exact g1, g2⟩
    · exact ⟨by rw [hlast fun h => hlt (hiff.mp h), show n - p = 1 by omega], fun j hj => absurd hj (by omega)⟩
  refine ⟨rest.1, fun j hj => ?_⟩
  match j, hj with
  | 0, _ => exact v0
  | 1, _ => exact v1
  | j + 2, hj =>
    have := rest.2 j (by omega)
    rwa [show 2 * (pr + 4) + 4 * j = 2 * pr + 4 * (j + 2) by omega,
      show 2 * (p + 1) + j = 2 * p + (j + 2) by omega] at this

#assert_std_axioms tri_dynI tri_wordsProg words_sound tri_loadsProg loads_sound

end PanZk.Zkvm.TransparentMachine
