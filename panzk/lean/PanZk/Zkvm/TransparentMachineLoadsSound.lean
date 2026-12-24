-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineReg

/-! # The loads and the word checks of a segment

`words_sound`: a status-`0` record of the region `wordsSrc` compares, for each cell of its range, the word of the main
block that the cell's first word names with the cell's second word. `loads_sound`: one of `loadsSrc` has, for each word of
its range, the register at its place equal to the value at the address the word names, and returns the cell after its last
register. A lane's facts are `WordsLane` and `LoadsLane`; the chains follow by induction along the calls. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (extAt)
open PanZk.Zkvm.TransparentReplay (maskOf_bit toNat_small)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_op1 tri_thenK tri_constI tri_andI tri_addI tri_ltuI tri_shiftI tri_muxI
  tri_addKI tri_neqI tri_orAllI tri_trapI tri_callNextI zip_getD_mem
  getD_mem_of tri_readCells_ids)
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI)
open PanZk.Zkvm.TransparentOpeningField (tri_pure_bind)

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

/-! ## The word checks -/

def wordsProg : SP Nat := do
  let one ← SP.const 1#64
  let self ← SP.const (BitVec.ofNat 64 wordsId)
  let p ← SP.arg0; let n ← SP.arg1
  let main ← SP.carryIn 0
  let (t, w) ← SP.consRead one p
  let v ← arenaWordsDyn one (← SP.add main t) 1
  SP.trapIf (← neqWords v [w])
  let p1 ← SP.addK p 1#64
  let more ← SP.ltu p1 n
  let _ ← SP.callNext more self p1 n [main]
  pure one

theorem wordsSrc_eq : wordsSrc = SP.regionC wordsId "verifier_words" 1 1 wordsProg := rfl

/-- What a lane of `wordsSrc` establishes, its cell `E.w 0`, the range's end `E.w 1` and the block's word address `E.w 2`. -/
def WordsLane (E : Env) : Prop :=
  word E.heap (E.w 2 + (E.heap (E.w 0)).1).toNat = (E.heap (E.w 0)).2 ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 wordsId) (E.w 0 + 1#64) (E.w 1) [E.w 2])

theorem tri_wordsProg (E : Env) :
    Tri E (fun n _ => Ids (List.range 3) n) wordsProg (fun _ _ _ => WordsLane E) := by
  unfold wordsProg
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_thenK E (tri_consReadI E _ one 0 (by simp) (by simp)) fun r => ?_
  rcases r with ⟨t, w⟩
  dsimp only
  refine tri_thenK E (tri_addI E _ (2 + 0) t (by simp) (by simp)) fun a => ?_
  refine tri_thenK E (tri_dynI E _ one a 1 (by simp) (by simp)) fun v => ?_
  refine tri_thenK E (tri_neqI E _ v [w] fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp only [List.mem_singleton] at hx; subst hx; simp) fun bad => ?_
  refine tri_thenK E (tri_trapI E _ bad (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextI E _ more self p1 1 [2 + 0] (by simp) (by simp) (by simp) (by simp) (by simp))
    fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  intro h_call h_more h_p1 h_trap h_bad ⟨h_vl, h_v⟩ h_a h_r h_self h_one
  have hb : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  simp only [show (2 : Nat) + 0 = 2 from rfl] at h_call h_a
  refine ⟨?_, fun hlt => ?_⟩
  · have := h_bad h_trap _ (zip_getD_mem v [w] 0 (by omega) (by simp))
    rw [h_v hb 0 (by omega), h_a, (h_r hb).1, Nat.add_zero] at this
    exact this.trans (h_r hb).2
  · have := h_call (by rw [h_more, h_p1, maskOf_bit]; simpa using hlt)
    rwa [h_self, h_p1] at this

/-- The sum of two addresses below a bound, as a number. -/
theorem toNat_addr (a : Nat) (x : BitVec 64) (B : Nat) (ha : a < B) (hx : x.toNat < B) (hB : 2 * B ≤ 2 ^ 64) :
    (BitVec.ofNat 64 a + x).toNat = a + x.toNat := by
  rw [BitVec.toNat_add, toNat_small a (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The next lane's cell, and whether there is one. -/
theorem next_cell (p n : Nat) (hp : p < n) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) ∧
      ((BitVec.ofNat 64 p + 1#64).toNat < (BitVec.ofNat 64 n).toNat ↔ p + 1 < n) := by
  have e : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := (BitVec.ofNat_add ..).symm
  exact ⟨e, by rw [e, toNat_small _ (by omega), toNat_small _ (by omega)]⟩

attribute [local irreducible] SP.regionC in
/-- **The word checks hold**, in every book, over every heap and sponge. -/
theorem words_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : WordsSound b heap sponge := by
  intro hhas p n main r hpn hn hmain hsmall hran
  have key := region_ind b heap sponge wordsId "verifier_words" 1 1 wordsProg
    (fun src hs hid => (hhas src hs hid).trans wordsSrc_eq)
    (fun r => ∀ p, p < n → (∀ j < n - p, (word heap (2 * (p + j))).toNat < 2 ^ 60) →
      r.arg0 = BitVec.ofNat 64 p → r.arg1 = BitVec.ofNat 64 n → r.carry = [BitVec.ofNat 64 main] →
      ∀ j < n - p, word heap (main + (word heap (2 * (p + j))).toNat) = word heap (2 * (p + j) + 1)) ?_
  · exact key r hran.derives hran.region hran.status p hpn hsmall hran.arg0 hran.arg1 hran.carry
  intro r _ _ _ E hE1 _ _ _ hIH htri p hpn hsmall ha0 ha1 hc
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri _ _
    (tri_frame E (tri_wordsProg E) (fun _ _ => ∀ i < 2 + 1, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64)
      fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 p := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  have h2 : E.w 2 = BitVec.ofNat 64 main := by rw [hin 2 (by omega), hc]; rfl
  obtain ⟨hw, hcall⟩ := hlane
  rw [h0, h1, h2] at hcall
  rw [h0, h2, hE1, (heap_word _ _).1, (heap_word _ _).2] at hw
  intro j hj
  cases j with
  | zero =>
    rw [toNat_addr main _ (2 ^ 60) hmain (by simpa using hsmall 0 hj) (by omega)] at hw
    exact hw
  | succ j =>
    obtain ⟨e, hiff⟩ := next_cell p n hpn hn
    obtain ⟨f, rep, hmem, hst⟩ := hcall (hiff.mpr (by omega))
    have := hIH _ _ _ _ _ _ hmem rfl hst (p + 1) (by omega)
      (fun j hj => by rw [show p + 1 + j = p + (j + 1) by omega]; exact hsmall (j + 1) (by omega)) e rfl rfl j (by omega)
    rwa [show p + 1 + j = p + (j + 1) by omega] at this

/-! ## The loads -/

/-- An enabled call to the next lane is a logged call with status `0`, and the call's value is what it returns. -/
theorem tri_callNextR (E : Env) (I : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I) (h0 : a0 ∈ I)
    (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.callNext c k a0 a1 cs) (fun a n _ => Ids (a :: I) n ∧ ((E.w c).getLsbD 0 = true →
      ∃ f rep, (Query.call (E.w k) (E.w a0) (E.w a1) f (cs.map E.w), rep) ∈ E.log ∧ rep.getD 2 0#64 = 0#64 ∧
        E.w a = rep.getD 0 0#64)) :=
  tri_op1 E (.call c k a0 a1 cs true) rfl rfl rfl I _ fun _ _ hI h =>
    h (hI c hc) (hI k hk) (hI a0 h0) (hI a1 h1) fun x hx => hI x (hcs x hx)

def loadsProg : SP Nat := do
  let one ← SP.const 1#64; let four ← SP.const 4#64
  let self ← SP.const (BitVec.ofNat 64 loadsId)
  let p ← SP.arg0; let n ← SP.arg1
  let main ← SP.carryIn 0; let arena ← SP.carryIn 1; let pr ← SP.carryIn 2
  let lo ← SP.const 0xFFFFFFFFFFFF#64
  let (x, y) ← SP.consRead one p
  let mut r := pr
  let mut bads : List Nat := []
  for w in [x, y] do
    let from_ ← SP.mux (← SP.shr w 62) arena main
    let ws ← arenaWordsDyn one (← SP.add from_ (← SP.and w lo)) 5
    bads := bads ++ [← neqWords ws (← readReg one r)]
    r ← SP.add r four
  SP.trapIf (← orAll bads)
  let p1 ← SP.addK p 1#64
  let more ← SP.ltu p1 n
  let ret ← SP.callNext more self p1 n [main, arena, r]
  SP.mux more ret r

theorem loadsSrc_eq : loadsSrc = SP.regionC loadsId "verifier_loads" 1 3 loadsProg := rfl

/-- The register at the cell `r` has the five words at the address that the load's word `w` names. -/
def Loaded (heap : Heap) (main arena w r : BitVec 64) : Prop :=
  ∀ t, r = BitVec.ofNat 64 t → 4 ∣ t → t < 2 ^ 60 → ∀ j < 5,
    word heap (((if w.getLsbD 62 then arena else main) + (w &&& 0xFFFFFFFFFFFF#64)).toNat + j) = word heap (2 * t + j)

/-- What a lane of `loadsSrc` establishes, its cell `E.w 0`, the range's end `E.w 1`, the word addresses `E.w 2`, `E.w 3`
and the cell of its first register `E.w 4`; `ret` is what it returns. -/
def LoadsLane (E : Env) (ret : BitVec 64) : Prop :=
  Loaded E.heap (E.w 2) (E.w 3) (E.heap (E.w 0)).1 (E.w 4) ∧
  Loaded E.heap (E.w 2) (E.w 3) (E.heap (E.w 0)).2 (E.w 4 + 4#64) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → ∃ f rep, (Query.call (BitVec.ofNat 64 loadsId) (E.w 0 + 1#64) (E.w 1) f
    [E.w 2, E.w 3, E.w 4 + 4#64 + 4#64], rep) ∈ E.log ∧ rep.getD 2 0#64 = 0#64 ∧ ret = rep.getD 0 0#64) ∧
  (¬(E.w 0 + 1#64).toNat < (E.w 1).toNat → ret = E.w 4 + 4#64 + 4#64)

theorem srl62_bit (x : BitVec 64) : ((PanZk.Zkvm.WordCompile.ShiftOp.srl 62).eval x).getLsbD 0 = x.getLsbD 62 := by
  show (x >>> 62).getLsbD 0 = _
  rw [BitVec.getLsbD_ushiftRight]

/-- One load, from the facts of its operations. -/
theorem loaded_of (heap : Heap) (w : Nat → BitVec 64) (main arena x s f l a lo b r : Nat) (ws rs : List Nat)
    (hlo : w lo = 0xFFFFFFFFFFFF#64) (hs : w s = (PanZk.Zkvm.WordCompile.ShiftOp.srl 62).eval (w x))
    (hf : w f = if (w s).getLsbD 0 then w arena else w main) (hl : w l = w x &&& w lo) (ha : w a = w f + w l)
    (hwl : ws.length = 5) (hws : ∀ j < 5, w (ws.getD j 0) = word heap ((w a).toNat + j)) (hrl : rs.length = 5)
    (hrs : ∀ t, w r = BitVec.ofNat 64 t → 4 ∣ t → t < 2 ^ 60 → ∀ j < 5, w (rs.getD j 0) = word heap (2 * t + j))
    (hb : (w b).getLsbD 0 = false) (hne : (w b).getLsbD 0 = false → ∀ p ∈ ws.zip rs, w p.1 = w p.2) :
    Loaded heap (w main) (w arena) (w x) (w r) := by
  intro t ht h4 hlt j hj
  have := hne hb _ (zip_getD_mem ws rs j (by omega) (by omega))
  rw [hws j hj, hrs t ht h4 hlt j hj, ha, hf, hl, hs, srl62_bit, hlo] at this
  exact this

theorem tri_loadsProg (E : Env) :
    Tri E (fun n _ => Ids (List.range 5) n) loadsProg (fun a _ _ => LoadsLane E (E.w a)) := by
  unfold loadsProg
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, List.nil_append, List.cons_append]
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 4#64) fun four => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_thenK E (tri_constI E _ _) fun lo => ?_
  refine tri_thenK E (tri_consReadI E _ one 0 (by simp) (by simp)) fun xy => ?_
  rcases xy with ⟨x, y⟩
  dsimp only
  refine tri_thenK E (tri_shiftI E _ x _ (by simp)) fun s => ?_
  refine tri_thenK E (tri_muxI E _ s (2 + 1) (2 + 0) (by simp) (by simp) (by simp)) fun f => ?_
  refine tri_thenK E (tri_andI E _ x lo (by simp) (by simp)) fun l => ?_
  refine tri_thenK E (tri_addI E _ f l (by simp) (by simp)) fun a => ?_
  refine tri_thenK E (tri_dynI E _ one a 5 (by simp) (by simp)) fun ws => ?_
  refine tri_thenK E (tri_readReg E _ one (2 + 2) (by simp) (by simp)) fun rs => ?_
  refine tri_thenK E (tri_neqI E _ ws rs fun x hx => by
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) fun bad => ?_
  refine tri_thenK E (tri_addI E _ (2 + 2) four (by simp) (by simp)) fun r1 => ?_
  refine tri_thenK E (tri_shiftI E _ y _ (by simp)) fun s' => ?_
  refine tri_thenK E (tri_muxI E _ s' (2 + 1) (2 + 0) (by simp) (by simp) (by simp)) fun f' => ?_
  refine tri_thenK E (tri_andI E _ y lo (by simp) (by simp)) fun l' => ?_
  refine tri_thenK E (tri_addI E _ f' l' (by simp) (by simp)) fun a' => ?_
  refine tri_thenK E (tri_dynI E _ one a' 5 (by simp) (by simp)) fun ws' => ?_
  refine tri_thenK E (tri_readReg E _ one r1 (by simp) (by simp)) fun rs' => ?_
  refine tri_thenK E (tri_neqI E _ ws' rs' fun x hx => by
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) fun bad' => ?_
  refine tri_thenK E (tri_addI E _ r1 four (by simp) (by simp)) fun r2 => ?_
  refine tri_thenK E (tri_orAllI E _ [bad, bad'] (by simp)) fun bads => ?_
  refine tri_thenK E (tri_trapI E _ bads (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextR E _ more self p1 1 [2 + 0, 2 + 1, r2] (by simp) (by simp) (by simp) (by simp)
    (by simp)) fun ret => ?_
  refine tri_conseq E (tri_muxI E _ more ret r2 (by simp) (by simp) (by simp)) (fun _ _ h => h) fun out _ _ ⟨_, h_out⟩ => ?_
  intro h_call h_more h_p1 h_trap h_bads h_r2 h_bad' ⟨h_rl', h_rs'⟩ ⟨h_wl', h_ws'⟩ h_a' h_l' h_f' h_s' h_r1 h_bad
    ⟨h_rl, h_rs⟩ ⟨h_wl, h_ws⟩ h_a h_l h_f h_s h_xy h_lo h_self h_four h_one
  simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, show (2 : Nat) + 2 = 4 from rfl] at *
  have hb : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  obtain ⟨hx, hy⟩ := h_xy hb
  have hz := h_bads h_trap
  have e1 : E.w r1 = E.w 4 + 4#64 := by rw [h_r1, h_four]
  have e2 : E.w r2 = E.w 4 + 4#64 + 4#64 := by rw [h_r2, e1, h_four]
  have hm : (E.w more).getLsbD 0 = decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) := by rw [h_more, h_p1, maskOf_bit]
  refine ⟨?_, ?_, fun hlt => ?_, fun hlt => ?_⟩
  · rw [← hx]
    exact loaded_of E.heap E.w 2 3 x s f l a lo bad 4 ws rs h_lo h_s h_f h_l h_a h_wl (h_ws hb) h_rl (h_rs hb)
      (hz bad (by simp)) h_bad
  · rw [← hy, ← e1]
    exact loaded_of E.heap E.w 2 3 y s' f' l' a' lo bad' r1 ws' rs' h_lo h_s' h_f' h_l' h_a' h_wl' (h_ws' hb) h_rl'
      (h_rs' hb) (hz bad' (by simp)) h_bad'
  · have hm' : (E.w more).getLsbD 0 = true := by rw [hm]; exact decide_eq_true hlt
    obtain ⟨fu, rep, hmem, hst, hret⟩ := h_call hm'
    rw [h_self, h_p1, List.map_cons, List.map_cons, List.map_cons, List.map_nil, e2] at hmem
    exact ⟨fu, rep, hmem, hst, by rw [h_out, hm']; exact hret⟩
  · rw [h_out, hm, decide_eq_false hlt, e2]; rfl

theorem toNat_lo (x : BitVec 64) : (x &&& 0xFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 48 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 48

theorem valueAt_congr (heap : Heap) (s t : Nat) (h : ∀ j < 5, word heap (s + j) = word heap (t + j)) :
    valueAt heap s = valueAt heap t := by
  unfold valueAt
  rw [PanZk.Zkvm.TransparentRun.extAt_bin320, PanZk.Zkvm.TransparentRun.extAt_bin320, h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 4 (by omega), show word heap s = word heap t from h 0 (by omega)]

/-- A load at addresses in range gives its register the value at `loadAt`. -/
theorem loaded_value (heap : Heap) (main arena t : Nat) (w : BitVec 64) (hm : main < 2 ^ 60) (ha : arena < 2 ^ 60)
    (h4 : 4 ∣ t) (ht : t < 2 ^ 60)
    (h : Loaded heap (BitVec.ofNat 64 main) (BitVec.ofNat 64 arena) w (BitVec.ofNat 64 t)) :
    valueAt heap (2 * t) = valueAt heap (loadAt main arena w) := by
  have hv := h t rfl h4 ht
  have hw : (w &&& 0xFFFFFFFFFFFF#64).toNat < 2 ^ 60 := by rw [toNat_lo]; omega
  have e : ((if w.getLsbD 62 then BitVec.ofNat 64 arena else BitVec.ofNat 64 main) + (w &&& 0xFFFFFFFFFFFF#64)).toNat =
      loadAt main arena w := by
    unfold loadAt
    split
    · rw [toNat_addr _ _ _ ha hw (by omega), toNat_lo]
    · rw [toNat_addr _ _ _ hm hw (by omega), toNat_lo]
  rw [e] at hv
  exact valueAt_congr heap _ _ fun j hj => (hv j hj).symm

attribute [local irreducible] SP.regionC in
/-- **The loads give the registers their values**, in every book, over every heap and sponge. -/
theorem loads_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : LoadsSound b heap sponge := by
  intro hhas p n main arena pr r hpn hn hmain harena h4 hpr hran
  have key := region_ind b heap sponge loadsId "verifier_loads" 1 3 loadsProg
    (fun src hs hid => (hhas src hs hid).trans loadsSrc_eq)
    (fun r => ∀ p pr, p < n → 4 ∣ pr → pr + 8 * (n - p) < 2 ^ 60 →
      r.arg0 = BitVec.ofNat 64 p → r.arg1 = BitVec.ofNat 64 n →
      r.carry = [BitVec.ofNat 64 main, BitVec.ofNat 64 arena, BitVec.ofNat 64 pr] →
      r.ret = BitVec.ofNat 64 (pr + 8 * (n - p)) ∧
        ∀ j < 2 * (n - p), valueAt heap (2 * pr + 8 * j) = valueAt heap (loadAt main arena (word heap (2 * p + j)))) ?_
  · exact key r hran.derives hran.region hran.status p pr hpn h4 hpr hran.arg0 hran.arg1 hran.carry
  intro r _ _ _ E hE1 _ _ _ hIH htri p pr hpn h4 hpr ha0 ha1 hc
  obtain ⟨_, _, _, ⟨hlane, hin⟩, hret⟩ := htri _ _
    (tri_frame E (tri_loadsProg E) (fun _ _ => ∀ i < 2 + 3, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64)
      fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 p := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  have h2 : E.w 2 = BitVec.ofNat 64 main := by rw [hin 2 (by omega), hc]; rfl
  have h3 : E.w 3 = BitVec.ofNat 64 arena := by rw [hin 3 (by omega), hc]; rfl
  have h5 : E.w 4 = BitVec.ofNat 64 pr := by rw [hin 4 (by omega), hc]; rfl
  obtain ⟨l0, l1, hcall, hlast⟩ := hlane
  have e4 : BitVec.ofNat 64 pr + 4#64 = BitVec.ofNat 64 (pr + 4) := (BitVec.ofNat_add ..).symm
  have e8 : BitVec.ofNat 64 (pr + 4) + 4#64 = BitVec.ofNat 64 (pr + 8) := (BitVec.ofNat_add ..).symm
  rw [hret, h0, h1, h5, e4, e8] at hlast hcall
  rw [h2, h3] at hcall
  rw [hE1, h0, h2, h3, h5, (heap_word _ _).1] at l0
  rw [hE1, h0, h2, h3, h5, (heap_word _ _).2, e4] at l1
  have v0 := loaded_value heap main arena pr _ hmain harena h4 (by omega) l0
  have v1 := loaded_value heap main arena (pr + 4) _ hmain harena (by omega) (by omega) l1
  obtain ⟨e, hiff⟩ := next_cell p n hpn hn
  have rest : r.ret = BitVec.ofNat 64 (pr + 8 * (n - p)) ∧ ∀ j < 2 * (n - (p + 1)),
      valueAt heap (2 * (pr + 8) + 8 * j) = valueAt heap (loadAt main arena (word heap (2 * (p + 1) + j))) := by
    by_cases hlt : p + 1 < n
    · obtain ⟨f, rep, hmem, hst, hr⟩ := hcall (hiff.mpr hlt)
      obtain ⟨g1, g2⟩ := hIH _ _ _ _ _ _ hmem rfl hst (p + 1) (pr + 8) hlt (by omega) (by omega) e rfl rfl
      exact ⟨by rw [hr, show pr + 8 * (n - p) = pr + 8 + 8 * (n - (p + 1)) by omega]; exact g1, g2⟩
    · exact ⟨by rw [hlast fun h => hlt (hiff.mp h), show n - p = 1 by omega], fun j hj => absurd hj (by omega)⟩
  refine ⟨rest.1, fun j hj => ?_⟩
  match j, hj with
  | 0, _ => exact v0
  | 1, _ => exact v1
  | j + 2, hj =>
    have := rest.2 j (by omega)
    rwa [show 2 * (pr + 8) + 8 * j = 2 * pr + 8 * (j + 2) by omega,
      show 2 * (p + 1) + j = 2 * p + (j + 2) by omega] at this

#assert_std_axioms tri_dynI tri_wordsProg words_sound tri_callNextR tri_loadsProg loads_sound

end PanZk.Zkvm.TransparentMachine
