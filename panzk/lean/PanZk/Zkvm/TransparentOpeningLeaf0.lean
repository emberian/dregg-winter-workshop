import PanZk.Zkvm.TransparentOpeningSponge
import PanZk.Zkvm.TransparentOpeningFold

/-! # Stage `0`'s leaf lanes from their runs

Stage `0`'s leaf chain (`leaf0Src`, its body `leaf0Prog`) runs one lane per query: lane `j` reads the
query `q` from the cell `sCell + j`, the fiber's `2^k` words from the cells `pSym + j 2^(k-1)`,
hashes the fiber and `q` with `spongeWords48` under the domain byte `0x1A`, checks that queue item
`j` (four cells from `pQ + 4 j`) is `(q + 2^h, digest)`, folds the fiber and checks the fold against
the stage's fold table, and calls lane `j + 1` while `j + 1 < K`.

`tri_leaf0Prog`: one lane, over the real sponge, establishes `Leaf0Lane`: the queue item at `j` is
`q + 2^h` and the digest `stAfter` of the fiber's words and `q`
(`TransparentOpeningSponge.tri_spongeStateI`), and the next lane is called when `j + 1 < K`. -/

namespace PanZk.Zkvm.TransparentOpeningLeaf0

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.SemVmTranscript (TxArena)
open PanZk.Zkvm.TransparentOpeningClimb (dig6 dig6_congr Ids tri_thenK tri_constI tri_xorI tri_andI tri_addI tri_subI
  tri_ltuI tri_shiftI tri_muxI tri_addKI tri_idx3I tri_readCellsI tri_neqI tri_orAllI tri_trapI tri_callNextI
  getD_mem_of zip_getD_mem take_getD)
open PanZk.Zkvm.TransparentOpeningSponge (stAfter tri_spongeStateI ids_app ids_cons ids_nil ids_mono)
open Dsig.Spine.BinPcsVerify (Subspaces foldFiber)
open PanZk.Zkvm.TransparentOpeningSound (advVal)
open PanZk.Zkvm.TransparentOpeningFold (chalArr tri_fold0K)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)

set_option autoImplicit false

/-! ## Step rules -/

section Steps

variable (E : Env)

theorem tri_consReadI (I : List Nat) (c p : Nat) (hc : c ∈ I) (hp : p ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.consRead c p) (fun r n _ => Ids (r.1 :: r.2 :: I) n ∧
      ((E.w c).getLsbD 0 = true → E.w r.1 = (E.heap (E.w p)).1 ∧ E.w r.2 = (E.heap (E.w p)).2)) :=
  tri_conseq E (tri_consRead E _ c p) (fun _ _ h => h) fun r n _ ⟨hI, h2, hn, hr⟩ => by
    refine ⟨fun x hx => ?_, hr (by have := hI c hc; omega) (by have := hI p hp; omega)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hI x hx; omega

/-- A step that keeps the value ids and states nothing. -/
theorem tri_growsI {α : Type} (I : List Nat) (m : SP α) (hm : SpGrows.Grows m) :
    Tri E (fun n _ => Ids I n) m (fun _ n _ => Ids I n ∧ True) :=
  tri_conseq E (tri_grows E hm _ (fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega :
    Mono fun n (_ : Nat) => Ids I n)) (fun _ _ h => h) fun _ _ _ h => ⟨h, trivial⟩

theorem tri_extToWordsI (I : List Nat) (y : Nat) :
    Tri E (fun n _ => Ids I n) (SP.extToWords y) (fun ws n _ => Ids (ws ++ I) n ∧ ws.length = 5) :=
  tri_conseq E (tri_extToWords E _ y) (fun _ _ h => h) fun ws n _ ⟨a, hI, hws, hn, _⟩ => by
    subst hws hn
    refine ⟨fun x hx => ?_, rfl⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx <;> try omega
    have := hI x hx; omega

theorem tri_foldBadI (I : List Nat) (pF i f : Nat) (hp : pF ∈ I) (hi : i ∈ I) :
    Tri E (fun n _ => Ids I n) (foldBad pF i f) (fun b n _ => Ids (b :: I) n ∧ True) := by
  unfold foldBad
  refine tri_thenK E (tri_constI E I 1#64) fun one => ?_
  refine tri_thenK E (tri_idx3I E _ pF i (by simp [hp]) (by simp [hi])) fun fa => ?_
  refine tri_thenK E (tri_readCellsI E _ one fa 3 (by simp) (by simp)) fun fw => ?_
  refine tri_thenK E (tri_extToWordsI E _ f) fun ws => ?_
  refine tri_conseq E (tri_neqI E _ (fw.take 5) ws fun x hx => ?_) (fun _ _ h => h)
    fun b n _ ⟨hI, _⟩ _ _ _ _ => ⟨ids_mono hI fun y hy => ?_, trivial⟩
  · rcases List.mem_append.mp hx with hx | hx
    · simp [List.mem_of_mem_take hx]
    · simp [hx]
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · simp [hy]

theorem tri_spongeWords48I (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) (I m : List Nat)
    (d : UInt8) (hm : ∀ x ∈ m, x ∈ I) :
    Tri E (fun n _ => Ids I n) (spongeWords48 m d) (fun ds n _ => Ids (ds ++ I) n ∧ (ds.length = 6 ∧
      ∀ i < 6, E.w (ds.getD i 0) = stAfter (m.map E.w) d (m.length / 17 + 1) (m.length / 17 + 1) i)) := by
  unfold spongeWords48
  refine tri_bind E (tri_spongeStateI E hE I m d hm) fun st => ?_
  refine tri_ret E _ fun n e ⟨hI, hl, hv⟩ => ⟨ids_mono hI fun y hy => ?_, by simp [hl], fun i hi => ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (List.mem_of_mem_take hy)
    · exact List.mem_append_right _ hy
  · rw [take_getD st 6 i 0 hi (by omega)]
    exact hv i (by omega)

end Steps

/-! ## A leaf lane of stage `0` -/

/-- Stage `0`'s leaf region's program: `leaf0Src`'s body (`leaf0Src_eq`). -/
def leaf0Prog (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) (o : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 (o + 3))
  let z ← SP.const 0#64
  let j ← SP.arg0
  let kk ← SP.arg1
  let pSym ← SP.carryIn 0
  let pQ ← SP.carryIn 1
  let pF ← SP.carryIn 2
  let sa ← SP.addK j (BitVec.ofNat 64 ar.sCell)
  let (q, _) ← SP.consRead one sa
  let off ← SP.shl j (st.k - 1).toUInt8
  let fc ← SP.add pSym off
  let fib ← readCells one fc (2 ^ (st.k - 1))
  let addr ← leafAddrWord 0 q
  let d ← spongeWords48 (fib ++ [addr]) 0x1A
  let n ← SP.addK q (BitVec.ofNat 64 (2 ^ st.h))
  let qo ← SP.shl j 2
  let qc ← SP.add pQ qo
  let item ← readCells one qc 4
  let bad ← neqWords (item.take 7) (n :: d)
  let chs ← stageChals one st
  let syms ← fib.mapM fun w => SP.extFromWords [w, z, z, z, z]
  let f ← foldSP tws st.step st.k st.h q chs syms
  let badF ← foldBad pF (if last then q else j) f
  let bads ← orAll ((if ck.leaf then [bad] else []) ++ (if ck.fold then [badF] else []))
  SP.trapIf bads
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 kk
  let r ← SP.callNext more selfId j1 kk [pSym, pQ, pF]
  SP.mux more r j1

theorem leaf0Src_eq (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) (o : Nat) :
    leaf0Src ar tws st last ck o = SP.regionC (o + 3) "binpcs_leaf0" 1 3 (leaf0Prog ar tws st last ck o) := rfl

/-- The fiber's word count `2 * 2^(k-1)` and the 48-byte digest the lane checks: the first six lanes
of the program's sponge over the fiber's words and the query word. -/
def fibWords (H : BitVec 64 → BitVec 64 × BitVec 64) (fc : BitVec 64) (k : Nat) : List (BitVec 64) :=
  (List.range (2 * 2 ^ (k - 1))).map (cellWord H fc)

/-- **What a leaf lane of stage `0` establishes**, its lane `j = E.w 0`, count `K = E.w 1`, sent
symbols', queue and fold-table pointers `E.w 2 .. E.w 4`: with `q` the first word of the cell
`sCell + j` and the fiber the `2 * 2^(k-1)` words of the cells from `pSym + j 2^(k-1)`, queue item
`j` (the cells from `pQ + 4 j`) is `q + 2^h` and the first six lanes of the sponge over the fiber's
words and `q` under `0x1A`; when `q < 2^h`, the fold-table cell `pF + 3 idx` (`idx` the query on the
last stage, else `j`) holds the fiber's fold on the challenges the arena holds; and lane `j + 1` is
called when `j + 1 < K`. -/
def Leaf0Lane (E : Env) (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (o : Nat) : Prop :=
  let H := E.heap
  let q := (H (E.w 0 + BitVec.ofNat 64 ar.sCell)).1
  let fc := E.w 2 + (PanZk.Zkvm.WordCompile.ShiftOp.sll (st.k - 1).toUInt8).eval (E.w 0)
  let qa := E.w 3 + E.w 0 <<< 2
  let U := fibWords H fc st.k ++ [q]
  let idx := if last then q else E.w 0
  cellWord H qa 0 = q + BitVec.ofNat 64 (2 ^ st.h) ∧
  dig6 (fun i => cellWord H qa (1 + i)) = dig6 (stAfter U 0x1A (U.length / 17 + 1) (U.length / 17 + 1)) ∧
  (q.toNat < 2 ^ st.h → advVal H (E.w 4 + ((idx <<< 1) + idx)) =
    foldFiber tws (chalArr (heapStream H 0#64) st) q.toNat st.k st.step
      ((fibWords H fc st.k).map fun w => ofLimb0 (Dsig.BinField.GF2_64.ofNat w.toNat))) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat →
    Called E (BitVec.ofNat 64 (o + 3)) (E.w 0 + 1#64) (E.w 1) [E.w 2, E.w 3, E.w 4])

theorem leafAddrWord_zero (q : Nat) : leafAddrWord 0 q = pure q := rfl

/-- **A leaf lane of stage `0`** (`leaf0Prog`), over the real sponge, from its arguments and carried
words (value ids `0 .. 4`): `Leaf0Lane`. -/
theorem tri_leaf0Prog (E : Env) (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F)
    (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (o : Nat) (hab : st.ab.length = st.k)
    (hh : st.h < 64) (hk : 1 ≤ st.k) :
    Tri E (fun n _ => Ids (List.range 5) n) (leaf0Prog ar tws st last {} o)
      (fun _ _ _ => Leaf0Lane E ar tws st last o) := by
  unfold leaf0Prog
  simp only [leafAddrWord_zero, ite_true, List.singleton_append]
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun selfId => ?_
  refine tri_thenK E (tri_constI E _ 0#64) fun z => ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_thenK E (tri_addKI E _ 0 _ (by simp)) fun sa => ?_
  refine tri_thenK E (tri_consReadI E _ one sa (by simp) (by simp)) fun qq => ?_
  rcases qq with ⟨q, q2⟩
  dsimp only
  refine tri_thenK E (tri_shiftI E _ 0 _ (by simp)) fun off => ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) off (by simp) (by simp)) fun fc => ?_
  refine tri_thenK E (tri_readCellsI E _ one fc (2 ^ (st.k - 1)) (by simp) (by simp)) fun fib => ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_thenK E (tri_spongeWords48I E hE _ (fib ++ [q]) 0x1A fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp only [List.mem_singleton] at hx; subst hx; simp) fun d => ?_
  refine tri_thenK E (tri_addKI E _ q _ (by simp)) fun n => ?_
  refine tri_thenK E (tri_shiftI E _ 0 _ (by simp)) fun qo => ?_
  refine tri_thenK E (tri_addI E _ (2 + 1) qo (by simp) (by simp)) fun qc => ?_
  refine tri_thenK E (tri_readCellsI E _ one qc 4 (by simp) (by simp)) fun item => ?_
  refine tri_thenK E (tri_neqI E _ (item.take 7) (n :: d) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [List.mem_of_mem_take hx]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [hx]) fun bad => ?_
  refine tri_fold0K E tws st _ one z q (2 + 2) (if last then q else 0) fib ?m1 ?m2 ?m3 ?m4 ?m5 ?m6 hab hh _ _
    fun badF => ?_
  case m1 => simp
  case m2 => simp
  case m3 => simp
  case m4 => simp
  case m5 => split <;> simp
  case m6 => exact fun x hx => by simp [hx]
  refine tri_thenK E (tri_orAllI E _ [bad, badF] (by simp)) fun bads => ?_
  refine tri_thenK E (tri_trapI E _ bads (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun j1 => ?_
  refine tri_thenK E (tri_ltuI E _ j1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextI E _ more selfId j1 1 [2 + 0, 2 + 1, 2 + 2] (by simp) (by simp) (by simp)
    (by simp) (by simp)) fun r => ?_
  refine tri_conseq E (tri_grows E (SpGrows.grows_mux ..) (fun _ _ => True) fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) fun _ _ _ _ => ?_
  rintro h_call h_more h_j1 h_trap h_bads h_fold h_bad ⟨h_iteml, h_item⟩ h_qc h_qo h_n ⟨h_dl, h_d⟩ ⟨h_fibl, h_fib⟩
    h_fc h_off h_q h_sa h_z h_self h_one
  unfold Leaf0Lane
  dsimp only
  simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, show (2 : Nat) + 2 = 4 from rfl]
    at h_call h_qc h_fc
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  have hqv : E.w q = (E.heap (E.w 0 + BitVec.ofNat 64 ar.sCell)).1 := by rw [(h_q hb1).1, h_sa]
  have hfcv : E.w fc = E.w 2 + (PanZk.Zkvm.WordCompile.ShiftOp.sll (st.k - 1).toUInt8).eval (E.w 0) := by
    rw [h_fc, h_off]
  have hqcv : E.w qc = E.w 3 + E.w 0 <<< 2 := by rw [h_qc, h_qo]; rfl
  have hz := h_bad (h_bads h_trap bad (by simp))
  have hU : (fib ++ [q]).map E.w = fibWords E.heap (E.w 2 + (PanZk.Zkvm.WordCompile.ShiftOp.sll
      (st.k - 1).toUInt8).eval (E.w 0)) st.k ++ [(E.heap (E.w 0 + BitVec.ofNat 64 ar.sCell)).1] := by
    rw [List.map_append, List.map_singleton, hqv, ← hfcv]
    congr 1
    apply List.ext_getElem (by simp [fibWords, h_fibl])
    intro m h1 h2
    simp only [List.length_map] at h1
    have := h_fib hb1 m (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp [fibWords, this]
  have hUl : (fib ++ [q]).length = ((fib ++ [q]).map E.w).length := by simp
  refine ⟨?_, ?_, fun hql => ?_, fun hlt => ?_⟩
  · have := hz _ (zip_getD_mem (item.take 7) (n :: d) 0 (by simp; omega) (by simp))
    rw [take_getD item 7 0 0 (by omega) (by omega), List.getD_cons_zero, h_item hb1 0 (by omega), hqcv, h_n,
      hqv] at this
    exact this
  · apply dig6_congr
    intro i hi
    have := hz _ (zip_getD_mem (item.take 7) (n :: d) (i + 1) (by simp; omega) (by simp; omega))
    rw [take_getD item 7 (i + 1) 0 (by omega) (by omega), List.getD_cons_succ, h_item hb1 (i + 1) (by omega), hqcv,
      h_d i hi, hUl, hU] at this
    rw [Nat.add_comm 1 i]
    exact this
  · have hfl : fib.length = 2 ^ st.k := by
      rw [h_fibl, ← Nat.pow_succ']; congr 1; omega
    have hF := h_fold h_one h_z (by rw [hqv]; exact hql) hfl (h_bads h_trap badF (by simp))
    have hfw : fib.map E.w = fibWords E.heap (E.w 2 + (PanZk.Zkvm.WordCompile.ShiftOp.sll
        (st.k - 1).toUInt8).eval (E.w 0)) st.k := by
      have := congrArg (List.take fib.length) hU
      rwa [List.map_append, List.take_left' (by simp), List.take_left' (by simp [fibWords, h_fibl])] at this
    rw [← hfw, List.map_map, ← hqv]
    have hidx : E.w (if last then q else 0) = if last then E.w q else E.w 0 := by split <;> rfl
    rw [← hidx]
    exact hF
  · have hm : (E.w more).getLsbD 0 = true := by
      rw [h_more, h_j1, PanZk.Zkvm.TransparentReplay.maskOf_bit]; simpa using hlt
    have := h_call hm
    rw [h_self, h_j1] at this
    simpa using this

#assert_std_axioms tri_consReadI tri_growsI tri_extToWordsI tri_foldBadI
  tri_spongeWords48I leaf0Src_eq leafAddrWord_zero tri_leaf0Prog

/-! ## Along the chain -/

/-- Queue item `j` of stage `0` as lane `j` checks it, with the carried sent-symbol, queue and
fold-table pointers `cs[0]`, `cs[1]`, `cs[2]`, and the fold-table cell the lane checks. -/
def ItemOk (H : BitVec 64 → BitVec 64 × BitVec 64) (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool)
    (cs : List (BitVec 64)) (j : Nat) : Prop :=
  let jb := BitVec.ofNat 64 j
  let q := (H (jb + BitVec.ofNat 64 ar.sCell)).1
  let fc := cs.getD 0 0#64 + (PanZk.Zkvm.WordCompile.ShiftOp.sll (st.k - 1).toUInt8).eval jb
  let qa := cs.getD 1 0#64 + jb <<< 2
  let U := fibWords H fc st.k ++ [q]
  let idx := if last then q else jb
  cellWord H qa 0 = q + BitVec.ofNat 64 (2 ^ st.h) ∧
  dig6 (fun i => cellWord H qa (1 + i)) = dig6 (stAfter U 0x1A (U.length / 17 + 1) (U.length / 17 + 1)) ∧
  (q.toNat < 2 ^ st.h → advVal H (cs.getD 2 0#64 + ((idx <<< 1) + idx)) =
    foldFiber tws (chalArr (heapStream H 0#64) st) q.toNat st.k st.step
      ((fibWords H fc st.k).map fun w => ofLimb0 (Dsig.BinField.GF2_64.ofNat w.toNat)))

attribute [local irreducible] SP.regionC in
/-- **Stage `0`'s leaf chain.** In a book whose sources with the id `o + 3` are stage `0`'s leaf
region, every status-`0` record of it on lane `a0` and count `K` makes queue item `j` as `ItemOk`
says for lane `a0` and every `j` with `a0 ≤ j < K`: each lane's run gives `Leaf0Lane`
(`tri_leaf0Prog`), and the lane it calls the rest (`SpTri.region_ind`). -/
theorem leaf0_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (ar : TxArena) (tws : Subspaces)
    (st : QpStage) (last : Bool) (o : Nat) (hab : st.ab.length = st.k) (hh : st.h < 64) (hk : 1 ≤ st.k)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (o + 3) → src = leaf0Src ar tws st last {} o) :
    ∀ r : SRec, BookSem b heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r → r.region = BitVec.ofNat 64 (o + 3) →
      r.status = 0#64 → ∀ j, r.arg0.toNat ≤ j → (j = r.arg0.toNat ∨ j < r.arg1.toNat) →
        ItemOk heap ar tws st last r.carry j := by
  refine region_ind b heap _ (o + 3) "binpcs_leaf0" 1 3 (leaf0Prog ar tws st last {} o)
    (fun src hs hid => (hsrc src hs hid).trans (leaf0Src_eq _ _ _ _ _ _)) _ ?_
  intro r _ _ hcl E hE1 hE2 _ _ hIH htri
  let Hin : Prop := ∀ i < 2 + 3, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 5) n ∧ Hin)
    (fun _ _ _ => Leaf0Lane E ar tws st last o ∧ Hin)
    (tri_frame E (tri_leaf0Prog E hE2 ar tws st last o hab hh hk) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have hw : ∀ i < 3, E.w (2 + i) = r.carry.getD i 0#64 := fun i hi => by
    rw [hin (2 + i) (by omega), getD_append_ge _ _ _ _ (by simp), show 2 + i - [r.arg0, r.arg1].length = i by simp]
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1 : E.w 1 = r.arg1 := hin 1 (by omega)
  have hc : [E.w 2, E.w 3, E.w 4] = r.carry := by
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    have hi : i < 3 := by simpa using h1
    have := hw i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    rw [← this]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rfl
  obtain ⟨hq0, hd, hfold, hcall⟩ := hlane
  intro j hj hj'
  by_cases hje : j = r.arg0.toNat
  · subst hje
    unfold ItemOk
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h0, ← hw 0 (by omega), ← hw 1 (by omega), ← hw 2 (by omega), ← hE1]
    exact ⟨hq0, hd, hfold⟩
  · have hlt : r.arg0.toNat < j := by omega
    have hjK : j < r.arg1.toNat := hj'.resolve_left hje
    have hsmall : (E.w 0 + 1#64).toNat = (E.w 0).toNat + 1 := by
      rw [BitVec.toNat_add, h0]; simp; have := r.arg1.isLt; omega
    have hnext := hcall (by rw [hsmall, h0, h1]; omega)
    obtain ⟨f, rep, hmem, hst0⟩ := hnext
    have := hIH _ _ _ _ _ _ hmem rfl hst0
    simp only at this
    rw [hc] at this
    exact this j (by rw [hsmall, h0]; omega) (Or.inr (by rw [h1]; exact hjK))

#assert_std_axioms leaf0_chain

end PanZk.Zkvm.TransparentOpeningLeaf0
