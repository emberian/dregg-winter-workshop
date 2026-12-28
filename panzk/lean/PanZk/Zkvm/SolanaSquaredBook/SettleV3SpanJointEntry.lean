-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointRecords
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointReceiver

/-! The wrapper reads the original return spine and the instance of
the exact child checked by that run. The public root pointer is reused. -/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs vs_length bwp_cellsW spongeC)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel} {mem : Heap} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {bk : SemBook} {K : BookContracts bk}
    {fixed pre vault : Dg} {ret : Word}

private theorem wires_lt {d : DW} (h : d.Lt n) : Below d.wires n :=
  .cons h.a (.cons h.b (.cons h.c (.cons h.d .nil)))

private theorem append_lt {xs ys : List Wire} (l : Below xs n) (r : Below ys n) : Below (xs ++ ys) n :=
  fun w hw => (List.mem_append.mp hw).elim (l w) (r w)

private theorem spine_cons {p a t : Word} (head : a = (mem p).1) (tail : t = (mem p).2) (k : Nat) :
    (List.range (k+1)).map (spineWord mem p) = a :: (List.range k).map (spineWord mem t) := by
  have ptr (j : Nat) : spinePtr mem p (j+1) = spinePtr mem t j := by
    induction j with
    | zero => exact tail.symm
    | succ j ih =>
      change (mem (spinePtr mem p (j+1))).2 = (mem (spinePtr mem t j)).2
      rw [ih]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · exact head.symm
  · exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, spineWord, ptr]

private theorem readOuts_bwp : ∀ (k : Nat) {p : Wire} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sp C V g true n es (readOutsM k p) (fun xs m _ =>
      n ≤ m ∧ Below xs m ∧ vs V xs = (List.range k).map (spineWord mem (V p.id)))
  | 0, _, _, _, _ => by
    unfold readOutsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl⟩
  | k+1, p, n, es, hp => by
    unfold readOutsM
    bstep pair read
    refine (readOuts_bwp k (by wlt)).step ?_
    intro xs _ _ _ ⟨_, lt, vals⟩
    refine .pure fun _ _ _ => ⟨by omega, .cons (by wlt) lt, ?_⟩
    dsimp only [W.toConsPtr] at read
    change V pair.1.id :: vs V xs = _
    rw [vals, spine_cons read.1 read.2]

private theorem writeOuts_bwp : ∀ (xs : List Wire) {t : Wire} {n : Nat} {es : ESt}, t.id < n → Below xs n →
    SemBWP mem sp C V g true n es (writeOutsM xs t) (fun p m _ => n ≤ m ∧ p.id < m ∧
      (List.range xs.length).map (spineWord mem (V p.id)) = xs.map fun w => V w.id)
  | [], _, _, _, ht, _ => by
    unfold writeOutsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, ht, rfl⟩
  | w :: xs, t, n, es, ht, hs => by
    unfold writeOutsM
    refine (writeOuts_bwp xs ht fun y h => hs y (List.mem_cons_of_mem _ h)).step ?_
    intro r _ _ _ ⟨le, hr, vals⟩
    refine (bwp_consAllocW (Nat.lt_of_lt_of_le (hs w List.mem_cons_self) le) hr).step ?_
    intro c _ _ _ ⟨_, hc, ec, _⟩
    have e : mem (V c.fromConsPtr.id) = (V w.id, V r.id) := ec rfl
    refine .pure fun _ _ _ => ⟨by omega, hc, ?_⟩
    have head : V w.id = (mem (V c.fromConsPtr.id)).1 := congrArg Prod.fst e.symm
    have tail : V r.id = (mem (V c.fromConsPtr.id)).2 := congrArg Prod.snd e.symm
    rw [List.length_cons, spine_cons head tail, vals, List.map_cons]

private theorem installed_bwp {names : Wire} (hn : names.id < n) (namesAt : V names.id = spanNames mem) :
    SemBWP mem sp C V g true n es (installedM names) (fun d m _ => n ≤ m ∧ d.Lt m ∧
      d.v V = Fold.dgS (SpanChildChecked.stream mem (spanKidBase mem)) (Fold.nameWords + Fold.instAt)) := by
  unfold installedM
  bstep p ep
  bstep kid ek
  bstep q eq
  bstep desc ed
  bstep stream ev
  refine (Fold.fourM_bwp (by wlt) _ _).weaken ?_
  intro d _ _ _ ⟨_, hd, h⟩
  dsimp only [W.toConsPtr] at ek ed
  rw [ev, ed.2, eq, ek.1, ep, namesAt] at h
  exact ⟨by omega, hd, h⟩

private def opening (f : Nat → Word) (cursor : Word) (inst kept : Dg) : Opening :=
  ⟨f 0, f 1, f 2, cursor, Fold.dgS f 4, Fold.dgS f 8, Fold.dgS f 12, Fold.dgS f 16, inst,
    f 24, Fold.dgS f 25, Fold.dgS f 29, f 33, f 34, Fold.dgS f 35, kept⟩

private theorem fields_values (f : Nat → Wire) (cursor : Wire) (inst kept : DW) :
    vs V (fields f cursor inst.wires kept.wires) =
      (opening (fun i => V (f i).id) (V cursor.id) (inst.v V) (kept.v V)).words := by rfl

private theorem fields_lt {f : Nat → Wire} {cursor : Wire} {inst kept : DW}
    (hf : ∀ i, (f i).id < n) (hc : cursor.id < n) (hi : inst.Lt n) (hk : kept.Lt n) :
    Below (fields f cursor inst.wires kept.wires) n := by
  have part (a k : Nat) : Below ((List.range k).map (fun i => f (a+i))) n := by
    intro w hw
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
    exact hf _
  have head : Below ((List.range 3).map f) n := by
    intro w hw
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
    exact hf _
  exact append_lt (append_lt (append_lt (append_lt (append_lt head (.cons hc .nil))
    (part 4 16)) (wires_lt hi)) (part 24 15)) (wires_lt hk)

def Sane (x : Opening) : Prop :=
  shape x = true ∧ x.raw.toNat ≤ x.first.toNat ∧
    (x.mode = 1#64 → x.sealLog ≠ 0#64 ∧ x.encryption ≠ Dg.zero)

private theorem digest_bwp (at23 : K 23 = spongeC)
    {ext names cursor zero : Wire} {kept : DW} {statement : List Wire} {s : Settled}
    (he : ext.id < n) (hn : names.id < n) (hc : cursor.id < n) (hz : zero.id < n)
    (hk : kept.Lt n) (hw : Below statement n) (sv : vs V statement = s.words)
    (namesAt : V names.id = spanNames mem) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (digestM ext names cursor zero kept statement)
      (fun d m _ => n ≤ m ∧ d.Lt m ∧ ∃ x : Opening,
        x.installed = Fold.dgS (SpanChildChecked.stream mem (spanKidBase mem)) (Fold.nameWords + Fold.instAt) ∧
        x.consumed = V cursor.id ∧ x.kept = kept.v V ∧ Sane x ∧ d.v V = Keep.keccakDg (jointBytes s x)) := by
  unfold digestM
  bstep at2 h2
  bstep io ptr
  bfrag installed_bwp (by wlt) namesAt with inst child
  refine (bwp_cellsW (by wlt) 20 16 (Nat.le_refl _)).step ?_
  intro ctx m _ _ ⟨_, valid, _, _⟩
  let f := fun i : Nat => ctx.getD (i+1) zero
  have ok : ∀ i, (f i).id < m := fun i => getD_lt valid (by wlt) (i+1)
  refine (jointM_checked at23 (by wlt) (by wlt) (hw.mono (by omega))
    (fields_lt ok (by wlt) (by dlt) (by dlt)) sv (fields_values f cursor inst kept)).weaken ?_
  intro d _ _ _ ⟨_, hd, good, early, mode, eq⟩
  exact ⟨by omega, hd, _, child, rfl, rfl, ⟨good, early, mode⟩, eq⟩

/-- The callee at 9 keeps the original span contract and a real child
derivation in the extended book. -/
def spanC (H : Comp) (Q : Asked) (P : Permutation) (bk : SemBook) (sp : SpongeRel)
    (fixed : Dg) : RegionContract := fun mem _ _ cs old =>
  Nonempty (SpanRun H Q P (BookSem bk mem sp) mem fixed (dgAt cs 0) (dgAt cs 4) old)

structure Run (H : Comp) (Q : Asked) (P : Permutation) (bk : SemBook) (sp : SpongeRel)
    (mem : Heap) (fixed pre vault : Dg) (ret : Word) where
  old : Word
  span : SpanRun H Q P (BookSem bk mem sp) mem fixed pre vault old
  x : Opening
  installed : x.installed = span.inst
  sane : Sane x
  records : RecordRun H Q mem (mem 9#64).1 span.s.pre span.s.post x.kept x.consumed
  root : (mem ret).1 = (mem old).1
  outs : (List.range 24).map (spineWord mem (mem ret).2) =
    span.s.outs ++ (Keep.keccakDg (jointBytes span.s x)).words

def entryC (H : Comp) (Q : Asked) (P : Permutation) (bk : SemBook) (sp : SpongeRel)
    (fixed : Dg) : RegionContract := fun mem _ _ cs ret =>
  Nonempty (Run H Q P bk sp mem fixed (dgAt cs 0) (dgAt cs 4) ret)

set_option maxHeartbeats 1400000 in
theorem entry_bwp (hs : IsComp H Q sp)
    (at9 : K 9 = spanC H Q P bk sp fixed) (at22 : K 22 = Keep.runC H Q)
    (at23 : K 23 = spongeC) (at25 : K 25 = padC) :
    SemBWP mem sp (ContractCallOk K mem) V ⟨10⟩ true 11 es entry
      (fun r _ _ => Nonempty (Run H Q P bk sp mem fixed ((dwAt 2).v V) ((dwAt 6).v V) (V r.id))) := by
  unfold entry
  dsimp only
  bstep zero z
  bstep span rid
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (append_lt (wires_lt (by dlt)) (wires_lt (by dlt)))).step ?_
  intro old _ _ _ ⟨_, _, h, _⟩
  have sub := h rfl rfl
  dsimp only at sub
  rw [rid, show (w64 rSpanSettle).toNat = 9 from rfl, at9] at sub
  obtain ⟨run⟩ := (show Nonempty (SpanRun H Q P (BookSem bk mem sp) mem fixed
    ((dwAt 2).v V) ((dwAt 6).v V) (V old.id)) from sub)
  bstep result got
  bfrag readD_bwp (by wlt) with post read
  refine (readOuts_bwp 20 (by wlt)).step ?_
  intro outs _ _ _ ⟨_, below, vals⟩
  bstep nine h9
  bstep info infoEq
  dsimp only [W.toConsPtr] at got infoEq
  rw [h9] at infoEq
  rw [got.1, run.retPost] at read
  rw [got.2, run.retOuts] at vals
  refine (recordsM_bwp hs at22 at23 at25 (by dlt) (by dlt) (by wlt) (by wlt) z).step ?_
  intro ⟨kept, cursor⟩ m _ _ ⟨_, ⟨hk, hc⟩, recs⟩
  dsimp only at hk hc recs ⊢
  have statement : vs V ((dwAt 6).wires ++ (dwAt 2).wires ++ post.wires ++ outs) = run.s.words := by
    rw [run.words, vs, List.map_append, List.map_append, List.map_append]
    change _ ++ (post.v V).words ++ vs V outs = _
    rw [read, vals]
    rfl
  have bounds : Below ((dwAt 6).wires ++ (dwAt 2).wires ++ post.wires ++ outs) m :=
    append_lt (append_lt (append_lt (wires_lt (by dlt)) (wires_lt (by dlt)))
      (wires_lt (by dlt))) (below.mono (by omega))
  refine (digest_bwp at23 (by wlt) (by wlt) (by wlt) (by wlt) hk bounds statement infoEq.2).step ?_
  intro digest _ _ _ ⟨_, hd, x, child, consumed, equal, sane, hashed⟩
  refine (writeOuts_bwp _ (by wlt) (append_lt (below.mono (by omega)) (wires_lt hd))).step ?_
  intro tail _ _ _ ⟨_, _, spine⟩
  bstep out alloc
  have length : outs.length = 20 := by
    rw [← vs_length (V := V), vals]
    rfl
  rw [List.length_append, length, List.map_append] at spine
  change (List.range 24).map (spineWord mem (V tail.id)) = vs V outs ++ (digest.v V).words at spine
  rw [vals, hashed] at spine
  refine .pure fun _ _ _ => ⟨⟨V old.id, run, x, ?_, sane, ?_, ?_, ?_⟩⟩
  · rw [child, ← run.base_eq]
    exact run.child.inst
  · rw [run.spre, ← read, consumed, equal, ← infoEq.1]
    exact recs
  · dsimp only [W.fromConsPtr]
    rw [alloc]
    exact got.1
  · dsimp only [W.fromConsPtr]
    rw [alloc]
    exact spine

#assert_std_axioms entry_bwp

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
