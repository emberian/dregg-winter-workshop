-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAstBook
import PanZk.Zkvm.SolanaSquaredAgileEntry

/-!
# Goal construction at the certificate sites

Keep the arguments in application order and the actual digest at each
node. The caller checks the dictionary once. Each opened implementation
uses the same AST and numeral runs for its digest and its goal arguments.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index blk)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64 domExprNode)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (bitsOf)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}
  {V : Nat → Word} {g : W .mask} {b : Bool} {n : Nat} {es : ESt}

def App (H : Sponge64) (Q : Block64 → Prop) (f a out : Dg) : Prop :=
  let p := comp H f a
  let x := Dg.mk domExprNode 4#64 p.a p.b
  let y := Dg.mk p.c p.d 0#64 0#64
  Q (blk f a) ∧ Q (blk x y) ∧ out = comp H x y

inductive Applied (H : Sponge64) (Q : Block64 → Prop) : Dg → List Dg → Dg → Prop where
  | nil (f) : Applied H Q f [] f
  | cons {f a p xs out} : App H Q f a p → Applied H Q p xs out → Applied H Q f (a :: xs) out

def Goal (H : Sponge64) (Q : Block64 → Prop) (k : K) (args : List Dg) (out : Dg) : Prop :=
  ∃ f, Nm H Q f k.term ∧ Applied H Q f args out

def Named (H : Sponge64) (Q : Block64 → Prop) (d : Dg) (e : Expr) : Prop :=
  Flat e = true ∧ Nm H Q d e

inductive Names (H : Sponge64) (Q : Block64 → Prop) : List Dg → List Expr → Prop where
  | nil : Names H Q [] []
  | cons {d e ds es} : Named H Q d e → Names H Q ds es → Names H Q (d :: ds) (e :: es)

theorem Applied.meaning {f args out} (a : Applied H Q f args out) {xs : List Expr}
    (names : Names H Q args xs) {e : Expr} (head : Named H Q f e) :
    Named H Q out (xs.foldl Expr.app e) := by
  induction a generalizing xs e with
  | nil => cases names; exact head
  | cons app _ ih =>
    cases names with
    | cons na rest =>
      refine ih rest ⟨by simp only [Flat, head.1, na.1, Bool.and_self], ?_⟩
      rw [app.2.2]
      exact Nm.app head.1 na.1 head.2 na.2 app.1 rfl app.2.1

theorem Goal.meaning {k args out} (goal : Goal H Q k args out) {xs : List Expr}
    (names : Names H Q args xs) : Nm H Q out (xs.foldl Expr.app k.term) := by
  obtain ⟨_, hk, h⟩ := goal
  exact (h.meaning names ⟨k.flat, hk⟩).2

theorem app_bwp (hs : IsComp (comp H) (asked Q) sp) {f a : DW} (hf : f.Lt n) (ha : a.Lt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (appM f a)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (b = true → App H Q (f.v V) (a.v V) (o.v V))) := by
  unfold appM
  bfrag hashD_bwp hs hf ha with p ep
  lts
  bstep dom ed
  bstep tag et
  bstep zero ez
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  refine ⟨by omega, ho, fun t => ?_⟩
  have q := h t
  simp only [dwv, ed, et, ez] at q
  dsimp only [App]
  rw [← (ep t).1]
  exact ⟨(ep t).2, q.2, q.1⟩

theorem apply_bwp (hs : IsComp (comp H) (asked Q) sp) (xs : List DW)
    {f : DW} (hf : f.Lt n) (hx : ∀ d ∈ xs, d.Lt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (xs.foldlM appM f)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (b = true → Applied H Q (f.v V) (xs.map (DW.v V)) (o.v V))) := by
  induction xs generalizing f n es with
  | nil => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hf, fun _ => .nil _⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp hx
    rw [List.foldlM_cons]
    refine SemBWP.step (app_bwp hs hf first) ?_
    intro p _ _ le ⟨_, hp, q⟩
    refine (ih hp (fun d h => (rest d h).mono le)).weaken ?_
    intro o _ _ _ ⟨_, ho, r⟩
    exact ⟨by omega, ho, fun t => .cons (q t) (r t)⟩

theorem goal_bwp (hs : IsComp (comp H) (asked Q) sp) (k : K) (xs : List DW)
    (hx : ∀ d ∈ xs, d.Lt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (do xs.foldlM appM (← constK k))
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (b = true → Ast.Dict H Q mem →
        Goal H Q k (xs.map (DW.v V)) (o.v V))) := by
  refine SemBWP.step (Ast.constK_bwp (H := H) (Q := Q) k) ?_
  intro f _ _ le ⟨_, hf, h⟩
  refine (apply_bwp hs xs hf (fun d hd => (hx d hd).mono le)).weaken ?_
  intro o _ _ _ ⟨_, ho, a⟩
  exact ⟨by omega, ho, fun t dictOk => ⟨_, h t dictOk, a t⟩⟩

structure ImplArgs where
  code : Dg
  vk : Dg
  rounds : Dg
  bound : Dg
  com : Dg
  view : Dg
  inv : Dg
  labels : Dg

def implArgs (V : Nat → Word) (im : ImplH) : ImplArgs :=
  ⟨im.codeH.v V, im.vkH.v V, im.roundsH.v V, im.boundH.v V, im.comH.v V, im.viewH.v V,
    im.invH.v V, im.labelsH.v V⟩

def ImplArgs.args (a : ImplArgs) : List Dg :=
  [a.code, a.vk, a.rounds, a.bound, a.com, a.view, a.inv, a.labels]

def Opened (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (ptr : Word) (a : ImplArgs) : Prop :=
  let x := recAt mem ptr
  let y := recAt mem (ptr + 4#64)
  Ast.Checked H Q mem x.a a.code ∧ Ast.Checked H Q mem x.b a.vk ∧
  Nm H Q a.rounds (indexE x.c.toNat) ∧ Nm H Q a.bound (bitsE (bitsOf (recAt mem (ptr + 2#64)).nat)) ∧
  Ast.Checked H Q mem y.a a.com ∧ Ast.Checked H Q mem y.b a.view ∧
  Ast.Checked H Q mem y.c a.inv ∧ Ast.Checked H Q mem y.d a.labels

def Below (im : ImplH) (n : Nat) : Prop :=
  im.codeH.Lt n ∧ im.vkH.Lt n ∧ im.roundsH.Lt n ∧ im.boundH.Lt n ∧
    im.comH.Lt n ∧ im.viewH.Lt n ∧ im.invH.Lt n ∧ im.labelsH.Lt n

theorem open_bwp (hs : IsComp (comp H) (asked Q) sp) {p zero one : W .u64}
    (z1 : V one.id = 1#64) (hp : p.id < n) (hz : zero.id < n) (ho : one.id < n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (openImplM p zero one)
      (fun o m _ => n ≤ m ∧ Below o m ∧ (b = true → Ast.Dict H Q mem →
        Opened H Q mem (V p.id) (implArgs V o))) := by
  unfold openImplM
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨codePtr, vkPtr, rounds, boundLen⟩ _ _ _ ⟨_, _, _, _, _, hdr, _⟩
  try dsimp only at *
  bstep p2 e2
  bfrag readD_bwp (by wlt) with v ev
  bstep p4 e4
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨comPtr, viewPtr, invPtr, labelsPtr⟩ _ _ _ ⟨_, _, _, _, _, more, _⟩
  try dsimp only at *
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro code _ _ _ ⟨_, ⟨_, _⟩, ec⟩
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro vk _ _ _ ⟨_, ⟨_, _⟩, ek⟩
  bfrag Ast.natHashM_bwp (Ast.nat_of_call hs) (by wlt) with r er
  bfrag Ast.bitsHashM_bwp (Ast.bits_of_call hs) (by wlt) (by wlt) (by dlt) with bound eb
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro com _ _ _ ⟨_, ⟨_, _⟩, em⟩
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro view _ _ _ ⟨_, ⟨_, _⟩, ew⟩
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro inv _ _ _ ⟨_, ⟨_, _⟩, ei⟩
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro labels _ _ _ ⟨_, ⟨_, _⟩, el⟩
  refine SemBWP.step ignoreResult_bwp ?_
  intro digest _ _ _ _
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩, fun t dictOk => ?_⟩
  have h : (⟨V codePtr.id, V vkPtr.id, V rounds.id, V boundLen.id⟩ : Dg) = recAt mem (V p.id) :=
    Dg.ext (hdr t).1 (hdr t).2.1 (hdr t).2.2.1 (hdr t).2.2.2
  have m : (⟨V comPtr.id, V viewPtr.id, V invPtr.id, V labelsPtr.id⟩ : Dg) =
      recAt mem (V p.id + 4#64) := by
    rw [← e4]; exact Dg.ext (more t).1 (more t).2.1 (more t).2.2.1 (more t).2.2.2
  have val := eb t dictOk z1
  rw [ev t, e2] at val
  dsimp only [Opened]
  rw [← h, ← m]
  exact ⟨ec t dictOk, ek t dictOk, er t dictOk, val, em t dictOk, ew t dictOk, ei t dictOk, el t dictOk⟩

theorem admit_bwp (hs : IsComp (comp H) (asked Q) sp) {p x l : DW} {im : ImplH}
    (hp : p.Lt n) (hx : x.Lt n) (hl : l.Lt n) (hi : Below im n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (admitsGoalM p x l im)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (b = true → Ast.Dict H Q mem →
        Goal H Q .admits (p.v V :: x.v V :: l.v V :: (implArgs V im).args) (o.v V))) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hi
  exact goal_bwp hs .admits [p,x,l,im.codeH,im.vkH,im.roundsH,im.boundH,im.comH,im.viewH,im.invH,im.labelsH]
    (by dall)

theorem Below.mono {im : ImplH} {m : Nat} (h : Below im n) (le : n ≤ m) : Below im m := by
  obtain ⟨a, b, c, d, e, f, g, j⟩ := h
  exact ⟨a.mono le, b.mono le, c.mono le, d.mono le, e.mono le, f.mono le, g.mono le, j.mono le⟩

def Migration (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (p : Word)
    (code vk rounds bound : Dg) : Prop :=
  let h := recAt mem p
  Ast.Checked H Q mem h.a code ∧ Ast.Checked H Q mem h.b vk ∧
    Nm H Q rounds (indexE h.c.toNat) ∧ Nm H Q bound (bitsE (bitsOf (recAt mem (p + 2#64)).nat))

theorem mig_bwp (hs : IsComp (comp H) (asked Q) sp) {p z one : W .u64}
    (z1 : V one.id = 1#64) (hp : p.id < n) (hz : z.id < n) (ho : one.id < n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g true n es (openMigM p z one)
      (fun o m _ => n ≤ m ∧ (o.1.Lt m ∧ o.2.1.Lt m ∧ o.2.2.1.Lt m ∧ o.2.2.2.1.Lt m) ∧
        (Ast.Dict H Q mem → Migration H Q mem (V p.id) (o.1.v V) (o.2.1.v V)
          (o.2.2.1.v V) (o.2.2.2.1.v V))) := by
  unfold openMigM
  refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
  rintro ⟨codePtr, vkPtr, rounds, boundLen⟩ _ _ _ ⟨_, _, _, _, _, hdr, _⟩
  try dsimp only at *
  bstep p2 e2
  bfrag readD_bwp (by wlt) with v ev
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro code _ _ _ ⟨_, ⟨_, _⟩, ec⟩
  refine SemBWP.step (Ast.astM_bwp hs (by wlt) (by wlt)) ?_
  intro vk _ _ _ ⟨_, ⟨_, _⟩, ek⟩
  bfrag Ast.natHashM_bwp (Ast.nat_of_call hs) (by wlt) with r er
  bfrag Ast.bitsHashM_bwp (Ast.bits_of_call hs) (by wlt) (by wlt) (by dlt) with bound eb
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by dlt⟩, fun dictOk => ?_⟩
  have h : (⟨V codePtr.id, V vkPtr.id, V rounds.id, V boundLen.id⟩ : Dg) = recAt mem (V p.id) :=
    Dg.ext (hdr rfl).1 (hdr rfl).2.1 (hdr rfl).2.2.1 (hdr rfl).2.2.2
  have val := eb dictOk z1
  rw [ev, e2] at val
  dsimp only [Migration]
  rw [← h]
  exact ⟨ec rfl dictOk, ek rfl dictOk, er dictOk, val⟩

def changeArgs (a b : ImplArgs) := [a.com, a.view, a.inv, b.com, b.view, b.inv]

theorem migrate_bwp (hs : IsComp (comp H) (asked Q) sp) {c v r bnd : DW} {cur nxt : ImplH}
    (hc : c.Lt n) (hv : v.Lt n) (hr : r.Lt n) (hb : bnd.Lt n)
    (ha : Below cur n) (hn : Below nxt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (migratesGoalM c v r bnd cur nxt)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (b = true → Ast.Dict H Q mem →
        Goal H Q .migrates (c.v V :: v.v V :: r.v V :: bnd.v V :: changeArgs (implArgs V cur) (implArgs V nxt))
          (o.v V))) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := ha
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hn
  exact goal_bwp hs .migrates [c,v,r,bnd,cur.comH,cur.viewH,cur.invH,nxt.comH,nxt.viewH,nxt.invH] (by dall)

/-- Region 11 in fixed-length mode is a distinct call from a canonical
integer opening. Retain the actual finder words used by this call. -/
def Finder (mem : Heap) (sp : SpongeRel) (finder hash : Dg) : Prop :=
  ∃ f r f', BookSem agileBook mem sp ⟨11#64, 256#64, 0#64, f, r, f', 0#64, finder.words⟩ ∧
    hash = recAt mem r

def paretoArgs (p : Dg) (a b : ImplArgs) (translation : List Dg) :=
  [p, a.code, a.vk, a.com, a.view, a.inv, b.code, b.vk, b.com, b.view, b.inv] ++ translation

def Pareto (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (args : List Dg) (finder out : Dg) : Prop :=
  ∃ g f eq, Goal H Q .pareto args g ∧ Finder mem sp finder f ∧
    Goal H Q .eqBits [f, f] eq ∧ Goal H Q .and [g, eq] out

private theorem finder_bwp {len z : W .u64} {other : DW}
    (el : V len.id = 256#64) (z0 : V z.id = 0#64)
    (hl : len.id < n) (hz : z.id < n) (h7 : other.Lt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g true n es (bitsHashM len z other)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ Finder mem sp (other.v V) (o.v V)) := by
  unfold bitsHashM
  bstep kid kidEq
  have ⟨_, _, _, _⟩ := h7
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by wall)) ?_
  intro ret _ _ _ ⟨_, _, called, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  have run := called rfl
  rw [kidEq, el, z0] at run
  exact ⟨by omega, ho, _, _, _, run, e rfl⟩

theorem pareto_bwp (hs : IsComp (comp H) (asked Q) sp)
    {p a a' w b' b'' w' other : DW} {cur nxt : ImplH} {z : W .u64}
    (z0 : V z.id = 0#64) (hz : z.id < n) (hp : p.Lt n) (ha : Below cur n) (hn : Below nxt n)
    (h1 : a.Lt n) (h2 : a'.Lt n) (h3 : w.Lt n) (h4 : b'.Lt n) (h5 : b''.Lt n) (h6 : w'.Lt n) (h7 : other.Lt n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g true n es
      (paretoGoalM p cur nxt a a' w b' b'' w' other z)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ (Ast.Dict H Q mem →
        Pareto H Q mem sp (paretoArgs (p.v V) (implArgs V cur) (implArgs V nxt)
          [a.v V, a'.v V, w.v V, b'.v V, b''.v V, w'.v V]) (other.v V) (o.v V))) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := ha
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hn
  unfold paretoGoalM
  bfrag Ast.constK_bwp (H := H) (Q := Q) .pareto with k ek
  bfrag apply_bwp hs _ (by dlt) (by dall) with gPar eg
  bstep len el
  bfrag finder_bwp el z0 (by wlt) (by wlt) (by dlt) with f ef
  bfrag Ast.constK_bwp (H := H) (Q := Q) .eqBits with kEq ee
  bfrag app_bwp hs (by dlt) (by dlt) with eq₁ e1
  bfrag app_bwp hs (by dlt) (by dlt) with eq₂ e2
  bfrag Ast.constK_bwp (H := H) (Q := Q) .and with kAnd ea
  bfrag app_bwp hs (by dlt) (by dlt) with and₁ e3
  refine (app_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e4⟩
  exact ⟨by omega, ho, fun dictOk => ⟨_, _, _, ⟨_, ek dictOk, eg⟩, ef,
    ⟨_, ee dictOk, .cons e1 (.cons e2 (.nil _))⟩,
    ⟨_, ea dictOk, .cons e3 (.cons (e4 rfl) (.nil _))⟩⟩⟩

#assert_std_axioms Applied.meaning Goal.meaning goal_bwp open_bwp admit_bwp mig_bwp migrate_bwp pareto_bwp

end PanZk.Zkvm.SolanaSquared.Agile.Dag
