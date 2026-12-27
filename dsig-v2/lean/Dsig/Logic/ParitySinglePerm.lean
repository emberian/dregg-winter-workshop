import Dsig.Logic.SimplicialNerveCocycle
import Dsig.Kripke.ParityProgress
import Dsig.Kripke.ModalFixpoint
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# A single order for both sides of a max-parity game

False denotes Even. Empty rows lose for their owner. A move is represented
by its destination, so parallel edges require no extra bits. The strategy
chooses only on its own winning vertices.

The recursive solver integrates the ordering step into Zielonka recursion.
An attractor is built by prepending vertices. The residual game precedes it.
When the leading player wins the whole subgame, its maximum is the last
vertex, and can jump back over the entire order.
-/
namespace Dsig.Logic.ParitySinglePerm
open Dsig.Logic.SimplicialNerveCocycle
set_option autoImplicit false

structure ParityGame where
  numVerts : Nat
  owner : Array Bool
  prio : Array Nat
  rowOff : Array Nat
  dst : Array Nat

structure SinglePermCert where
  win : Array Bool
  choice : Array Nat
  rank : Array Nat

def ParityGame.own (G : ParityGame) (v : Nat) := G.owner[v]?.getD false
def ParityGame.pr (G : ParityGame) := val G.prio
def ParityGame.off (G : ParityGame) := val G.rowOff
def ParityGame.verts (G : ParityGame) := List.range G.numVerts
def ParityGame.edges (G : ParityGame) (v : Nat) :=
  List.range' (G.off v) (G.off (v+1) - G.off v)
def ParityGame.adj (G : ParityGame) (v : Nat) := (G.edges v).map (val G.dst)
def SinglePermCert.w (C : SinglePermCert) (v : Nat) := C.win[v]?.getD false
def SinglePermCert.r (C : SinglePermCert) := val C.rank
def SinglePermCert.move (C : SinglePermCert) := val C.choice
def side (x : Nat) : Bool := x % 2 == 1

variable {G : ParityGame} {p : Bool} {S T U V B : List Nat} {v w : Nat}

theorem mem_edges : w ∈ G.edges v ↔ G.off v ≤ w ∧ w < G.off (v+1) := by
  simp only [ParityGame.edges, List.mem_range', Nat.one_mul]
  exact ⟨fun ⟨i,h,e⟩ => by omega, fun h => ⟨w-G.off v,by omega,by omega⟩⟩
#assert_std_axioms mem_edges

abbrev ParityGame.WF (G : ParityGame) :=
  G.owner.size = G.numVerts ∧ G.prio.size = G.numVerts ∧
  G.rowOff.size = G.numVerts+1 ∧ G.off 0 = 0 ∧ G.off G.numVerts = G.dst.size ∧
  (∀ v ∈ G.verts, G.off v ≤ G.off (v+1)) ∧ (∀ w ∈ G.dst.toList, w < G.numVerts)

theorem ParityGame.closed (h : G.WF) (e : v < G.numVerts) (f : w ∈ G.adj v) :
    w < G.numVerts := by
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp f
  have mono (j : Nat) (a : v+1 ≤ j) (b : j ≤ G.numVerts) : G.off (v+1) ≤ G.off j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : v = j
      · subst j; omega
      exact Nat.le_trans (ih (by omega) (by omega)) (h.2.2.2.2.2.1 j (List.mem_range.mpr b))
  have := mono G.numVerts e (Nat.le_refl _)
  have := (mem_edges.mp u).2
  have := h.2.2.2.2.1
  have hi : i < G.dst.size := by omega
  apply h.2.2.2.2.2.2
  simp only [val, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
#assert_std_axioms ParityGame.closed

/-! ## Ordered dominions -/

abbrev Forces (G : ParityGame) (S : List Nat) (p : Bool) (v : Nat) (Q : Nat → Prop) :=
  if G.own v = p then ∃ w ∈ G.adj v, w ∈ S ∧ Q w
  else ∀ w ∈ G.adj v, w ∈ S → Q w

private theorem liftMoves {P Q : Nat → Prop} (h : Forces G T p v P)
    (sub : T ⊆ S) (inside : ∀ w, P w → Q w)
    (outside : G.own v ≠ p → ∀ w ∈ G.adj v, w ∈ S → w ∉ T → Q w) :
    Forces G S p v Q := by
  unfold Forces at *
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    obtain ⟨w,a,b,c⟩ := h
    exact ⟨w,a,sub b,inside w c⟩
  rw [ite_eq_right e]
  intro w a b
  by_cases t : w ∈ T
  · exact inside w (h w a t)
  exact outside e w a b t

private theorem mapMoves {P Q : Nat → Prop} (h : Forces G S p v P)
    (f : ∀ w, P w → Q w) : Forces G S p v Q :=
  liftMoves h (fun _ a => a) f (fun _ _ _ a b => absurd a b)

abbrev Jump (G : ParityGame) (p : Bool) (L : List Nat) (v w : Nat) :=
  w ∈ L ∧ (L.idxOf v < L.idxOf w ∨
    side (G.pr v) = p ∧ ∀ k ∈ L, L.idxOf w ≤ L.idxOf k → L.idxOf k ≤ L.idxOf v → G.pr k ≤ G.pr v)

def Good (G : ParityGame) (S : List Nat) (p : Bool) (L : List Nat) : Prop :=
  ∀ v ∈ L, Forces G S p v (Jump G p L v)

private theorem jumpAppend (e : v ∈ U) (g : Jump G p U v w) :
    Jump G p (U++V) v w := by
  have := List.idxOf_lt_length_of_mem e
  refine ⟨List.mem_append_left _ g.1, ?_⟩
  rw [List.idxOf_append, ite_eq_left e, List.idxOf_append, ite_eq_left g.1]
  rcases g.2 with h|⟨a,b⟩
  · exact .inl h
  refine .inr ⟨a,fun k _ l r => ?_⟩
  rw [List.idxOf_append] at l r
  split at l <;> rename_i t
  · rw [ite_eq_left t] at r; exact b k t l r
  rw [ite_eq_right t] at r; omega

private theorem jumpPrepend (d : ∀ a ∈ V, a ∉ U) (e : v ∈ V) (g : Jump G p V v w) :
    Jump G p (U++V) v w := by
  refine ⟨List.mem_append_right _ g.1, ?_⟩
  rw [List.idxOf_append, ite_eq_right (d _ e), List.idxOf_append, ite_eq_right (d _ g.1)]
  rcases g.2 with h|⟨a,b⟩
  · exact .inl (by omega)
  refine .inr ⟨a,fun k hk l r => ?_⟩
  rw [List.idxOf_append] at l r
  split at l <;> rename_i t
  · have := List.idxOf_lt_length_of_mem t; omega
  rw [ite_eq_right t] at r
  exact b k ((List.mem_append.mp hk).resolve_left t) (by omega) (by omega)

private def rest (S B : List Nat) := S.filter fun v => decide (v ∉ B)

private theorem rest_mem : v ∈ rest S B ↔ v ∈ S ∧ v ∉ B := by simp [rest]

private theorem shorter (nd : S.Nodup) (sub : B ⊆ S) (ne : B ≠ []) :
    (rest S B).length < S.length := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil B ne
  have dn : (v :: rest S B).Nodup := List.nodup_cons.mpr
    ⟨fun h => (rest_mem.mp h).2 hv, nd.filter _⟩
  apply dn.length_le_of_subset
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  · exact sub hv
  exact (rest_mem.mp h).1

private theorem joinLeft (h : Good G (rest S B) p U) (sub : U ⊆ rest S B)
    (e : v ∈ U) : Forces G S p v (Jump G p (U++B) v) := by
  apply liftMoves (h v e) (fun _ a => (rest_mem.mp a).1) (fun _ => jumpAppend e)
  intro _ w _ a b
  have t : w ∈ B := Decidable.byContradiction fun n => b (rest_mem.mpr ⟨a,n⟩)
  have z : w ∉ U := fun f => (rest_mem.mp (sub f)).2 t
  refine ⟨List.mem_append_right _ t,.inl ?_⟩
  rw [List.idxOf_append, ite_eq_left e, List.idxOf_append, ite_eq_right z]
  have := List.idxOf_lt_length_of_mem e
  omega

private def draws (G : ParityGame) (S : List Nat) (p : Bool) (B : List Nat) (v : Nat) :=
  decide (v ∉ B ∧ Forces G S p v (· ∈ B))

private structure Basin (G : ParityGame) (S : List Nat) (p : Bool)
    (seed B : List Nat) : Prop where
  nd : B.Nodup
  sub : B ⊆ S
  incl : seed ⊆ B
  good : ∀ v ∈ B, v ∉ seed → Forces G S p v (Jump G p B v)
  stop : ∀ v ∈ rest S B, G.own v = p → ∀ w ∈ G.adj v, w ∈ S → w ∉ B

private def attract (G : ParityGame) (S : List Nat) (p : Bool) (nd : S.Nodup)
    (B : List Nat) (dn : B.Nodup) (sub : B ⊆ S) (fuel : Nat)
    (hf : S.length ≤ B.length + fuel) :
    {T : List Nat // Basin G S p B T ∧
      (∀ v ∈ B, ∀ w, Jump G p B v w → Jump G p T v w)} := by
  match e : S.find? (draws G S p B) with
  | none =>
    refine ⟨B,⟨dn,sub,fun _ a => a,fun _ a b => absurd a b,?_⟩,fun _ _ _ g => g⟩
    intro v a o w b c t
    obtain ⟨i,j⟩ := rest_mem.mp a
    apply List.find?_eq_none.mp e v i
    apply decide_eq_true
    exact ⟨j,by unfold Forces; rw [ite_eq_left o]; exact ⟨w,b,c,t⟩⟩
  | some x =>
    have a := List.mem_of_find?_eq_some e
    have b : x ∉ B ∧ Forces G S p x (· ∈ B) := of_decide_eq_true (List.find?_some (p := draws G S p B) e)
    have nd' := List.nodup_cons.mpr (And.intro b.1 dn)
    have sub' : x::B ⊆ S := List.cons_subset.mpr ⟨a,sub⟩
    have lt := nd'.length_le_of_subset sub'
    match fuel with
    | 0 => exact False.elim (by simp only [List.length_cons] at lt; omega)
    | f+1 =>
      let r := attract G S p nd (x::B) nd' sub' f (by simp only [List.length_cons]; omega)
      have z := r.property.1
      refine ⟨r.val,⟨z.nd,z.sub,fun _ h => z.incl (List.mem_cons_of_mem x h),?_,z.stop⟩,?_⟩
      · intro v h m
        by_cases vx : v = x
        · subst v
          apply mapMoves b.2
          intro w hw
          apply r.property.2 x List.mem_cons_self w
          have xw : x ≠ w := fun eq => b.1 (eq.symm ▸ hw)
          exact ⟨List.mem_cons_of_mem _ hw,.inl (by simp [List.idxOf_cons,xw])⟩
        exact z.good v h (by simp [vx,m])
      · intro v h w g
        apply r.property.2 _ (List.mem_cons_of_mem x h) w
        exact jumpPrepend (U := [x]) (fun y hy t => b.1 ((List.mem_singleton.mp t) ▸ hy)) h g
termination_by fuel
#assert_std_axioms attract

private structure Split (G : ParityGame) (S : List Nat) (p : Bool) (U V : List Nat) : Prop where
  nd : (U++V).Nodup
  cover : ∀ v, v ∈ S ↔ v ∈ U ∨ v ∈ V
  left : Good G S p U
  right : Good G S (!p) V

private abbrev Solution (G : ParityGame) (S : List Nat) :=
  {W : Bool → List Nat // ∀ p, Split G S p (W p) (W (!p))}

private def orient (h : Split G S p U V) : Solution G S := by
  refine ⟨fun q => if q = p then U else V, ?_⟩
  intro q
  by_cases e : q = p
  · subst q; simpa using h
  have f : q = (!p) := by cases q <;> cases p <;> simp at e ⊢
  subst q
  simp only [Bool.not_not, Bool.not_eq_self, ↓reduceIte]
  obtain ⟨u,t,d⟩ := List.nodup_append.mp h.nd
  refine ⟨List.nodup_append.mpr ⟨t,u,?_⟩,fun v => (h.cover v).trans or_comm,h.right,?_⟩
  · intro a ha b hb e
    exact d b hb a ha e.symm
  simpa using h.left

private theorem escape {D : List Nat} (a : Basin G S p D B)
    (sub : V ⊆ rest S B) (g : Good G (rest S B) (!p) V) :
    Good G S (!p) V := by
  intro v e
  apply liftMoves (g v e) (fun _ h => (rest_mem.mp h).1) (fun _ h => h)
  intro o w m t f
  have z : G.own v = p := by revert o; cases G.own v <;> cases p <;> decide
  exact False.elim (f (rest_mem.mpr ⟨t,a.stop v (sub e) z w m t⟩))

private theorem paste {D : List Nat} (a : Basin G S p D B)
    (g : Good G S p B) (s : Split G (rest S B) p U V) :
    Split G S p (U++B) V := by
  have su : U ⊆ rest S B := fun _ e => (s.cover _).mpr (.inl e)
  have sv : V ⊆ rest S B := fun _ e => (s.cover _).mpr (.inr e)
  have d (x : Nat) (e : x ∈ B) : x ∉ U := fun h => (rest_mem.mp (su h)).2 e
  obtain ⟨u,t,f⟩ := List.nodup_append.mp s.nd
  refine ⟨?_,?_,?_,escape a sv s.right⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨u,a.nd,?_⟩,t,?_⟩
    · intro x hx y hy eq
      subst y; exact d x hy hx
    intro x hx y hy eq
    subst y
    rcases List.mem_append.mp hx with h|h
    · exact f _ h _ hy rfl
    exact (rest_mem.mp (sv hy)).2 h
  · intro v
    rw [List.mem_append]
    have eq := (rest_mem (v := v)).symm.trans (s.cover v)
    have z : v ∈ B → v ∈ S := fun h => a.sub h
    grind
  intro v e
  rcases List.mem_append.mp e with h|h
  · exact joinLeft s.left su h
  exact mapMoves (g v h) (fun _ => jumpPrepend d h)

private def greatest (G : ParityGame) (S : List Nat) (ne : S ≠ []) :
    {x : Nat // x ∈ S ∧ ∀ y ∈ S, G.pr y ≤ G.pr x} := by
  match S with
  | [] => contradiction
  | x::xs =>
    match t : xs with
    | [] => exact ⟨x,by simp⟩
    | y::ys =>
      let a := greatest G (y::ys) (by simp)
      by_cases h : G.pr a.val ≤ G.pr x
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl|u
        · omega
        · exact Nat.le_trans (a.property.2 v u) h
      · refine ⟨a.val,List.mem_cons_of_mem _ a.property.1,?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl|u
        · omega
        · exact a.property.2 v u
termination_by S.length

private def leading (G : ParityGame) (S : List Nat) (x : Nat) :=
  if ∃ w ∈ G.adj x, w ∈ S then side (G.pr x) else !(G.own x)

private theorem finish {x : Nat} (_e : x ∈ S) (mx : ∀ y ∈ S, G.pr y ≤ G.pr x)
    (lead : p = leading G S x) (a : Basin G S p [x] B)
    (s : Split G (rest S B) p U []) :
    Split G S p (U++B) [] := by
  have su : U ⊆ rest S B := fun _ h => (s.cover _).mpr (.inl h)
  have d (v : Nat) (h : v ∈ B) : v ∉ U := fun f => (rest_mem.mp (su f)).2 h
  have all (v : Nat) : v ∈ S ↔ v ∈ U++B := by
    rw [List.mem_append]
    have eq := (rest_mem (v := v)).symm.trans (s.cover v)
    have z : v ∈ B → v ∈ S := fun h => a.sub h
    simp only [List.not_mem_nil, or_false] at eq
    grind
  refine ⟨?_,fun v => by simpa using all v,?_,fun _ h => absurd h List.not_mem_nil⟩
  · simp only [List.append_nil] at *
    exact List.nodup_append.mpr ⟨by simpa using s.nd,a.nd,
      fun _ h _ g eq => d _ g (eq ▸ h)⟩
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · exact joinLeft s.left su h
  by_cases vx : v = x
  · subst v
    unfold leading at lead
    split at lead <;> rename_i z
    · have j (w : Nat) (hw : w ∈ S) : Jump G p (U++B) x w :=
        ⟨(all w).mp hw,.inr ⟨lead.symm,fun k hk _ _ => mx k ((all k).mpr hk)⟩⟩
      unfold Forces
      split
      · obtain ⟨w,b,c⟩ := z
        exact ⟨w,b,c,j w c⟩
      exact fun w _ c => j w c
    unfold Forces
    rw [ite_eq_right (by simp [lead])]
    exact fun w b c => False.elim (z ⟨w,b,c⟩)
  exact mapMoves (a.good v h (by simp [vx])) (fun _ => jumpPrepend d h)

private def solveStep (G : ParityGame) (S : List Nat) (nd : S.Nodup) (f : Nat)
    (smaller : ∀ (T : List Nat), T.Nodup → T.length ≤ f → Solution G T)
    (hf : S.length ≤ f+1) : Solution G S := by
  by_cases ne : S = []
  · subst S
    exact ⟨fun _ => [],fun _ => ⟨by simp,by simp,by simp [Good],by simp [Good]⟩⟩
  let x := greatest G S ne
  let p := leading G S x.val
  let a := attract G S p nd [x.val] (by simp) (by intro y hy; rw [List.mem_singleton.mp hy]; exact x.property.1)
    S.length (Nat.le_add_left _ _)
  have u := a.property.1
  have ea : x.val ∈ a.val := u.incl List.mem_cons_self
  have lt := shorter nd u.sub (List.ne_nil_of_mem ea)
  let r := smaller (rest S a.val) (nd.filter _) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hf))
  have s := r.property p
  by_cases z : r.val (!p) = []
  · rw [z] at s
    exact orient (finish x.property.1 x.property.2 rfl u s)
  have sub : r.val (!p) ⊆ rest S a.val := fun _ h => (s.cover _).mpr (.inr h)
  have g := escape u sub s.right
  let b := attract G S (!p) nd (r.val (!p)) (List.nodup_append.mp s.nd).2.1
    (fun _ h => (rest_mem.mp (sub h)).1) S.length (Nat.le_add_left _ _)
  have t := b.property.1
  have nb : b.val ≠ [] := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ z
    exact List.ne_nil_of_mem (t.incl hv)
  have lt' := shorter nd t.sub nb
  let r' := smaller (rest S b.val) (nd.filter _) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt' hf))
  refine orient (paste t ?_ (r'.property (!p)))
  intro v hv
  by_cases e : v ∈ r.val (!p)
  · exact mapMoves (g v e) (b.property.2 v e)
  exact t.good v hv e

private def zielonka (G : ParityGame) (S : List Nat) (nd : S.Nodup) (fuel : Nat)
    (hf : S.length ≤ fuel) : Solution G S :=
  match fuel with
  | 0 => by
    have z : S = [] := List.length_eq_zero_iff.mp (by omega)
    subst S
    exact ⟨fun _ => [],fun _ => ⟨by simp,by simp,by simp [Good],by simp [Good]⟩⟩
  | f+1 => solveStep G S nd f (fun T d => zielonka G T d f) hf
#assert_std_axioms zielonka

/-! ## Linear verification -/

variable {C : SinglePermCert}

def scatter (C : SinglePermCert) (n : Nat) : Nat → Array Nat
  | 0 => Array.replicate n n
  | i+1 => (scatter C n i).setIfInBounds (C.r i) i

private theorem scatter_size (C : SinglePermCert) (n i : Nat) : (scatter C n i).size = n := by
  induction i <;> simp [scatter, *]

def inverse (G : ParityGame) (C : SinglePermCert) := scatter C G.numVerts G.numVerts

def priorities (G : ParityGame) (C : SinglePermCert) :=
  let inv := inverse G C
  Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)

theorem priorities_size : (priorities G C).size = G.numVerts := Array.size_ofFn

def evenCount (G : ParityGame) (C : SinglePermCert) :=
  (G.verts.filter fun v => !(C.w v)).length

abbrev Legal (G : ParityGame) (C : SinglePermCert) (L : Array Nat) (v w : Nat) :=
  C.w w = C.w v ∧ (C.r v < C.r w ∨ side (G.pr v) = C.w v ∧ val L (C.r v) ≤ C.r w)

abbrev Local (G : ParityGame) (C : SinglePermCert) (inv L : Array Nat) (cut v : Nat) :=
  C.r v < G.numVerts ∧ val inv (C.r v) = v ∧
  C.w v = decide (cut ≤ C.r v) ∧ C.move v < G.numVerts ∧
  (if G.own v = C.w v then C.move v ∈ G.adj v ∧ Legal G C L v (C.move v)
   else ∀ w ∈ G.adj v, Legal G C L v w)

abbrev Sized (G : ParityGame) (C : SinglePermCert) :=
  C.win.size = G.numVerts ∧ C.choice.size = G.numVerts ∧ C.rank.size = G.numVerts

def bounds (G : ParityGame) (C : SinglePermCert) := monotoneLeftBound (priorities G C)

/-- The inverse is shared between the priority gather and the row check. -/
def checkParitySinglePerm (G : ParityGame) (C : SinglePermCert) : Bool :=
  if G.WF ∧ Sized G C then
    let inv := inverse G C
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    let L := monotoneLeftBound A
    let cut := evenCount G C
    G.verts.all fun v => decide (Local G C inv L cut v)
  else false

theorem check_iff : checkParitySinglePerm G C = true ↔
    G.WF ∧ Sized G C ∧ ∀ v, v < G.numVerts →
      Local G C (inverse G C) (bounds G C) (evenCount G C) v := by
  simp only [checkParitySinglePerm, bounds, monotoneLeftBound, priorities, ParityGame.verts]
  split <;> rename_i h
  · simp only [List.all_eq_true,List.mem_range]
    exact ⟨fun r => ⟨h.1,h.2,fun v e => of_decide_eq_true (r v e)⟩,
      fun t v e => decide_eq_true (t.2.2 v e)⟩
  · exact ⟨fun a => by contradiction,fun t => False.elim (h ⟨t.1,t.2.1⟩)⟩
#assert_std_axioms check_iff

theorem readPr (e : C.r v < G.numVerts) (h : val (inverse G C) (C.r v) = v) :
    val (priorities G C) (C.r v) = G.pr v := by
  unfold priorities
  rw [show val (Array.ofFn fun i : Fin G.numVerts => G.pr (val (inverse G C) i)) (C.r v) =
    G.pr (val (inverse G C) (C.r v)) by simp [val,e], h]

private theorem bound_iff (e : C.r v < G.numVerts) (h : val (inverse G C) (C.r v) = v)
    {j : Nat} (hj : j ≤ C.r v) :
    val (bounds G C) (C.r v) ≤ j ↔
    ∀ k, j ≤ k → k ≤ C.r v → val (priorities G C) k ≤ G.pr v := by
  have b := (stack_spec (priorities G C)).2 (C.r v) (by rw [priorities_size]; exact e)
  rw [← readPr e h]
  exact b.iff hj

theorem rank_injective (h : checkParitySinglePerm G C = true) (a : v < G.numVerts)
    (b : w < G.numVerts) (e : C.r v = C.r w) : v = w := by
  have r := (check_iff.mp h).2.2
  exact (r v a).2.1.symm.trans ((congrArg (val (inverse G C)) e).trans (r w b).2.1)
#assert_std_axioms rank_injective

theorem scatter_read (f : ∀ i, i < G.numVerts → C.r i < G.numVerts)
    (inj : ∀ i, i < G.numVerts → ∀ j, j < G.numVerts → C.r i = C.r j → i = j)
    (n : Nat) (hn : n ≤ G.numVerts) (e : v < n) :
    val (scatter C G.numVerts n) (C.r v) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold val
    rw [scatter, Array.getElem?_setIfInBounds]
    split
    · rename_i t
      have := inj n hn v (by omega) t
      rw [scatter_size, ite_eq_left (f n hn)]
      exact this
    · rename_i t
      have : n ≠ v := fun h => t (congrArg C.r h)
      exact ih (by omega) (by omega)

private def color (V : List Nat) (x : Nat) := decide (x ∈ V)

private abbrev AcceptMove (G : ParityGame) (U V : List Nat) (v w : Nat) :=
  color V w = color V v ∧ Jump G (color V v) (U++V) v w

private def pick (G : ParityGame) (U V : List Nat) (v : Nat) :=
  if G.own v = color V v then
    ((G.adj v).find? (fun w => decide (AcceptMove G U V v w))).getD 0
  else 0

private def encode (G : ParityGame) (U V : List Nat) : SinglePermCert :=
  ⟨Array.ofFn fun v : Fin G.numVerts => color V v,
   Array.ofFn fun v : Fin G.numVerts => pick G U V v,
   Array.ofFn fun v : Fin G.numVerts => (U++V).idxOf v.val⟩

private theorem encode_spec (G : ParityGame) (U V : List Nat) (e : v < G.numVerts) :
    (encode G U V).w v = color V v ∧ (encode G U V).move v = pick G U V v ∧
    (encode G U V).r v = (U++V).idxOf v := by
  simp [SinglePermCert.w,SinglePermCert.move,SinglePermCert.r,encode,val,e]

private theorem Split.moves (s : Split G G.verts false U V) (e : v < G.numVerts) :
    Forces G G.verts (color V v) v (AcceptMove G U V v) := by
  have d (x : Nat) (h : x ∈ U) : x ∉ V := fun g => (List.nodup_append.mp s.nd).2.2 _ h _ g rfl
  rcases (s.cover v).mp (List.mem_range.mpr e) with h|h
  · have z : color V v = false := by simp [color,d _ h]
    rw [z]
    apply mapMoves (s.left v h)
    intro w t
    unfold AcceptMove
    rw [z]
    exact ⟨by simp [color,d _ t.1],jumpAppend h t⟩
  · have z : color V v = true := by simp [color,h]
    rw [z]
    apply mapMoves (s.right v h)
    intro w t
    unfold AcceptMove
    rw [z]
    exact ⟨by simp [color,t.1],jumpPrepend (fun x f g => d x g f) h t⟩

private theorem encode_checked (wf : G.WF) (s : Split G G.verts false U V) :
    checkParitySinglePerm G (encode G U V) = true := by
  let C := encode G U V
  let L := U++V
  have perm : G.verts.Perm L := (List.perm_ext_iff_of_nodup List.nodup_range s.nd).mpr
    fun x => (s.cover x).trans List.mem_append.symm
  have size : L.length = G.numVerts := by rw [← perm.length_eq]; simp [ParityGame.verts]
  have mem (v : Nat) : v < G.numVerts ↔ v ∈ L := List.mem_range.symm.trans perm.mem_iff
  have rank (v : Nat) (e : v < G.numVerts) : C.r v = L.idxOf v := (encode_spec G U V e).2.2
  have rng (v : Nat) (e : v < G.numVerts) : C.r v < G.numVerts := by
    rw [rank v e, ← size]
    exact List.idxOf_lt_length_of_mem ((mem v).mp e)
  have inv (v : Nat) (e : v < G.numVerts) : val (inverse G C) (C.r v) = v := by
    apply scatter_read rng _ _ (Nat.le_refl _) e
    intro i hi j hj eq
    rw [rank i hi, rank j hj] at eq
    have u := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem i).mp hi))
    have t := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem j).mp hj))
    simp only [eq] at u
    exact u.symm.trans t
  have cut : evenCount G C = U.length := by
    have eq : L.filter (fun v => !(C.w v)) = U := by
      unfold L
      rw [List.filter_append]
      have u : U.filter (fun v => !(C.w v)) = U := by
        apply List.filter_eq_self.mpr
        intro x a
        have h := (mem x).mpr (List.mem_append_left _ a)
        have z : x ∉ V := fun b => (List.nodup_append.mp s.nd).2.2 _ a _ b rfl
        simp [C,(encode_spec G U V h).1,color,z]
      have t : V.filter (fun v => !(C.w v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x a
        have h := (mem x).mpr (List.mem_append_right _ a)
        simp [C,(encode_spec G U V h).1,color,a]
      rw [u,t,List.append_nil]
    exact (perm.filter _).length_eq.trans (congrArg List.length eq)
  refine check_iff.mpr ⟨wf,by simp [Sized,encode],?_⟩
  intro v e
  have a : C.w v = color V v := (encode_spec G U V e).1
  have b : C.move v = pick G U V v := (encode_spec G U V e).2.1
  have legal (w : Nat) (h : AcceptMove G U V v w) : Legal G C (bounds G C) v w := by
    have hw := (mem w).mpr h.2.1
    refine ⟨((encode_spec G U V hw).1.trans h.1).trans a.symm,?_⟩
    by_cases z : C.r v < C.r w
    · exact .inl z
    have f := h.2.2.resolve_left (by rw [rank v e,rank w hw] at z; exact z)
    refine .inr ⟨f.1.trans a.symm,(bound_iff (rng v e) (inv v e) (Nat.le_of_not_lt z)).mpr ?_⟩
    intro k l r
    have := rng v e
    have hk : k < L.length := by omega
    have hm := List.getElem_mem (l := L) hk
    have x := (mem _).mpr hm
    have y : C.r L[k] = k := (rank _ x).trans (s.nd.idxOf_getElem k hk)
    rw [← y,readPr (rng _ x) (inv _ x)]
    apply f.2 _ hm
    · change L.idxOf w ≤ L.idxOf L[k]
      rw [← rank w hw,← rank _ x,y]; exact l
    · change L.idxOf L[k] ≤ L.idxOf v
      rw [← rank v e,← rank _ x,y]; exact r
  change Local G C _ _ _ _
  refine ⟨rng v e,inv v e,?_,?_⟩
  · rw [a,cut,rank v e]
    unfold L
    rw [List.idxOf_append]
    split <;> rename_i h
    · have z : v ∉ V := fun b => (List.nodup_append.mp s.nd).2.2 _ h _ b rfl
      simp [color,z,Nat.not_le_of_lt (List.idxOf_lt_length_of_mem h)]
    · have z := ((s.cover v).mp (List.mem_range.mpr e)).resolve_left h
      simp [color,z]
  have m := s.moves e
  unfold Forces at m
  rw [a,b]
  unfold pick
  split <;> rename_i o
  · rw [ite_eq_left o] at m
    cases he : (G.adj v).find? (fun w => decide (AcceptMove G U V v w)) with
    | none =>
      obtain ⟨w,hw,_,g⟩ := m
      exact False.elim (List.find?_eq_none.mp he w hw (decide_eq_true g))
    | some w =>
      have hw := List.mem_of_find?_eq_some he
      have g := of_decide_eq_true (List.find?_some (p := fun y => decide (AcceptMove G U V v y)) he)
      exact ⟨ParityGame.closed wf e hw,hw,legal w g⟩
  · rw [ite_eq_right o] at m
    exact ⟨by omega,fun w hw => legal w (m w hw (List.mem_range.mpr (ParityGame.closed wf e hw)))⟩

def solveParityCertifying (G : ParityGame) : SinglePermCert :=
  let r := zielonka G G.verts List.nodup_range G.verts.length (Nat.le_refl _)
  encode G (r.val false) (r.val true)

theorem solveParityCertifying_complete (wf : G.WF) :
    checkParitySinglePerm G (solveParityCertifying G) = true := by
  let r := zielonka G G.verts List.nodup_range G.verts.length (Nat.le_refl _)
  exact encode_checked wf (r.property false)
#assert_std_axioms solveParityCertifying_complete

/-! ## Plays and the rank barrier -/

/-- The other player may take any legal edge. -/
def Step (G : ParityGame) (C : SinglePermCert) (p : Bool) (v w : Nat) : Prop :=
  w ∈ G.adj v ∧ (G.own v = p → w = C.move v)

def Region (G : ParityGame) (C : SinglePermCert) (p : Bool) (v : Nat) : Prop :=
  v < G.numVerts ∧ C.w v = p

theorem positional_move (h : checkParitySinglePerm G C = true) (e : Region G C p v)
    (o : G.own v = p) : C.move v ∈ G.adj v := by
  have m := ((check_iff.mp h).2.2 v e.1).2.2.2.2
  rw [ite_eq_left (o.trans e.2.symm)] at m
  exact m.1
#assert_std_axioms positional_move

theorem active (h : checkParitySinglePerm G C = true) (e : Region G C p v)
    (s : Step G C p v w) : Region G C p w ∧
      (C.r v < C.r w ∨ side (G.pr v) = p ∧
       ∀ k, k < G.numVerts → C.r w ≤ C.r k → C.r k ≤ C.r v → G.pr k ≤ G.pr v) := by
  obtain ⟨wf,_,r⟩ := check_iff.mp h
  obtain ⟨a,b,_,_,m⟩ := r v e.1
  have l : Legal G C (bounds G C) v w := by
    split at m <;> rename_i t
    · rw [s.2 (t.trans e.2)]; exact m.2
    exact m w s.1
  refine ⟨⟨ParityGame.closed wf e.1 s.1,l.1.trans e.2⟩,?_⟩
  by_cases f : C.r v < C.r w
  · exact .inl f
  obtain ⟨u,q⟩ := l.2.resolve_left f
  refine .inr ⟨u.trans e.2,fun k hk x y => ?_⟩
  rw [← readPr (r k hk).1 (r k hk).2.1]
  exact (bound_iff a b (Nat.le_of_not_lt f)).mp q _ x y
#assert_std_axioms active

def Limsup (G : ParityGame) (π : Nat → Nat) (x : Nat) :=
  (∀ N, ∃ k, N ≤ k ∧ G.pr (π k) = x) ∧ ∃ N, ∀ k, N ≤ k → G.pr (π k) ≤ x

theorem region_closed (h : checkParitySinglePerm G C = true) {π : Nat → Nat}
    (e : Region G C p (π 0)) (s : ∀ i, Step G C p (π i) (π (i+1))) (k : Nat) :
    Region G C p (π k) := by
  induction k with
  | zero => exact e
  | succ i ih => exact (active h ih (s i)).1
#assert_std_axioms region_closed

/-- Once a wrong-parity maximum is visited, no future edge can cross its
rank from the right without visiting a strictly higher priority. -/
theorem rank_barrier (h : checkParitySinglePerm G C = true) {π : Nat → Nat}
    (e : Region G C p (π 0)) (s : ∀ i, Step G C p (π i) (π (i+1))) (j : Nat)
    (bad : side (G.pr (π j)) ≠ p) (mx : ∀ k, j ≤ k → G.pr (π k) ≤ G.pr (π j))
    (i : Nat) (lt : j < i) : C.r (π j) < C.r (π i) := by
  have reg := region_closed h e s
  induction i with
  | zero => omega
  | succ i ih =>
    have r : C.r (π j) ≤ C.r (π i) := by
      by_cases z : j = i
      · subst i; omega
      exact Nat.le_of_lt (ih (by omega))
    rcases (active h (reg i) (s i)).2 with f|⟨a,d⟩
    · omega
    apply Nat.lt_of_not_ge
    intro t
    have eq := Nat.le_antisymm (mx i (by omega)) (d _ (reg j).1 t r)
    exact bad (eq ▸ a)
#assert_std_axioms rank_barrier

theorem limsup_winner (h : checkParitySinglePerm G C = true) {π : Nat → Nat}
    (e : Region G C p (π 0)) (s : ∀ i, Step G C p (π i) (π (i+1)))
    {x : Nat} (l : Limsup G π x) : side x = p := by
  obtain ⟨inf,N,mx⟩ := l
  apply Decidable.byContradiction
  intro bad
  have many (n : Nat) : ∃ i, N ≤ i ∧ G.pr (π i) = x ∧ n ≤ C.r (π i) := by
    induction n with
    | zero =>
      obtain ⟨i,a,b⟩ := inf N
      exact ⟨i,a,b,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨j,a,b,c⟩ := ih
      obtain ⟨i,d,f⟩ := inf (j+1)
      have := rank_barrier h e s j (by rw [b]; exact bad)
        (fun k hk => by rw [b]; exact mx k (by omega)) i d
      exact ⟨i,by omega,f,by omega⟩
  obtain ⟨i,_,_,f⟩ := many G.numVerts
  exact Nat.not_le_of_gt (((check_iff.mp h).2.2 _ (region_closed h e s i).1).1) f
#assert_std_axioms limsup_winner

theorem cycle_max (h : checkParitySinglePerm G C = true) (c : List Nat)
    (pos : 0 < c.length) (e : Region G C p c[0])
    (s : ∀ (i : Nat) (hi : i < c.length),
      Step G C p c[i] (c[(i+1)%c.length]'(Nat.mod_lt _ pos)))
    (j : Nat) (hj : j < c.length) (mx : ∀ v ∈ c, G.pr v ≤ G.pr c[j]) :
    side (G.pr c[j]) = p := by
  let π (k : Nat) := c[k%c.length]'(Nat.mod_lt _ pos)
  apply limsup_winner h (π := π)
  · simpa [π] using e
  · intro i
    unfold π
    have := s (i%c.length) (Nat.mod_lt _ pos)
    simpa only [Nat.mod_add_mod] using this
  · refine ⟨fun N => ⟨j+c.length*N,?_,?_⟩, 0, fun k _ => mx _ (List.getElem_mem _)⟩
    · have := Nat.le_mul_of_pos_left N pos
      omega
    · simp [π,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
#assert_std_axioms cycle_max

/-- Both positional strategies, with no totality hypothesis on the graph. -/
theorem positional_determinacy (wf : G.WF) :
    ∃ C, checkParitySinglePerm G C = true ∧ ∀ p,
      (∀ v, Region G C p v → G.own v = p → C.move v ∈ G.adj v) ∧
      (∀ v w, Region G C p v → Step G C p v w → Region G C p w) ∧
      (∀ π : Nat → Nat, Region G C p (π 0) → (∀ i, Step G C p (π i) (π (i+1))) →
        ∀ x, Limsup G π x → side x = p) := by
  have h := solveParityCertifying_complete wf
  exact ⟨_,h,fun _ => ⟨fun _ => positional_move h,fun _ _ e s => (active h e s).1,
    fun _ e s _ => limsup_winner h e s⟩⟩
#assert_std_axioms positional_determinacy

/-! ## Work in the row-access model

Charge one scatter (including counters and offset validation), one gather
and one local row per vertex, one destination validation and one transition
test per edge, and one operation per stack insertion or removal. This is a
word-RAM row count. It does not count individual machine instructions.
-/

private def scanRows (G : ParityGame) (f : Nat → Bool) : Nat → Bool × Nat
  | 0 => (true,0)
  | i+1 =>
    let r := scanRows G f i
    (r.1 && f i,r.2 + 1 + (G.off (i+1)-G.off i))

private theorem rows_spec (wf : G.WF) (f : Nat → Bool) (i : Nat) (e : i ≤ G.numVerts) :
    ((scanRows G f i).1 = true ↔ ∀ v, v < i → f v = true) ∧
    (scanRows G f i).2 = i + G.off i := by
  induction i with
  | zero => simp [scanRows,wf.2.2.2.1]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have := wf.2.2.2.2.2.1 i (List.mem_range.mpr e)
    simp only [scanRows,Bool.and_eq_true,a,b]
    refine ⟨⟨fun ⟨u,t⟩ v h => ?_,fun g => ⟨fun v h => g v (by omega),g i (by omega)⟩⟩,by omega⟩
    by_cases eq : v = i
    · subst v; exact t
    exact u v (by omega)

def checkParitySinglePermCounted (G : ParityGame) (C : SinglePermCert) : Bool × Nat :=
  if G.WF ∧ Sized G C then
    let inv := inverse G C
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    let st := sweep A A.size
    let cut := evenCount G C
    let rows := scanRows G (fun v => decide (Local G C inv st.out cut v)) G.numVerts
    (rows.1,G.numVerts + G.dst.size + A.size + st.ops + rows.2)
  else (false,G.numVerts + G.dst.size)

theorem linear_cost (G : ParityGame) (C : SinglePermCert) :
    (checkParitySinglePermCounted G C).1 = checkParitySinglePerm G C ∧
    (checkParitySinglePermCounted G C).2 ≤ 5*G.numVerts + 2*G.dst.size := by
  unfold checkParitySinglePermCounted checkParitySinglePerm
  split <;> rename_i h
  · let f := fun v => decide (Local G C (inverse G C) (bounds G C) (evenCount G C) v)
    obtain ⟨a,b⟩ := rows_spec h.1 f G.numVerts (Nat.le_refl _)
    constructor
    · change (scanRows G f G.numVerts).1 = G.verts.all f
      exact Bool.eq_iff_iff.mpr (by rw [a]; simp [ParityGame.verts,List.all_eq_true])
    change G.numVerts + G.dst.size + (priorities G C).size +
      (sweep (priorities G C) (priorities G C).size).ops + (scanRows G f G.numVerts).2 ≤ _
    rw [b,h.1.2.2.2.2.1]
    have := (stack_operations (priorities G C)).2
    have := priorities_size (G := G) (C := C)
    omega
  exact ⟨rfl,by dsimp; omega⟩
#assert_std_axioms linear_cost

/-! ## Agreement of certificates -/

private theorem finite_limsup (π : Nat → Nat) (b : Nat)
    (bound : ∃ N, ∀ k, N ≤ k → G.pr (π k) ≤ b) : ∃ x, Limsup G π x := by
  classical
  induction b with
  | zero =>
    obtain ⟨N,h⟩ := bound
    refine ⟨0,fun n => ⟨max n N,by omega,?_⟩,N,h⟩
    have := h (max n N) (by omega)
    omega
  | succ b ih =>
    by_cases h : ∀ n, ∃ k, n ≤ k ∧ G.pr (π k) = b+1
    · exact ⟨_,h,bound⟩
    obtain ⟨n,f⟩ := Classical.not_forall.mp h
    obtain ⟨N,g⟩ := bound
    apply ih
    refine ⟨max n N,fun k hk => ?_⟩
    have := g k (by omega)
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne this (fun e => f ⟨k,by omega,e⟩))

private theorem finite_bound (G : ParityGame) (n : Nat) :
    ∃ b, ∀ v, v < n → G.pr v ≤ b := by
  induction n with
  | zero => exact ⟨0,fun v h => by omega⟩
  | succ n ih =>
    obtain ⟨b,g⟩ := ih
    refine ⟨max b (G.pr n),fun v h => ?_⟩
    by_cases e : v = n
    · subst v; omega
    have := g v (by omega)
    omega

/-- A positional winning strategy on a closed set containing the start.
No references to ranks, certificates or an algorithm occur in this predicate. -/
def Wins (G : ParityGame) (p : Bool) (v : Nat) :=
  ∃ (σ : Nat → Nat) (R : Nat → Prop), R v ∧
    (∀ u, R u → u < G.numVerts) ∧
    (∀ u, R u → G.own u = p → σ u ∈ G.adj u) ∧
    (∀ u w, R u → w ∈ G.adj u → (G.own u = p → w = σ u) → R w) ∧
    (∀ π : Nat → Nat, π 0 = v →
      (∀ k, π (k+1) ∈ G.adj (π k) ∧ (G.own (π k) = p → π (k+1) = σ (π k))) →
      ∀ x, Limsup G π x → side x = p)

theorem winner_iff (h : checkParitySinglePerm G C = true) (e : v < G.numVerts) :
    C.w v = p ↔ Wins G p v := by
  constructor
  · intro a
    refine ⟨C.move,Region G C p,⟨e,a⟩,fun _ t => t.1,fun _ t => positional_move h t,
      fun _ _ t f z => (active h t ⟨f,z⟩).1,?_⟩
    intro π init s x y
    exact limsup_winner h (π := π) (by rw [init]; exact ⟨e,a⟩)
      (fun k => ⟨(s k).1,(s k).2⟩) y
  rintro ⟨σ,R,start,_,move,closed,win⟩
  apply Decidable.byContradiction
  intro bad
  let q := C.w v
  let next (u : Nat) := if G.own u = q then C.move u else σ u
  let π := Nat.rec (motive := fun _ => Nat) v (fun _ => next)
  have pair (u : Nat) (a : Region G C q u) (b : R u) :
      Step G C q u (next u) ∧ (G.own u = p → next u = σ u) := by
    have pq : q ≠ p := bad
    unfold next
    split <;> rename_i o
    · exact ⟨⟨positional_move h a o,fun _ => rfl⟩,fun t => False.elim (pq (o.symm.trans t))⟩
    have op : G.own u = p := by revert o pq; cases G.own u <;> cases q <;> cases p <;> decide
    exact ⟨⟨move u b op,fun t => False.elim (o t)⟩,fun _ => rfl⟩
  have reg (k : Nat) : Region G C q (π k) ∧ R (π k) := by
    induction k with
    | zero => exact ⟨⟨e,rfl⟩,start⟩
    | succ k ih =>
      have t := pair _ ih.1 ih.2
      exact ⟨(active h ih.1 t.1).1,closed _ _ ih.2 t.1.1 t.2⟩
  obtain ⟨b,bound⟩ := finite_bound G G.numVerts
  obtain ⟨x,z⟩ := finite_limsup (G := G) π b ⟨0,fun k _ => bound _ (reg k).1.1⟩
  have st (k : Nat) := pair _ (reg k).1 (reg k).2
  exact bad ((limsup_winner h (reg 0).1 (fun k => (st k).1) z).symm.trans
    (win π rfl (fun k => ⟨(st k).1.1,(st k).2⟩) x z))
#assert_std_axioms winner_iff

theorem winners_unique {D : SinglePermCert} (h : checkParitySinglePerm G C = true)
    (g : checkParitySinglePerm G D = true) (e : v < G.numVerts) : C.w v = D.w v :=
  (winner_iff h e).mpr ((winner_iff g e).mp rfl)
#assert_std_axioms winners_unique

/-! ## Absolute edge addresses and the cost of dense progress tuples -/

def selectedEdge (G : ParityGame) (C : SinglePermCert) (v : Nat) :=
  ((G.edges v).find? fun i => val G.dst i == C.move v).getD 0

theorem selectedEdge_spec (h : checkParitySinglePerm G C = true) (e : v < G.numVerts)
    (o : G.own v = C.w v) :
    G.off v ≤ selectedEdge G C v ∧ selectedEdge G C v < G.off (v+1) ∧
    val G.dst (selectedEdge G C v) = C.move v := by
  have m := positional_move h (p := C.w v) ⟨e,rfl⟩ o
  unfold selectedEdge
  cases t : (G.edges v).find? (fun i => val G.dst i == C.move v) with
  | none =>
    obtain ⟨i,a,b⟩ := List.mem_map.mp m
    exact False.elim (List.find?_eq_none.mp t i a (beq_iff_eq.mpr b))
  | some i =>
    obtain ⟨a,b⟩ := mem_edges.mp (List.mem_of_find?_eq_some t)
    exact ⟨a,b,beq_iff_eq.mp (List.find?_some (p := fun j => val G.dst j == C.move v) t)⟩
#assert_std_axioms selectedEdge_spec

/-- A descending ladder with a single absorbing even vertex. -/
def deepLadder (k : Nat) : ParityGame :=
  ⟨2*k,Array.replicate (2*k) false,Array.ofFn fun i : Fin (2*k) => i.val,
    Array.ofFn fun i : Fin (2*k+1) => i.val, Array.ofFn fun i : Fin (2*k) => i.val-1⟩

theorem deepLadder_wf (k : Nat) : (deepLadder k).WF := by
  have off (i : Nat) (h : i ≤ 2*k) : (deepLadder k).off i = i := by
    simp [ParityGame.off,val,deepLadder,show i < 2*k+1 by omega]
  refine ⟨Array.size_replicate,Array.size_ofFn,Array.size_ofFn,off 0 (by omega),
    (off _ (Nat.le_refl _)).trans Array.size_ofFn.symm,?_,?_⟩
  · intro v hv
    have e : v < 2*k := List.mem_range.mp hv
    rw [off _ (by omega),off _ e]; omega
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    simp [deepLadder] at hi ⊢
    omega
#assert_std_axioms deepLadder_wf

/-- Coordinate count for ParityProgress.Tuple (d / 2) n, stored densely
for each vertex. This measures a representation, without claiming a lower
bound on compressed measures. -/
def tupleEntries (G : ParityGame) (d : Nat) := G.numVerts * (d/2)

theorem ladder_separation (k : Nat) :
    let G := deepLadder k
    let C := solveParityCertifying G
    (∀ j, j < 2*k → G.pr j = j) ∧
    2*k / 2 = k ∧ 2 * tupleEntries G (2*k) = G.numVerts * G.numVerts ∧
    C.rank.size + C.choice.size = 2 * G.numVerts ∧ C.win.size = G.numVerts ∧
    (checkParitySinglePermCounted G C).1 = true ∧
    (checkParitySinglePermCounted G C).2 ≤ 14*G.numVerts := by
  intro G C
  have h := solveParityCertifying_complete (deepLadder_wf k)
  have sz : Sized G C := (check_iff.mp h).2.1
  have cost := linear_cost G C
  have t : G.dst.size = G.numVerts := Array.size_ofFn
  refine ⟨fun j hj => by simp [G,deepLadder,ParityGame.pr,val,hj],by omega,?_,
    by obtain ⟨_,_,_⟩ := sz; omega,sz.1,cost.1.trans h,by omega⟩
  change 2*(2*k*(2*k/2)) = 2*k*(2*k)
  rw [show 2*k/2 = k by omega, Nat.mul_left_comm]
#assert_std_axioms ladder_separation

/-- All rows pass with a constant zero left column. The unique cycle
visits 3 and 2, so its maximum is odd despite the even back-edge source. -/
#tooth missing_interval :
    let G : ParityGame := ⟨2,#[false,false],#[3,2],#[0,1,2],#[1,0]⟩
    let C : SinglePermCert := ⟨#[false,false],#[1,0],#[0,1]⟩
    G.WF ∧ Sized G C ∧ (∀ v ∈ G.verts, Local G C (inverse G C) #[0,0] 2 v) ∧
    Step G C false 0 1 ∧ Step G C false 1 0 ∧ side (max (G.pr 0) (G.pr 1)) = true ∧
    checkParitySinglePerm G C = false := by
  unfold Step
  decide

#tooth empty_row :
    let G : ParityGame := ⟨1,#[false],#[0],#[0,0],#[]⟩
    let C : SinglePermCert := ⟨#[true],#[0],#[0]⟩
    G.WF ∧ checkParitySinglePerm G C = true ∧ G.adj 0 = [] ∧ G.own 0 ≠ C.w 0 := by decide

#tooth large_address :
    let G : ParityGame := ⟨2,#[false,false],#[0,0],#[0,2,3],#[0,1,1]⟩
    let C : SinglePermCert := ⟨#[false,false],#[0,1],#[0,1]⟩
    G.WF ∧ checkParitySinglePerm G C = true ∧ G.numVerts ≤ G.off 1 ∧
    selectedEdge G C 1 = 2 := by decide

#tooth wrong_apex :
    let G : ParityGame := ⟨1,#[false],#[1],#[0,1],#[0]⟩
    let C : SinglePermCert := ⟨#[false],#[0],#[0]⟩
    C.move 0 ∈ G.adj 0 ∧ val (bounds G C) 0 = 0 ∧ checkParitySinglePerm G C = false := by decide
#assert_std_axioms missing_interval empty_row large_address wrong_apex

/-! ## Evaluation games for the modal μ-calculus

The game semantics uses Even as verifier. A position consists of a syntax
occurrence and a world. Binders have larger priorities than every binder
in their scope. Under negation, owners and fixpoint polarities exchange.
The group modality for common knowledge quantifies over nonempty paths.
-/
open Dsig.Kripke

namespace Evaluation

abbrev Arc := Option Nat × Nat

structure Block where
  player : Nat → Bool
  priority : Nat
  arcs : List Arc

def nodes : ModalFormula → Nat
  | .neg a | .dia _ a | .box _ a | .mu _ a | .nu _ a | .everyone _ a | .common _ a =>
    1 + nodes a
  | .and a b | .or a b => 1 + nodes a + nodes b
  | _ => 1

def plain (p : Bool) (arcs : List Arc) (d := 0) : Block := ⟨fun _ => p,d,arcs⟩

def program (K : KripkeFrame) (env : Nat → Option Nat) (flip : Bool) (i : Nat) :
    ModalFormula → List Block
  | .top => [plain (!flip) []]
  | .bot => [plain flip []]
  | .atom p => [⟨fun w => K.valProp p w != flip,0,[]⟩]
  | .var x => [plain flip ((env x).toList.map fun j => (none,j))]
  | .neg a => plain flip [(none,i+1)] :: program K env (!flip) (i+1) a
  | .and a b => plain (!flip) [(none,i+1),(none,i+1+nodes a)] ::
      (program K env flip (i+1) a ++ program K env flip (i+1+nodes a) b)
  | .or a b => plain flip [(none,i+1),(none,i+1+nodes a)] ::
      (program K env flip (i+1) a ++ program K env flip (i+1+nodes a) b)
  | .dia a b => plain flip [(some a,i+1)] :: program K env flip (i+1) b
  | .box a b => plain (!flip) [(some a,i+1)] :: program K env flip (i+1) b
  | .everyone as b => plain (!flip) (as.map fun a => (some a,i+1)) ::
      program K env flip (i+1) b
  | .common as b => plain (!flip) (as.flatMap fun a => [(some a,i+1),(some a,i)])
      (2*(nodes b+1)+flip.toNat) :: program K env flip (i+1) b
  | .mu x b => plain flip [(none,i+1)] (2*(nodes b+1)+(!flip).toNat) ::
      program K (fun y => if y = x then some i else env y) flip (i+1) b
  | .nu x b => plain flip [(none,i+1)] (2*(nodes b+1)+flip.toNat) ::
      program K (fun y => if y = x then some i else env y) flip (i+1) b

theorem program_length (K : KripkeFrame) (env : Nat → Option Nat) (f : Bool) (i : Nat)
    (φ : ModalFormula) : (program K env f i φ).length = nodes φ := by
  induction φ generalizing env f i <;> simp [nodes,program, *] <;> omega
#assert_std_axioms program_length

def worlds (K : KripkeFrame) := List.range K.numWorlds

def frameSize (K : KripkeFrame) :=
  K.numWorlds + ((List.range K.numAgents).flatMap fun a =>
    (worlds K).flatMap (K.neighbors a)).length

def stepTo (K : KripkeFrame) (w : Nat) (a : Arc) : List Nat :=
  let ws := match a.1 with
    | none => [w]
    | some x => if x < K.numAgents then K.neighbors x w else []
  ws.map (fun u => a.2*K.numWorlds + u)

structure Row where
  player : Bool
  prio : Nat
  dst : List Nat

def rows (K : KripkeFrame) (b : Block) :=
  (worlds K).map fun w => Row.mk (b.player w) b.priority (b.arcs.flatMap (stepTo K w))

def flatten (rs : List Row) := rs.flatMap Row.dst

def offsets : List Row → Nat → List Nat
  | [], j => [j]
  | r::rs,j => j :: offsets rs (j+r.dst.length)

private theorem offsets_spec (rs : List Row) (j : Nat) :
    let o := offsets rs j
    o.length = rs.length+1 ∧ o[0]? = some j ∧ o[rs.length]? = some (j+(flatten rs).length) ∧
    ∀ i, i < rs.length → (o[i]?).getD 0 ≤ (o[i+1]?).getD 0 := by
  induction rs generalizing j with
  | nil => simp [offsets,flatten]
  | cons r rs ih =>
    obtain ⟨l,a,b,m⟩ := ih (j+r.dst.length)
    simp only [offsets, List.length_cons, l, List.getElem?_cons_zero,
      List.getElem?_cons_succ, b, flatten, List.flatMap_cons, List.length_append]
    refine ⟨trivial,trivial,by simp [Nat.add_assoc],?_⟩
    intro i hi
    cases i with
    | zero => simp [a]
    | succ i => exact m i (by omega)

private def trim (rs : List Row) :=
  rs.map fun r => {r with dst := r.dst.filter (· < rs.length)}

def csr (rs : List Row) : ParityGame :=
  let t := trim rs
  ⟨t.length,(t.map Row.player).toArray,(t.map Row.prio).toArray,
    (offsets t 0).toArray,(flatten t).toArray⟩

private theorem trimmed (rs : List Row) :
    flatten (trim rs) = (flatten rs).filter (· < rs.length) := by
  simp [trim,flatten,List.flatMap_map,List.filter_flatMap]

theorem csr_wf (rs : List Row) : (csr rs).WF := by
  obtain ⟨l,a,b,m⟩ := offsets_spec (trim rs) 0
  simp only [ParityGame.WF,csr,ParityGame.off,val,ParityGame.verts,List.size_toArray,
    List.length_map,List.getElem?_toArray,List.toList_toArray,List.mem_range,l,a,b,
    Nat.zero_add,Option.getD_some,true_and]
  exact ⟨m,fun v hv => by
    rw [trimmed] at hv
    simpa [trim] using (List.mem_filter.mp hv).2⟩
#assert_std_axioms csr_wf

private theorem offsets_get (ts : List Row) (j v : Nat) (h : v < ts.length) :
    ((offsets ts j)[v]?).getD 0 = j + (flatten (ts.take v)).length ∧
    ((offsets ts j)[v + 1]?).getD 0 = j + (flatten (ts.take v)).length + ts[v].dst.length := by
  induction ts generalizing j v with
  | nil => simp at h
  | cons r rs ih =>
    cases v with
    | zero =>
      simp only [offsets, List.getElem?_cons_zero, List.getElem?_cons_succ, List.take_zero,
        flatten, List.flatMap_nil, List.length_nil, Nat.add_zero, Option.getD_some,
        List.getElem_cons_zero]
      exact ⟨trivial, by rw [(offsets_spec rs (j + r.dst.length)).2.1]; rfl⟩
    | succ v =>
      obtain ⟨a, b⟩ := ih (j + r.dst.length) v (by simpa using h)
      simp only [offsets, List.getElem?_cons_succ, List.take_succ_cons, flatten,
        List.flatMap_cons, List.length_append, List.getElem_cons_succ] at a b ⊢
      exact ⟨by omega, by omega⟩

private theorem flatten_split (ts : List Row) (v : Nat) (h : v < ts.length) :
    flatten ts = flatten (ts.take v) ++ ts[v].dst ++ flatten (ts.drop (v + 1)) := by
  induction ts generalizing v with
  | nil => simp at h
  | cons r rs ih =>
    cases v with
    | zero => simp [flatten]
    | succ v =>
      have hih := ih v (by simpa using h)
      simp only [flatten] at hih
      simp only [flatten, List.flatMap_cons, List.take_succ_cons, List.drop_succ_cons,
        List.getElem_cons_succ, hih, List.append_assoc]

theorem csr_numVerts (rs : List Row) : (csr rs).numVerts = rs.length := by
  simp [csr, trim]

theorem csr_own (rs : List Row) {v : Nat} (h : v < rs.length) :
    (csr rs).own v = rs[v].player := by
  simp [csr, trim, ParityGame.own, h]

theorem csr_pr (rs : List Row) {v : Nat} (h : v < rs.length) :
    (csr rs).pr v = rs[v].prio := by
  simp [csr, trim, ParityGame.pr, val, h]

theorem csr_adj (rs : List Row) {v : Nat} (h : v < rs.length) :
    (csr rs).adj v = rs[v].dst.filter (· < rs.length) := by
  have ht : v < (trim rs).length := by simpa [trim] using h
  obtain ⟨ho0, ho1⟩ := offsets_get (trim rs) 0 v ht
  simp only [Nat.zero_add] at ho0 ho1
  have hsub : ((offsets (trim rs) 0)[v + 1]?).getD 0 - ((offsets (trim rs) 0)[v]?).getD 0 =
      (trim rs)[v].dst.length := by omega
  have hrow : (trim rs)[v].dst = rs[v].dst.filter (· < rs.length) := by
    simp [trim]
  unfold ParityGame.adj ParityGame.edges ParityGame.off
  simp only [csr, val, List.getElem?_toArray]
  rw [hsub, ho0]
  have hsp := flatten_split (trim rs) v ht
  apply List.ext_getElem
  · simp [hrow]
  · intro i hi₁ hi₂
    have hi : i < (trim rs)[v].dst.length := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, val, List.getElem?_toArray, hsp]
    have hlt : (flatten ((trim rs).take v)).length + i <
        (flatten ((trim rs).take v) ++ (trim rs)[v].dst ++ flatten ((trim rs).drop (v + 1))).length := by
      simp; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp [hrow]

#assert_std_axioms csr_numVerts csr_own csr_pr csr_adj

private theorem summand {α β : Type} {x : α} {l : List α} (f : α → List β) (e : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp e with rfl|g
    · omega
    have := ih g
    omega

private theorem arc_bound (K : KripkeFrame) (a : Arc) :
    ((worlds K).flatMap (fun w => stepTo K w a)).length ≤ frameSize K := by
  obtain ⟨op,t⟩ := a
  have eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap fun x => (f x).map g) = (l.flatMap f).map g := by
    induction l <;> simp [*]
  cases op with
  | none =>
    have l (s : List Nat) : (s.flatMap fun w => stepTo K w (none,t)).length = s.length := by
      induction s with
      | nil => rfl
      | cons a s ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp [stepTo,Nat.add_comm]
    rw [l,worlds,List.length_range]
    exact Nat.le_add_right _ _
  | some x =>
    by_cases h : x < K.numAgents
    · have b := summand (fun a => (worlds K).flatMap (K.neighbors a)) (List.mem_range.mpr h)
      simp only [stepTo,h,↓reduceIte,eq,List.length_map,frameSize]
      omega
    · have l (s : List Nat) : (s.flatMap fun w => stepTo K w (some x,t)) = [] := by
        induction s <;> simp [stepTo, *]
      rw [l]; exact Nat.zero_le _

private theorem block_bound (K : KripkeFrame) (b : Block) :
    (flatten (rows K b)).length ≤ b.arcs.length * frameSize K := by
  have add (l : List Nat) (a : Arc) (as : List Arc) :
      (l.flatMap (fun w => (a::as).flatMap (stepTo K w))).length =
      (l.flatMap (fun w => stepTo K w a)).length +
      (l.flatMap (fun w => as.flatMap (stepTo K w))).length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [List.flatMap_cons,List.length_append]
      omega
  simp only [flatten,rows,List.flatMap_map]
  induction b.arcs with
  | nil =>
    have l (s : List Nat) : (s.flatMap fun w => ([] : List Arc).flatMap (stepTo K w)) = [] := by
      induction s <;> simp [*]
    rw [l]; exact Nat.zero_le _
  | cons a as ih =>
    rw [add,List.length_cons,Nat.succ_mul]
    have := arc_bound K a
    omega

def weight : List Block → Nat
  | [] => 0
  | b::bs => 1+b.arcs.length+weight bs

private theorem weight_append (s t : List Block) : weight (s++t) = weight s + weight t := by
  induction s <;> simp [weight, *,Nat.add_assoc]

def formulaSize : ModalFormula → Nat
  | .and a b | .or a b => 1 + formulaSize a + formulaSize b
  | .everyone as a | .common as a => 1 + as.length + formulaSize a
  | .neg a | .box _ a | .dia _ a | .mu _ a | .nu _ a => 1 + formulaSize a
  | _ => 1

theorem program_weight (K : KripkeFrame) (env : Nat → Option Nat) (f : Bool) (i : Nat)
    (φ : ModalFormula) : weight (program K env f i φ) ≤ 3 * formulaSize φ := by
  have dbl (i : Nat) (as : List Nat) :
      (as.flatMap fun a => [(some a,i+1),(some a,i)]).length = 2*as.length := by
    induction as <;> simp [*] <;> omega
  induction φ generalizing env f i <;>
    simp only [program,weight,weight_append,plain,formulaSize,List.length_map,List.length_nil,
      List.length_cons,dbl]
  case var x => cases env x <;> simp
  case neg a ih => have := ih env (!f) (i+1); omega
  case and a b ha hb | or a b ha hb =>
    have := ha env f (i+1)
    have := hb env f (i+1+nodes a)
    omega
  case dia _ b ih | box _ b ih | everyone _ b ih | common _ b ih =>
    have := ih env f (i+1)
    omega
  case mu x b ih | nu x b ih =>
    have := ih (fun y => if y = x then some i else env y) f (i+1)
    omega
  all_goals omega
#assert_std_axioms program_weight

theorem size_bound (K : KripkeFrame) (bs : List Block) :
    let G := csr (bs.flatMap (rows K))
    G.numVerts + G.dst.size ≤ weight bs * frameSize K := by
  have h (xs : List Block) :
      (xs.flatMap (rows K)).length + (flatten (xs.flatMap (rows K))).length ≤
        weight xs * frameSize K := by
    induction xs with
    | nil => simp [weight,flatten]
    | cons b t ih =>
      rw [weight,Nat.add_mul,Nat.add_mul,Nat.one_mul,List.flatMap_cons,List.length_append]
      have l : (rows K b).length = K.numWorlds := by simp [rows,worlds]
      have z : K.numWorlds ≤ frameSize K := Nat.le_add_right _ _
      have u := block_bound K b
      unfold flatten at *
      rw [List.flatMap_append,List.length_append]
      omega
  simp only [csr,List.size_toArray,trimmed]
  have l : ∀ rs, (trim rs).length = rs.length := by simp [trim]
  rw [l]
  exact Nat.le_trans (Nat.add_le_add_left (List.length_filter_le _ _) _) (h bs)
#assert_std_axioms size_bound

end Evaluation
open Evaluation

def evalParityGame (K : KripkeFrame) (φ : ModalFormula) : ParityGame :=
  csr ((program K (fun _ => none) false 0 φ).flatMap (rows K))

theorem modal_linear (K : KripkeFrame) (φ : ModalFormula) :
    let G := evalParityGame K φ
    G.WF ∧ checkParitySinglePerm G (solveParityCertifying G) = true ∧
    ∀ C, (checkParitySinglePermCounted G C).2 ≤ 15 * formulaSize φ * frameSize K := by
  let bs := program K (fun _ => none) false 0 φ
  have h := csr_wf (bs.flatMap (rows K))
  refine ⟨h,solveParityCertifying_complete h,fun C => ?_⟩
  have b := Nat.le_trans (size_bound K bs)
    (Nat.mul_le_mul_right (frameSize K) (program_weight K (fun _ => none) false 0 φ))
  apply Nat.le_trans (linear_cost _ _).2
  rw [show 15 * formulaSize φ * frameSize K = 5*(3 * formulaSize φ * frameSize K)
    by simp [← Nat.mul_assoc]]
  unfold evalParityGame
  unfold bs at b
  omega
#assert_std_axioms modal_linear

/-- A left inverse on a finite ordinal of the same size suffices. -/
theorem ranks_perm (rng : ∀ v, v < G.numVerts → C.r v < G.numVerts)
    (inj : ∀ i, i < G.numVerts → ∀ j, j < G.numVerts → C.r i = C.r j → i = j) :
    (G.verts.map C.r).Perm G.verts := by
  have sub : G.verts.map C.r ⊆ G.verts := by
    intro v e
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (rng i (List.mem_range.mp hi))
  have nd (l : List Nat) (d : l.Nodup) (s : l ⊆ G.verts) : (l.map C.r).Nodup := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      obtain ⟨x,y⟩ := List.cons_subset.mp s
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih b y⟩
      intro e
      obtain ⟨j,hj,t⟩ := List.mem_map.mp e
      have := inj j (List.mem_range.mp (y hj)) i (List.mem_range.mp x) t
      exact a (this ▸ hj)
  have d := nd G.verts List.nodup_range (fun _ h => h)
  apply (List.perm_ext_iff_of_nodup d List.nodup_range).mpr
  intro v
  refine ⟨fun a => sub a,fun e => ?_⟩
  apply Decidable.byContradiction
  intro f
  have u := (List.nodup_cons.mpr ⟨f,d⟩).length_le_of_subset (List.cons_subset.mpr ⟨e,sub⟩)
  simp [ParityGame.verts] at u; omega
#assert_std_axioms ranks_perm

theorem cut_eq {cut : Nat} (d : cut ≤ G.numVerts) (p : (G.verts.map C.r).Perm G.verts)
    (label : ∀ v, v < G.numVerts → C.w v = decide (cut ≤ C.r v)) :
    evenCount G C = cut := by
  let test := fun x => decide (x < cut)
  have e : G.verts.filter (fun v => !(C.w v)) = G.verts.filter (test ∘ C.r) := by
    apply List.filter_congr
    intro v hv
    by_cases h : cut ≤ C.r v
    · simp [label v (List.mem_range.mp hv),test,h,Nat.not_lt.mpr h]
    · simp [label v (List.mem_range.mp hv),test,h,Nat.lt_of_not_ge h]
  have a := (p.filter test).length_eq
  rw [List.filter_map,List.length_map] at a
  rw [evenCount,e,a,ParityGame.verts,← Nat.add_sub_of_le d,List.range_add,List.filter_append]
  have h : (List.range cut).filter test = List.range cut :=
    List.filter_eq_self.mpr fun _ hx => decide_eq_true (List.mem_range.mp hx)
  have t : ((List.range (G.numVerts-cut)).map (fun x => cut+x)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    simp [test]
  rw [h,t,List.append_nil,List.length_range]
#assert_std_axioms cut_eq

/-- Game semantics at the root occurrence, where Even verifies the formula. -/
def GameModels (K : KripkeFrame) (φ : ModalFormula) (w : Nat) :=
  Wins (evalParityGame K φ) false w

theorem modal_certification (K : KripkeFrame) (φ : ModalFormula) (w : Nat)
    (e : w < K.numWorlds) :
    let G := evalParityGame K φ
    (∃ C, checkParitySinglePerm G C = true) ∧
    ∀ C, checkParitySinglePerm G C = true →
      (C.w w = false ↔ GameModels K φ w) ∧
      (checkParitySinglePermCounted G C).2 ≤ 15 * formulaSize φ * frameSize K := by
  have h := modal_linear K φ
  have f : w < (evalParityGame K φ).numVerts := by
    have l := program_length K (fun _ => none) false 0 φ
    have pos : 0 < nodes φ := by cases φ <;> simp [nodes] <;> omega
    simp only [evalParityGame,csr,Evaluation.trim,List.length_map]
    cases eq : program K (fun _ => none) false 0 φ with
    | nil => rw [eq,List.length_nil] at l; omega
    | cons b bs =>
      rw [List.flatMap_cons,List.length_append]
      exact Nat.lt_of_lt_of_le (by simpa [rows,worlds] using e) (Nat.le_add_right _ _)
  exact ⟨⟨_,h.2.1⟩,fun C g => ⟨winner_iff g f,h.2.2 C⟩⟩
#assert_std_axioms modal_certification

/-- Alternative interface for callers already carrying absolute CSR offsets.
An address may require more bits than a vertex. The index is inspected only
at vertices where the winner chooses a move. -/
def withAddresses (G : ParityGame) (C : SinglePermCert) : SinglePermCert :=
  {C with choice := Array.ofFn fun v : Fin G.numVerts =>
    if G.own v = C.w v then selectedEdge G C v else C.move v}

def fromAddresses (G : ParityGame) (E : SinglePermCert) : SinglePermCert :=
  {E with choice := Array.ofFn fun v : Fin G.numVerts =>
    if G.own v = E.w v then val G.dst (E.move v) else E.move v}

def checkAbsolute (G : ParityGame) (E : SinglePermCert) :=
  decide (E.choice.size = G.numVerts ∧ ∀ v ∈ G.verts,
    G.own v = E.w v → G.off v ≤ E.move v ∧ E.move v < G.off (v+1)) &&
  checkParitySinglePerm G (fromAddresses G E)

theorem addresses_complete (h : checkParitySinglePerm G C = true) :
    fromAddresses G (withAddresses G C) = C ∧ checkAbsolute G (withAddresses G C) = true := by
  have e (v : Nat) (a : v < G.numVerts) :
      (withAddresses G C).move v =
        if G.own v = C.w v then selectedEdge G C v else C.move v := by
    simp [SinglePermCert.move,val,withAddresses,a]
  have same : fromAddresses G (withAddresses G C) = C := by
    have b : (fromAddresses G (withAddresses G C)).choice = C.choice := by
      have sz := (check_iff.mp h).2.1.2.1
      apply Array.ext (Array.size_ofFn.trans sz.symm)
      intro i hi hj
      have f : i < G.numVerts := by omega
      rw [Array.getElem_ofFn]
      change (if G.own i = C.w i then val G.dst ((withAddresses G C).move i)
        else (withAddresses G C).move i) = _
      rw [e i f]
      have u : C.move i = C.choice[i] := by
        simp only [SinglePermCert.move,val,Array.getElem?_eq_getElem hj,Option.getD_some]
      split <;> rename_i z
      · exact (selectedEdge_spec h f z).2.2.trans u
      exact u
    exact congrArg (fun a => SinglePermCert.mk C.win a C.rank) b
  refine ⟨same,?_⟩
  rw [checkAbsolute,same,h,Bool.and_true]
  apply decide_eq_true
  refine ⟨Array.size_ofFn,?_⟩
  intro v hv o
  have f := List.mem_range.mp hv
  change G.own v = C.w v at o
  rw [e v f,ite_eq_left o]
  have t := selectedEdge_spec h f o
  exact ⟨t.1,t.2.1⟩
#assert_std_axioms addresses_complete

/-- With the extra requirement of a nonempty row for the losing owner
there can be no accepted answer even on this well-formed singleton. -/
#tooth requiring_totality_excludes_terminals :
    let G : ParityGame := ⟨1,#[false],#[0],#[0,0],#[]⟩
    G.WF ∧ ¬ ∃ C, checkParitySinglePerm G C = true ∧
      (∀ v ∈ G.verts, G.own v ≠ C.w v → G.adj v ≠ []) := by
  intro G
  refine ⟨by decide +revert,?_⟩
  rintro ⟨C,h,g⟩
  have e : 0 < G.numVerts := Nat.zero_lt_one
  by_cases o : G.own 0 = C.w 0
  · exact List.not_mem_nil (positional_move h (p := C.w 0) ⟨e,rfl⟩ o)
  exact g 0 (List.mem_range.mpr e) o rfl
#assert_std_axioms requiring_totality_excludes_terminals


/-- All positions of the ladder win for Even. In a progress table marking
the exact Even region by finite tuples, no row can use the top sentinel. -/
theorem ladder_wins (k : Nat) (e : v < 2*k) : Wins (deepLadder k) false v := by
  let G := deepLadder k
  have adj (i : Nat) (hi : i < 2*k) : G.adj i = [i-1] := by
    have off (j : Nat) (h : j ≤ 2*k) : G.off j = j := by
      simp [G,ParityGame.off,val,deepLadder,show j < 2*k+1 by omega]
    unfold ParityGame.adj ParityGame.edges
    rw [off i (by omega),off (i+1) hi,Nat.add_sub_cancel_left]
    simp [G,List.range',val,deepLadder,hi]
  refine ⟨fun i => i-1,fun i => i < 2*k,e,fun _ a => a,?_,?_,?_⟩
  · intro u a _
    rw [adj u a]; simp
  · intro u w a b _
    rw [adj u a] at b
    have := List.mem_singleton.mp b
    omega
  intro π init st x z
  have path (j : Nat) : π j = v-j := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have h := (st j).1
      rw [adj _ (by omega)] at h
      have := List.mem_singleton.mp h
      omega
  obtain ⟨j,r,f⟩ := z.1 v
  rw [path j,Nat.sub_eq_zero_of_le r] at f
  have g : (deepLadder k).pr 0 = 0 := by
    simp [deepLadder,ParityGame.pr,val,show 0 < 2*k by omega]
  rw [← f,g]; rfl
#assert_std_axioms ladder_wins

theorem ladder_dense (k : Nat) (n : Nat → Nat)
    (ρ : Nat → Dsig.Kripke.ParityProgress.ProgressVal (2*k/2) n)
    (exactRegion : ∀ v, v < 2*k → (ρ v ≠ none ↔ Wins (deepLadder k) false v)) :
    (((List.range (2*k)).filter fun v => (ρ v).isSome).length * (2*k/2)) = 2*k*k := by
  have t : (List.range (2*k)).filter (fun v => (ρ v).isSome) = List.range (2*k) := by
    apply List.filter_eq_self.mpr
    intro v h
    have e := List.mem_range.mp h
    exact Option.isSome_iff_ne_none.mpr ((exactRegion v e).mpr (ladder_wins k e))
  rw [t,List.length_range,show 2*k/2 = k by omega]
#assert_std_axioms ladder_dense

#tooth collision_and_escape :
    let G : ParityGame := ⟨2,#[false,true],#[0,1],#[0,1,3],#[0,0,1]⟩
    let C : SinglePermCert := ⟨#[false,true],#[0,1],#[0,1]⟩
    checkParitySinglePerm G C = true ∧
    checkParitySinglePerm G {C with rank := #[0,0]} = false ∧
    checkParitySinglePerm G {C with choice := #[0,0]} = false ∧
    checkParitySinglePerm G {C with rank := #[1,0]} = false := by decide
#assert_std_axioms collision_and_escape

end Dsig.Logic.ParitySinglePerm
