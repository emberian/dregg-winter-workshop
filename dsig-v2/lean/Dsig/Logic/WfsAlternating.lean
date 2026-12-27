import Dsig.Logic.WfsSolver

/-! Alternating least fixed points, finite games and grounded argumentation.
The direct checker reads a CSR row once, with no expansion to ground rules.
For a game a row lists moves. For a framework it lists incoming attackers. -/
namespace Dsig.Logic.WfsAlternating
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank
set_option autoImplicit false

abbrev Op := AtomSet → AtomSet

def LeastFix (g : Op) (s : AtomSet) :=
  SameSet s (g s) ∧ ∀ u, SubSet (g u) u → SubSet s u

def complement (n : Nat) (s : AtomSet) : AtomSet := fun a => decide (a < n) && !s a

def PairModel (n : Nat) (g : Op) (t f : AtomSet) :=
  LeastFix (fun s => g (g s)) t ∧ SameSet f (complement n (g t))

theorem least_unique {g : Op} {s t : AtomSet} (hs : LeastFix g s) (ht : LeastFix g t) :
    s = t := by
  have st := hs.2 _ (fun a h => (ht.1 a).trans h)
  have ts := ht.2 _ (fun a h => (hs.1 a).trans h)
  exact funext fun a => Bool.eq_iff_iff.mpr ⟨st a,ts a⟩

/-- A finite presentation by rules of a two-argument consequence
operator, positive in I and negative in J. -/
def Presents (P : GroundProgram) (step : AtomSet → Op) :=
  ∀ J I a, step J I a = true ↔ a < P.numAtoms ∧ ∃ r ∈ P.rules, r.head = a ∧
    (∀ b ∈ r.pos, I b = true) ∧ ∀ b ∈ r.neg, J b = false

theorem presents_reduct (P : GroundProgram) : Presents P (reductTp P) :=
  fun _ _ _ => reductTp_iff

theorem mixed_monotone {P : GroundProgram} {step : AtomSet → Op} (h : Presents P step)
    {J K I L : AtomSet} (hj : SubSet K J) (hi : SubSet I L) : SubSet (step J I) (step K L) := by
  intro a ha
  exact (h _ _ _).mpr (reductTp_iff.mp (reductTp_mono P hj hi a
    (reductTp_iff.mpr ((h _ _ _).mp ha))))

theorem alternating_exact {P : GroundProgram} (hr : InRange P)
    {step : AtomSet → Op} (hp : Presents P step) (g : Op)
    (hg : ∀ J, LeastFix (step J) (g J)) (t f : AtomSet) :
    (∀ s u, SubSet s u → SubSet (g u) (g s)) ∧
    (∀ s u, SubSet s u → SubSet (g (g s)) (g (g u))) ∧
    ((∃ k, SingleRankCert P t f k) ↔ PairModel P.numAtoms g t f) := by
  have heq : step = reductTp P :=
    funext fun j => funext fun i => funext fun a => Bool.eq_iff_iff.mpr
      ((hp j i a).trans reductTp_iff.symm)
  subst step
  have eg : g = gamma P := funext fun j => least_unique (hg j)
    ⟨fun a => (gamma_fix P j a).symm,gamma_least P j⟩
  subst g
  exact ⟨fun _ _ h => gamma_anti P h,fun _ _ h => gamma_anti P (gamma_anti P h),
    (wfsSingleRank_gamma_iff hr t f).trans and_assoc.symm⟩

/-- This includes mixed positive/negative arenas. -/
theorem mixed_exact {P : GroundProgram} (hr : InRange P) (t f : AtomSet) :
    (∃ k, SingleRankCert P t f k) ↔ PairModel P.numAtoms (gamma P) t f :=
  (alternating_exact hr (presents_reduct P) (gamma P)
    (fun j => ⟨fun a => (gamma_fix P j a).symm,gamma_least P j⟩) t f).2.2

structure CSR where
  n : Nat
  off : Array Nat
  dst : Array Nat
  deriving Repr

abbrev WinMoveGame := CSR
abbrev ArgFramework := CSR

namespace CSR
def start (G : CSR) (i : Nat) := G.off.getD i 0
def degree (G : CSR) (i : Nat) := G.start (i+1) - G.start i
def edge (G : CSR) (i j : Nat) := G.dst.getD (G.start i+j) 0
def row (G : CSR) (i : Nat) := (List.range (G.degree i)).map (G.edge i)

def Layout (G : CSR) :=
  G.off.size = G.n + 1 ∧ G.start 0 = 0 ∧ G.start G.n = G.dst.size ∧
  ∀ i, i < G.n → G.start i ≤ G.start (i+1)

def WF (G : CSR) := G.Layout ∧ ∀ i, i < G.n → ∀ b ∈ G.row i, b < G.n

theorem visits (G : CSR) (h : G.Layout) :
    ((List.range G.n).map G.degree).sum = G.dst.size := by
  have aux (m : Nat) (hm : m ≤ G.n) :
      ((List.range m).map G.degree).sum = G.start m := by
    induction m with
    | zero => simp [h.2.1]
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih (by omega)]
      have := h.2.2.2 m (by omega)
      simp [degree]; omega
  exact (aux _ (Nat.le_refl _)).trans h.2.2.1

def game (G : CSR) : GroundProgram :=
  ⟨G.n,(List.range G.n).flatMap fun i => (G.row i).map fun b => ⟨i,[],[b]⟩⟩

def dung (G : CSR) : GroundProgram :=
  ⟨G.n,(List.range G.n).map fun i => ⟨i,[],G.row i⟩⟩

theorem game_range {G : CSR} (h : G.WF) : InRange G.game := by
  simp only [InRange,game,List.forall_mem_flatMap,List.forall_mem_map,List.mem_range]
  intro i hi b hb
  simp [hi,h.2 i hi b hb]

theorem dung_range {G : CSR} (h : G.WF) : InRange G.dung := by
  simp only [InRange,dung,List.forall_mem_map,List.mem_range]
  intro i hi
  exact ⟨hi,by simp,h.2 i hi⟩

def winOp (G : CSR) (s : AtomSet) : AtomSet :=
  fun i => decide (i < G.n) && (G.row i).any fun b => !s b

def unattacked (G : CSR) (s : AtomSet) : AtomSet :=
  fun i => decide (i < G.n) && (G.row i).all fun b => !s b

def attacked (G : CSR) (s : AtomSet) : AtomSet :=
  fun i => decide (i < G.n) && (G.row i).any s

def defense (G : CSR) (s : AtomSet) : AtomSet :=
  fun i => decide (i < G.n) && (G.row i).all fun b => (G.row b).any s

theorem win_gamma (G : CSR) : gamma G.game = G.winOp := by
  funext s i
  rw [← gamma_fix G.game s i]
  apply Bool.eq_iff_iff.mpr
  simp only [reductTp_iff, game, List.mem_flatMap,List.mem_map,List.mem_range,
    winOp,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨hi,r,⟨a,ha,b,hb,rfl⟩,rfl,_,hn⟩
    exact ⟨hi,b,hb,hn b List.mem_cons_self⟩
  · rintro ⟨hi,b,hb,h⟩
    exact ⟨hi,_,⟨i,hi,b,hb,rfl⟩,rfl,by simp,by simpa⟩

theorem dung_gamma (G : CSR) : gamma G.dung = G.unattacked := by
  funext s i
  rw [← gamma_fix G.dung s i]
  apply Bool.eq_iff_iff.mpr
  simp only [reductTp_iff,dung,List.mem_map,List.mem_range,unattacked,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨hi,r,⟨a,ha,rfl⟩,rfl,_,hn⟩
    exact ⟨hi,hn⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi,_,⟨i,hi,rfl⟩,rfl,by simp,h⟩

theorem attacked_eq (G : CSR) (s : AtomSet) : G.attacked s = complement G.n (G.unattacked s) := by
  funext i
  by_cases h : i < G.n <;> simp [attacked,complement,unattacked,h,List.any_eq_not_all_not]

theorem defense_gamma {G : CSR} (wf : G.WF) (s : AtomSet) :
    G.defense s = gamma G.dung (gamma G.dung s) := by
  rw [G.dung_gamma]
  funext i
  by_cases hi : i < G.n
  · apply Bool.eq_iff_iff.mpr
    simp only [defense,unattacked,hi,decide_true,Bool.true_and,List.all_eq_true]
    exact forall_congr' fun b => forall_congr' fun hb => by
      simp [wf.2 i hi b hb,List.any_eq_not_all_not]
  · simp [defense,unattacked,hi]

def GameModel (G : CSR) (won lost : AtomSet) := PairModel G.n G.winOp won lost
def Grounded (G : CSR) (accepted rejected : AtomSet) :=
  LeastFix G.defense accepted ∧ SameSet rejected (G.attacked accepted)

theorem game_exact {G : CSR} (wf : G.WF) (t f : AtomSet) :
    (∃ k, SingleRankCert G.game t f k) ↔ G.GameModel t f := by
  rw [mixed_exact (game_range wf),win_gamma]; rfl

theorem dung_exact {G : CSR} (wf : G.WF) (t f : AtomSet) :
    (∃ k, SingleRankCert G.dung t f k) ↔ G.Grounded t f := by
  rw [mixed_exact (dung_range wf),Grounded,funext (defense_gamma wf),attacked_eq,dung_gamma]; rfl

def Valid (G : CSR) (t f : AtomSet) :=
  (∀ i, t i = true → i < G.n) ∧ (∀ i, f i = true → i < G.n) ∧
    ∀ i, i < G.n → ¬(t i = true ∧ f i = true)

def Rows (G : CSR) (t f : AtomSet) (k : Nat → Nat) :=
  ∀ i, i < G.n →
    (t i = true → ∃ b ∈ G.row i, f b = true ∧ k b < k i) ∧
    (f i = true → ∀ b ∈ G.row i, t b = true ∧ k b < k i) ∧
    (t i = false → f i = false →
      (∀ b ∈ G.row i, f b = false) ∧ ∃ b ∈ G.row i, t b = false)

private theorem move_rule {G : CSR} {i b : Nat} (hi : i < G.n) (hb : b ∈ G.row i) :
    GroundRule.mk i [] [b] ∈ G.game.rules :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

private theorem arg_rule {G : CSR} {i : Nat} (hi : i < G.n) :
    GroundRule.mk i [] (G.row i) ∈ G.dung.rules :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem game_rows {G : CSR} (wf : G.WF) (t f : AtomSet) (k : Nat → Nat) :
    SingleRankCert G.game t f k ↔ G.Valid t f ∧ (∀ i, i < G.n → k i < G.n) ∧ G.Rows t f k := by
  constructor
  · intro h
    refine ⟨⟨h.bounded_t,h.bounded_f,h.disjoint⟩,h.bounded_rank,fun i hi => ⟨?_,?_,?_⟩⟩
    · intro ht
      obtain ⟨r,hr,he,_,hn⟩ := h.t_rank i ht
      obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      change a = i at he; subst a
      exact ⟨b,hb,hn _ List.mem_cons_self⟩
    · intro hf b hb
      simpa using h.f_unfounded i hf _ (move_rule hi hb) rfl
    · intro ht hf
      refine ⟨fun b hb => Bool.eq_false_iff.mpr fun hfb => ?_,?_⟩
      · have := h.closed_t _ (move_rule hi hb) (by simp) (by simpa)
        exact Bool.noConfusion (ht.symm.trans this)
      · obtain ⟨r,hr,he,hn,_⟩ := h.u_rank i hi ht hf
        obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hr
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        change a = i at he; subst a
        exact ⟨b,hb,hn _ List.mem_cons_self⟩
  · rintro ⟨⟨bt,bf,dis⟩,bd,rows⟩
    refine ⟨⟨bt,bf,dis,bd,?_,?_,?_⟩,?_⟩
    · intro r hr _ hn
      obtain ⟨i,h,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have hi := List.mem_range.mp h
      have fb := hn b List.mem_cons_self
      change t i = true
      cases ht : t i with
      | true => rfl
      | false =>
        cases hf : f i with
        | true => exact (dis b (wf.2 i hi b hb) ⟨((rows i hi).2.1 hf b hb).1,fb⟩).elim
        | false => exact ((rows i hi).2.2 ht hf).1 b hb |>.symm.trans fb
    · intro i ht
      obtain ⟨b,hb,hf,lt⟩ := (rows i (bt i ht)).1 ht
      exact ⟨_,move_rule (bt i ht) hb,rfl,by simp,by simp [hf,lt]⟩
    · rintro _ hf r hr rfl
      obtain ⟨i,h,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact .inr ⟨b,List.mem_cons_self,(rows i (List.mem_range.mp h)).2.1 hf b hb⟩
    · intro i hi ht hf
      obtain ⟨b,hb,h⟩ := ((rows i hi).2.2 ht hf).2
      exact ⟨_,move_rule hi hb,rfl,by simpa,by simp⟩

/-- Reversing the two decided labels exchanges the existential game
row and the universal defense row. Draws need no change of rank. -/
theorem dung_rows {G : CSR} (wf : G.WF) (t f : AtomSet) (k : Nat → Nat) :
    SingleRankCert G.dung t f k ↔ G.Valid t f ∧ (∀ i, i < G.n → k i < G.n) ∧ G.Rows f t k := by
  constructor
  · intro h
    refine ⟨⟨h.bounded_t,h.bounded_f,h.disjoint⟩,h.bounded_rank,fun i hi => ⟨?_,?_,?_⟩⟩
    · intro hf
      simpa using h.f_unfounded i hf _ (arg_rule hi) rfl
    · intro ht
      obtain ⟨r,hr,he,_,hn⟩ := h.t_rank i ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
      change a = i at he; subst a; exact hn
    · intro hf ht
      obtain ⟨r,hr,he,hn,_⟩ := h.u_rank i hi ht hf
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
      change a = i at he; subst a
      refine ⟨hn,?_⟩
      apply Classical.byContradiction; intro hno
      have hall (b : Nat) (hb : b ∈ G.row i) : f b = true := by
        cases hfb : f b
        · exact (hno ⟨b,hb,hfb⟩).elim
        · rfl
      exact Bool.noConfusion (ht.symm.trans (h.closed_t _ (arg_rule hi) (by simp) hall))
  · rintro ⟨⟨bt,bf,dis⟩,bd,rows⟩
    refine ⟨⟨bt,bf,dis,bd,?_,?_,?_⟩,?_⟩
    · intro r hr _ hn
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp hr
      have hi := List.mem_range.mp h
      change t i = true
      cases ht : t i with
      | true => rfl
      | false =>
        cases hf : f i with
        | true =>
          obtain ⟨b,hb,tb,_⟩ := (rows i hi).1 hf
          exact (dis b (wf.2 i hi b hb) ⟨tb,hn b hb⟩).elim
        | false =>
          obtain ⟨b,hb,fb⟩ := ((rows i hi).2.2 hf ht).2
          exact fb.symm.trans (hn b hb)
    · intro i ht
      exact ⟨_,arg_rule (bt i ht),rfl,by simp,(rows i (bt i ht)).2.1 ht⟩
    · rintro _ hf r hr rfl
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp hr
      exact .inr ((rows i (List.mem_range.mp h)).1 hf)
    · intro i hi ht hf
      exact ⟨_,arg_rule hi,rfl,((rows i hi).2.2 hf ht).1,by simp⟩

structure Flags where
  inside : Bool
  wins : Bool
  loses : Bool
  noLoss : Bool
  escape : Bool

@[inline] def visit (G : CSR) (t f : AtomSet) (k : Nat → Nat) (i : Nat)
    (s : Flags) (j : Nat) : Flags :=
  let b := G.edge i j
  let lt := decide (k b < k i)
  let tb := t b
  let fb := f b
  ⟨s.inside && decide (b < G.n), s.wins || (fb && lt), s.loses && (tb && lt),
   s.noLoss && !fb, s.escape || !tb⟩

def scan (G : CSR) (t f : AtomSet) (k : Nat → Nat) (i m : Nat) : Flags :=
  m.fold (fun j _ acc => G.visit t f k i acc j) ⟨true,false,true,true,false⟩

private theorem scan_eq (G : CSR) (t f : AtomSet) (k : Nat → Nat) (i m : Nat) :
    let bs := (List.range m).map (G.edge i)
    G.scan t f k i m =
      ⟨bs.all (· < G.n),bs.any (fun b => f b && decide (k b < k i)),
        bs.all (fun b => t b && decide (k b < k i)),bs.all (fun b => !f b),
        bs.any (fun b => !t b)⟩ := by
  unfold scan
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only at *
    rw [Nat.fold_succ,ih]
    simp [visit,List.range_succ]

def checkRows (G : CSR) (v : Values) (rank : Array Nat) (t f : AtomSet) :=
  decide (v.size = G.n ∧ rank.size = G.n ∧ G.off.size = G.n+1 ∧
    G.start 0 = 0 ∧ G.start G.n = G.dst.size) &&
  allN G.n fun i =>
    decide (G.start i ≤ G.start (i+1) ∧ G.start (i+1) ≤ G.dst.size ∧
      (v.getD i 0).toNat < 3 ∧ rank.getD i 0 < G.n) &&
    (let s := G.scan t f (fun j => rank.getD j 0) i (G.degree i)
     s.inside && (!t i || s.wins) && (!f i || s.loses) &&
       (t i || f i || (s.noLoss && s.escape)))

def checkGame (G : WinMoveGame) (v : Values) (k : Array Nat) :=
  G.checkRows v k (flatT v) (flatF v)

def checkArg (G : ArgFramework) (v : Values) (k : Array Nat) :=
  G.checkRows v k (flatF v) (flatT v)

def Labels (G : CSR) (v : Values) :=
  v.size = G.n ∧ ∀ i, i < G.n → (v.getD i 0).toNat < 3

theorem labels_valid {G : CSR} {v : Values} (h : G.Labels v) : G.Valid (flatT v) (flatF v) := by
  have o (i : Nat) (hi : ¬ i < G.n) : v.getD i 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (show v.size ≤ i by have := h.1; omega)]
  refine ⟨?_,?_,fun i _ => by simp [flatT,flatF]; grind⟩
  · intro i ht
    by_cases hi : i < G.n
    · exact hi
    · simp [flatT,o i hi] at ht
  · intro i hf
    by_cases hi : i < G.n
    · exact hi
    · simp [flatF,o i hi] at hf

private theorem end_le {G : CSR} (h : G.Layout) (i : Nat) (hi : i ≤ G.n) :
    G.start i ≤ G.dst.size := by
  suffices ∀ j, i ≤ j → j ≤ G.n → G.start i ≤ G.start j by
    rw [← h.2.2.1]; exact this G.n hi (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => have he : i = 0 := by omega
            simp [he]
  | succ j ih =>
    intro hj'
    by_cases hle : i ≤ j
    · exact Nat.le_trans (ih hle (by omega)) (h.2.2.2 j (by omega))
    · rw [show i = j+1 by omega]; exact Nat.le_refl _

theorem checkRows_iff (G : CSR) (v : Values) (rank : Array Nat) (t f : AtomSet) :
    G.checkRows v rank t f = true ↔ G.WF ∧ G.Labels v ∧ rank.size = G.n ∧
    (∀ i, i < G.n → rank.getD i 0 < G.n) ∧ G.Rows t f (fun i => rank.getD i 0) := by
  simp only [checkRows,scan_eq,← row.eq_def,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',allN_iff,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨⟨hv,hk,hs,hz,he⟩,h⟩
    refine ⟨⟨⟨hs,hz,he,fun i hi => (h i hi).1.1⟩,fun i hi => (h i hi).2.1.1.1⟩,
      ⟨hv,fun i hi => (h i hi).1.2.2.1⟩,hk,fun i hi => (h i hi).1.2.2.2,?_⟩
    intro i hi
    obtain ⟨⟨⟨_,w⟩,l⟩,u⟩ := (h i hi).2
    exact ⟨fun ht => w.resolve_left (by simp [ht]),fun hf => l.resolve_left (by simp [hf]),
      fun ht hf => u.resolve_left (by simp [ht,hf])⟩
  · rintro ⟨⟨hl,inside⟩,⟨hv,labels⟩,hk,bd,hs⟩
    refine ⟨⟨hv,hk,hl.1,hl.2.1,hl.2.2.1⟩,fun i hi =>
      ⟨⟨hl.2.2.2 i hi,end_le hl _ hi,labels i hi,bd i hi⟩,?_⟩⟩
    obtain ⟨w,l,u⟩ := hs i hi
    refine ⟨⟨⟨inside i hi,?_⟩,?_⟩,?_⟩
    · cases ht : t i
      · exact .inl rfl
      · exact .inr (w ht)
    · cases hf : f i
      · exact .inl rfl
      · exact .inr (l hf)
    · by_cases ht : t i = true
      · exact .inl (.inl ht)
      by_cases hf : f i = true
      · exact .inl (.inr hf)
      exact .inr (u (Bool.eq_false_iff.mpr ht) (Bool.eq_false_iff.mpr hf))

theorem checkRows_layout {G : CSR} {v : Values} {k : Array Nat} {t f : AtomSet}
    (h : G.checkRows v k t f = true) : G.Layout :=
  ((checkRows_iff ..).mp h).1.1

theorem checkRows_visits {G : CSR} {v : Values} {k : Array Nat} {t f : AtomSet}
    (h : G.checkRows v k t f = true) :
    ((List.range G.n).map G.degree).sum = G.dst.size :=
  visits G (checkRows_layout h)

theorem checkGame_iff (G : WinMoveGame) (v : Values) (k : Array Nat) :
    G.checkGame v k = true ↔ G.WF ∧ G.Labels v ∧ k.size = G.n ∧
      SingleRankCert G.game (flatT v) (flatF v) (fun i => k.getD i 0) := by
  rw [checkGame,checkRows_iff]
  refine and_congr_right fun wf => and_congr_right fun hv => ?_
  rw [game_rows wf,and_iff_right (labels_valid hv)]

theorem checkArg_iff (G : ArgFramework) (v : Values) (k : Array Nat) :
    G.checkArg v k = true ↔ G.WF ∧ G.Labels v ∧ k.size = G.n ∧
      SingleRankCert G.dung (flatT v) (flatF v) (fun i => k.getD i 0) := by
  rw [checkArg,checkRows_iff]
  refine and_congr_right fun wf => and_congr_right fun hv => ?_
  rw [dung_rows wf,and_iff_right (labels_valid hv)]

private theorem packRows {G : CSR} {t f : AtomSet} (wf : G.WF) {k : Nat → Nat}
    (bd : ∀ i, i < G.n → k i < G.n) (rows : G.Rows t f k) :
    ∃ rank : Array Nat, rank.size = G.n ∧ (∀ i, i < G.n → rank.getD i 0 < G.n) ∧
      G.Rows t f (fun i => rank.getD i 0) := by
  let a := Array.ofFn fun i : Fin G.n => k i
  have get (i : Nat) (hi : i < G.n) : a.getD i 0 = k i := by
    simp [a,Array.getD_eq_getD_getElem?,hi]
  refine ⟨a,by simp [a],fun i hi => by rw [get i hi]; exact bd i hi,?_⟩
  intro i hi
  dsimp only
  rw [get i hi]
  refine ⟨?_,?_,(rows i hi).2.2⟩
  · intro ht
    obtain ⟨b,hb,hf,lt⟩ := (rows i hi).1 ht
    exact ⟨b,hb,hf,by rwa [get b (wf.2 i hi b hb)]⟩
  · intro hf b hb
    rw [get b (wf.2 i hi b hb)]
    exact (rows i hi).2.1 hf b hb

theorem checkGame_exact (G : WinMoveGame) (v : Values) :
    (∃ k, G.checkGame v k = true) ↔ G.WF ∧ G.Labels v ∧ G.GameModel (flatT v) (flatF v) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨wf,hv,_,cert⟩ := (checkGame_iff ..).mp h
    exact ⟨wf,hv,(game_exact wf ..).mp ⟨_,cert⟩⟩
  · rintro ⟨wf,hv,h⟩
    obtain ⟨k,c⟩ := (game_exact wf ..).mpr h
    obtain ⟨_,bd,rows⟩ := (game_rows wf ..).mp c
    obtain ⟨a,ha⟩ := packRows wf bd rows
    exact ⟨a,(checkRows_iff ..).mpr ⟨wf,hv,ha⟩⟩

theorem checkArg_exact (G : ArgFramework) (v : Values) :
    (∃ k, G.checkArg v k = true) ↔ G.WF ∧ G.Labels v ∧ G.Grounded (flatT v) (flatF v) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨wf,hv,_,cert⟩ := (checkArg_iff ..).mp h
    exact ⟨wf,hv,(dung_exact wf ..).mp ⟨_,cert⟩⟩
  · rintro ⟨wf,hv,h⟩
    obtain ⟨k,c⟩ := (dung_exact wf ..).mpr h
    obtain ⟨_,bd,rows⟩ := (dung_rows wf ..).mp c
    obtain ⟨a,ha⟩ := packRows wf bd rows
    exact ⟨a,(checkRows_iff ..).mpr ⟨wf,hv,ha⟩⟩

def drawn (G : CSR) (t f : AtomSet) : AtomSet :=
  fun i => decide (i < G.n) && !t i && !f i

/-- Thapa, arXiv:2611.11756, Definitions 12 and 13. The two decided
sets and draw region may cover only a proper subset of the arena. -/
structure DrawCert (G : CSR) (q : Nat) (w l z : AtomSet) (r : Nat → Nat) : Prop where
  valid : G.Valid w l
  win : ∀ i, w i = true → ∃ b ∈ G.row i, l b = true ∧ r b < r i
  lose : ∀ i, l i = true → ∀ b ∈ G.row i, w b = true ∧ r b < r i
  query : z q = true
  region : ∀ i, z i = true → i < G.n ∧ w i = false ∧ l i = false
  stay : ∀ i, z i = true → ∃ b ∈ G.row i, z b = true
  exitWin : ∀ i, z i = true → ∀ b ∈ G.row i, z b = false → w b = true

theorem thapa_draw_iff {G : CSR} (wf : G.WF) {t f : AtomSet} (h : G.GameModel t f) (q : Nat) :
    G.drawn t f q = true ↔ ∃ w l z r, G.DrawCert q w l z r := by
  obtain ⟨k,c⟩ := (game_exact wf t f).mpr h
  obtain ⟨valid,_,rows⟩ := (game_rows wf t f k).mp c
  have dr (i : Nat) : G.drawn t f i = true ↔ i < G.n ∧ t i = false ∧ f i = false := by
    simp [drawn,and_assoc]
  constructor
  · intro hd
    refine ⟨t,f,G.drawn t f,k,valid,fun i ht => (rows i (valid.1 i ht)).1 ht,
      fun i hf => (rows i (valid.2.1 i hf)).2.1 hf,hd,fun i => (dr i).mp,?_,?_⟩
    · intro i hi
      obtain ⟨hi,ht,hf⟩ := (dr i).mp hi
      obtain ⟨clear,b,hb,tb⟩ := (rows i hi).2.2 ht hf
      exact ⟨b,hb,(dr b).mpr ⟨wf.2 i hi b hb,tb,clear b hb⟩⟩
    · intro i hi b hb out
      obtain ⟨hi,ht,hf⟩ := (dr i).mp hi
      cases tb : t b
      · have := (dr b).mpr ⟨wf.2 i hi b hb,tb,((rows i hi).2.2 ht hf).1 b hb⟩
        exact out.symm.trans this
      · rfl
  · rintro ⟨w,l,z,r,d⟩
    have decided (n : Nat) : ∀ i, r i = n →
        (w i = true → t i = true) ∧ (l i = true → f i = true) := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rintro i rfl
        constructor
        · intro hw
          obtain ⟨b,hb,hl,lt⟩ := d.win i hw
          exact c.closed_t _ (move_rule (d.valid.1 i hw) hb) (by simp)
            (by simpa using (ih _ lt b rfl).2 hl)
        · intro hl
          have hi := d.valid.2.1 i hl
          have all (b : Nat) (hb : b ∈ G.row i) : t b = true :=
            (ih _ (d.lose i hl b hb).2 b rfl).1 (d.lose i hl b hb).1
          cases hf : f i
          · cases ht : t i
            · obtain ⟨b,hb,tb⟩ := ((rows i hi).2.2 ht hf).2
              exact tb.symm.trans (all b hb)
            · obtain ⟨b,hb,fb,_⟩ := (rows i hi).1 ht
              exact (valid.2.2 b (wf.2 i hi b hb) ⟨all b hb,fb⟩).elim
          · rfl
    have region (n : Nat) : ∀ i, k i = n → z i = true → t i = false ∧ f i = false := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rintro i rfl hz
        have hrow := rows i (d.region i hz).1
        constructor
        · apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨b,hb,fb,lt⟩ := hrow.1 ht
          cases zb : z b
          · exact valid.2.2 b (valid.2.1 b fb)
              ⟨(decided _ b rfl).1 (d.exitWin i hz b hb zb),fb⟩
          · exact Bool.noConfusion (fb.symm.trans (ih _ lt b rfl zb).2)
        · apply Bool.eq_false_iff.mpr
          intro hf
          obtain ⟨b,hb,zb⟩ := d.stay i hz
          obtain ⟨tb,lt⟩ := hrow.2.1 hf b hb
          exact Bool.noConfusion (tb.symm.trans (ih _ lt b rfl zb).1)
    exact (dr q).mpr ⟨(d.region q d.query).1,region _ q rfl d.query⟩

/-- 0 is terminal, 1 moves to 0 and 2 and 3 form a draw cycle. -/
def exampleGraph : CSR := ⟨4,#[0,0,1,2,3],#[0,3,2]⟩

theorem example_accepts :
    exampleGraph.checkGame #[2,1,0,0] #[0,1,0,0] = true ∧
    exampleGraph.checkArg #[1,2,0,0] #[0,1,0,0] = true ∧
    exampleGraph.checkGame #[2,1,1,2] #[0,1,2,3] = false ∧
    exampleGraph.checkArg #[1,2,0,0] #[0,0,0,0] = false := by decide

#assert_std_axioms least_unique presents_reduct mixed_monotone alternating_exact mixed_exact
  visits win_gamma dung_gamma defense_gamma game_exact dung_exact game_rows dung_rows
  checkRows_iff checkRows_layout checkRows_visits checkGame_iff checkArg_iff checkGame_exact checkArg_exact thapa_draw_iff example_accepts

end CSR
end Dsig.Logic.WfsAlternating
