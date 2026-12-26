-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Alone
import SolanaLift.Vault.Sweep

/-!
# Every way the accounts can be the same

Whoever sends an instruction names its accounts, and may name one twice. `shapes c` are all the ways in which `c` accounts can coincide, and `shaped` that the accounts of a run are in one of them. So
a check of each of these, by running the handler, is one of whatever anybody sends, and no premise says that accounts differ.

`swept` runs a handler from where it begins; `leaves` is that no state it comes to has written a word that the vault's port is read from.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

/-- Each account's first of its kind. -/
def whoOf (l : List Nat) (i : Nat) : Nat := l.getD i i

def shapes : Nat → List (List Nat)
  | 0 => [[]]
  | c + 1 => (shapes c).flatMap fun l => (l ++ [c]) :: ((List.range c).filter fun j => whoOf l j = j).map fun j => l ++ [j]

theorem shaped (A : Nat → Nat) : ∀ c, ∃ l ∈ shapes c, l.length = c ∧ Same c A (whoOf l)
  | 0 => ⟨[], List.mem_singleton_self _, rfl, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | c + 1 => by
    obtain ⟨l, hl, len, S⟩ := shaped A c
    have old : ∀ x i, i < c → whoOf (l ++ [x]) i = whoOf l i := fun x i hi => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have new : ∀ x, whoOf (l ++ [x]) c = x := fun x => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
    by_cases h : ∃ j, j < c ∧ whoOf l j = j ∧ A j = A c
    · obtain ⟨j, hj, e, a⟩ := h
      refine ⟨l ++ [j], ?_, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · exact List.mem_flatMap.2 ⟨l, hl, List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [e]⟩, rfl⟩)⟩
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, old _ j hj]; exact ⟨by omega, e, a.symm⟩
      · have no : ∀ {i}, i < c + 1 → whoOf (l ++ [j]) i = i → i < c := fun {i} hi e => by
          by_cases c' : i < c
          · exact c'
          · obtain rfl : i = c := by omega
            rw [new] at e; omega
        have hi := no hi ei; have hk := no hk ek
        rw [old _ _ hi] at ei; rw [old _ _ hk] at ek
        exact S.apart i k hi hk ei ek ne
    · refine ⟨l ++ [c], List.mem_flatMap.2 ⟨l, hl, List.mem_cons_self⟩, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, new]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      · by_cases c1 : i < c <;> by_cases c2 : k < c
        · rw [old _ _ c1] at ei; rw [old _ _ c2] at ek; exact S.apart i k c1 c2 ei ek ne
        · obtain rfl : k = c := by omega
          rw [old _ _ c1] at ei; exact fun a => h ⟨i, c1, ei, a⟩
        · obtain rfl : i = c := by omega
          rw [old _ _ c2] at ek; exact fun a => h ⟨k, c2, ek, a.symm⟩
        · omega

/-- The loops of a statement. -/
def Stm.loops : Stm → List Stm
  | .seq a b => a.loops ++ b.loops
  | .unless _ s => s.loops
  | .loop s t => .loop s t :: s.loops
  | _ => []

/-- Two things were found that cannot both be: a word is two constants. Or one that cannot: of some words, that one is not itself. -/
def absurd_ (s : Sym) : Bool := s.facts.any fun l => (l.all fun f => f.op = .ne && f.is && decide (f.a = f.b) || refuted s.facts f) || match l with
  | [⟨.eq, v, .lit x, true⟩] => s.facts.any fun m => match m with
    | [⟨.eq, u, .lit y, true⟩] => decide (u = v ∧ x ≠ y)
    | _ => false
  | _ => false

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

theorem not_absurd {ε : Env} {U : List Nat} {s : Sym} (H : Holds ε U s g) : absurd_ s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨f, hf, k⟩ := H.facts l hl
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp h f hf) with this | this
    case inr => exact refuted_no H.facts this k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨a, b⟩, e⟩ := this
    unfold Fact.holds at k
    rw [a, b, e] at k
    simp [evalJcc64] at k
  split at h
  · rename_i v x
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    split at h
    · rename_i u y
      have a := H.fact hl; have b := H.fact hm
      obtain ⟨rfl, ne⟩ := of_decide_eq_true h
      simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val] at a b
      exact ne (a.symm.trans b)
    · cases h
  · cases h

theorem start_tight (c : Nat) (who : Nat → Nat) {k : List Stm} : Trail.tight ⟨⟨start c who, [], k⟩, []⟩ = true := by
  simp only [Trail.tight, Sym.scoped, start, List.all_cons, List.all_nil, List.all_map, Bool.and_true, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

/-- **A handler, run from where it begins to its end.** -/
theorem swept (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (q : Same c A who) {J : List Join} {h : Stm} {n k d : Nat} {outs : List Trail}
    (e : sweep (regions c who) J n ⟨⟨start c who, [], [h]⟩, []⟩ = some outs) (r : h.eval S statements (k + 1) d g = .ok g') :
    ∃ o ∈ outs, ∃ ε, ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regions c who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regions c who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regions c who) := by
  have low : ∀ r ∈ regions c who, 1 ≤ r → r ≤ 32 → input ≤ baseOf A D l r := fun r hr h1 h2 => by
    have := B.walked.few
    rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · rw [base_acct (by omega)]; have := B.walked.walk.low i hi; omega
  obtain ⟨o, ho, ε, G, H, l, v⟩ := sweep_sound T Y n e (start_tight c who) (start_holds B.flat B.walked q) ⟨start_long B.walked, low⟩ (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one r)
  exact ⟨o, ho, ε, G.base, G.ext, G.g0, H, l, v⟩

/-- Run for `c` accounts in every shape, each state that it comes to is as `ok` says, but for those that cannot be. -/
def sweeps (c : Nat) (J : (Nat → Nat) → List Join) (h : Stm) (n : Nat) (ok : (Nat → Nat) → Trail → Bool) : Bool :=
  (shapes c).all fun l => match sweep (regions c (whoOf l)) (J (whoOf l)) n ⟨⟨start c (whoOf l), [], [h]⟩, []⟩ with
    | some outs => outs.all fun o => absurd_ o.at_.sym || ok (whoOf l) o
    | none => false

theorem sweeps_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {J : (Nat → Nat) → List Join} {h : Stm} {n k d : Nat} {ok : (Nat → Nat) → Trail → Bool} (e : sweeps c J h n ok = true)
    (r : h.eval S statements (k + 1) d g = .ok g') : ∃ who o ε, Same c A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regions c who) o.at_.sym g' ∧
      (∀ x ∈ o.at_.log, x.holds S ε (regions c who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regions c who) := by
  obtain ⟨w, hw, -, q⟩ := shaped A c
  have := List.all_eq_true.mp e w hw
  split at this
  · rename_i outs ho
    obtain ⟨o, hm, ε, r⟩ := swept T Y B q ho r
    have k := List.all_eq_true.mp this o hm
    rw [not_absurd r.2.2.2.1, Bool.false_or] at k
    exact ⟨_, o, ε, q, k, r⟩
  · cases this

/-- **Whatever accounts are given, such a handler leaves the port**: the vault, which is account `i`, or the one before it that is the same. -/
theorem leaves_port (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {J : (Nat → Nat) → List Join} {h : Stm} {n k d i : Nat} (hi : i < c) (e : sweeps c J h n (fun who o => untouches o.at_ (who i + 1)) = true)
    (r : h.eval S statements (k + 1) d g = .ok g') {P : Port} {rent : Nat} (hV : Held P rent g (A i)) : Held P rent g' (A i) ∧ TagSame g g' := by
  obtain ⟨who, o, ε, q, says, eb, -, e0, K, -, -⟩ := sweeps_ok T Y B e r
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first i hi
  rw [f3] at hV ⊢
  exact untouched K eb e0 (i := who i) (by omega) (mem_regions.2 (.inl rfl)) (mem_regions.2 (.inr (.inr (.inr ⟨who i, by omega, f2, rfl⟩)))) says hV

/-! ## Of some of the accounts

A handler may take as many accounts as are given, or more than there are shapes of to run through. Of an account that it only reads nothing need be known, so it is run with those it writes, `K`, and the
others have no region: a word read of them is one that the runtime gave. -/

/-- The first of `K` that account `i` is, where `l` is the shape of `K`. -/
def whoAt (K l : List Nat) (i : Nat) : Nat := K.getD (whoOf l (K.idxOf i)) i

def regionsOf (K : List Nat) (who : Nat → Nat) : List Nat := 0 :: rData :: rProg :: K.filterMap fun i => if who i = i then some (i + 1) else none

/-- What is known of the heap where a handler begins: where the instruction and those accounts are, not how many there are. -/
def begins (K : List Nat) (who : Nat → Nat) : Sym :=
  ⟨.word .b8 0 (dataAt - heap) (.ptr rData 0) :: .word .b8 0 (idAt - heap) (.ptr rProg 0) :: K.map fun i => .word .b8 0 (table + 8 * i - heap) (.ptr (who i + 1) 0), [], 0⟩

/-- `who i` is the first of `K` that account `i` is. -/
structure SameOf (K : List Nat) (A : Nat → Nat) (who : Nat → Nat) : Prop where
  first : ∀ i ∈ K, who i ∈ K ∧ who (who i) = who i ∧ A i = A (who i)
  apart : ∀ i ∈ K, ∀ j ∈ K, who i = i → who j = j → i ≠ j → A i ≠ A j

theorem mem_regionsOf {K : List Nat} {r : Nat} : r ∈ regionsOf K who ↔ r = 0 ∨ r = rData ∨ r = rProg ∨ ∃ i ∈ K, who i = i ∧ r = i + 1 := by
  simp only [regionsOf, List.mem_cons, List.mem_filterMap]
  refine or_congr_right (or_congr_right (or_congr_right ⟨?_, ?_⟩))
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i e; cases h; exact ⟨i, hi, e, rfl⟩
    · cases h
  · rintro ⟨i, hi, e, rfl⟩; exact ⟨i, hi, by simp [e]⟩

theorem shapedIn (ls : List (List Nat)) (A : Nat → Nat) {K : List Nat} (nd : K.Nodup) (sh : ∃ l ∈ ls, l.length = K.length ∧ Same K.length (fun n => A (K.getD n 0)) (whoOf l)) : ∃ l ∈ ls, SameOf K A (whoAt K l) := by
  obtain ⟨l, hl, len, S⟩ := sh
  have at_ : ∀ {i}, i ∈ K → K.idxOf i < K.length ∧ K.getD (K.idxOf i) 0 = i := fun {i} h => by
    have lt := List.idxOf_lt_length_iff.2 h
    exact ⟨lt, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_idxOf lt]⟩
  have get : ∀ {n d : Nat}, n < K.length → K.getD n d = K.getD n 0 ∧ K.getD n 0 ∈ K ∧ K.idxOf (K.getD n 0) = n := fun {n d} h => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, true_and]
    exact ⟨List.getElem_mem h, nd.idxOf_getElem n h⟩
  have who_ : ∀ {i}, i ∈ K → whoOf l (K.idxOf i) < K.length ∧ whoAt K l i = K.getD (whoOf l (K.idxOf i)) 0 := fun {i} h => by
    have lt : whoOf l (K.idxOf i) < K.length := Nat.lt_of_le_of_lt (S.first _ (at_ h).1).1 (at_ h).1
    exact ⟨lt, (get lt).1⟩
  refine ⟨l, hl, ⟨fun i hi => ?_, fun i hi j hj ei ej ne => ?_⟩⟩
  · obtain ⟨lt, e⟩ := who_ hi
    obtain ⟨-, m, ix⟩ := get (d := 0) lt
    obtain ⟨-, f2, f3⟩ := S.first _ (at_ hi).1
    refine ⟨by rw [e]; exact m, ?_, ?_⟩
    · rw [e, (who_ m).2, ix, f2]
    · rw [e]; rw [(at_ hi).2] at f3; exact f3
  · have own : ∀ {i}, i ∈ K → whoAt K l i = i → whoOf l (K.idxOf i) = K.idxOf i := fun {i} hi ei => by
      obtain ⟨lt, e⟩ := who_ hi
      have := (get (d := 0) lt).2.2
      rw [← e, ei] at this; exact this.symm
    have := S.apart _ _ (at_ hi).1 (at_ hj).1 (own hi ei) (own hj ej) fun e => ne (by rw [← (at_ hi).2, ← (at_ hj).2, e])
    rwa [(at_ hi).2, (at_ hj).2] at this

theorem shapedOf (A : Nat → Nat) {K : List Nat} (nd : K.Nodup) : ∃ l ∈ shapes K.length, SameOf K A (whoAt K l) := shapedIn _ A nd (shaped (fun n => A (K.getD n 0)) K.length)

theorem own_region {K : List Nat} {i : Nat} (hi : i < 32) (h : i + 1 ∈ regionsOf K who) : i ∈ K ∧ who i = i := by
  have rd : rData = 33 := rfl
  have rp : rProg = 34 := rfl
  rcases mem_regionsOf.1 h with h | h | h | ⟨k, hk, e, h⟩
  · omega
  · omega
  · omega
  · obtain rfl : i = k := by omega
    exact ⟨hk, e⟩

theorem begins_holds {K : List Nat} (F : Flat g) (w : Walked g c A L D l) (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) : Holds ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regionsOf K who) (begins K who) g := by
  have few := w.few
  have t0 : table = 12884901920 := rfl
  have h0 : heap = 12884901888 := rfl
  let ws : List (Nat × V) := (dataAt - heap, .ptr rData 0) :: (idAt - heap, .ptr rProg 0) :: K.map fun i => (table + 8 * i - heap, .ptr (who i + 1) 0)
  have e : begins K who = ⟨ws.map fun x => .word .b8 0 x.1 x.2, [], 0⟩ := by simp only [begins, ws, List.map_cons, List.map_map]; rfl
  rw [e]
  refine fresh (ε := ⟨baseOf A D l, extOf L, fun _ => 0, g⟩) F (lay_on w (fun r hr => (mem_regionsOf.1 hr).imp_right (.imp_right (.imp_right fun ⟨i, h1, _, h2⟩ => ⟨i, lt i h1, h2⟩))) fun i j hi hj mi mj ne => ?_) fun x hx y hy => ?_
  · obtain ⟨i1, i2⟩ := own_region (by omega) mi; obtain ⟨j1, j2⟩ := own_region (by omega) mj
    exact q.apart i i1 j j1 i2 j2 ne
  simp only [ws, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
  · have hy : wd g dataAt = some y := hy
    rw [w.data] at hy; cases hy; rfl
  · have hy : wd g idAt = some y := hy
    rw [w.prog] at hy; cases hy; rfl
  · have hy : wd g (heap + (table + 8 * i - heap)) = some y := hy
    have := lt i hi
    rw [show heap + (table + 8 * i - heap) = table + 8 * i by omega, w.walk.table i this, (q.first i hi).2.2] at hy
    cases hy
    have := lt _ (q.first i hi).1
    show _ = UInt64.ofNat (baseOf A D l (who i + 1) + 0)
    rw [base_acct (by omega)]; rfl

/-- A run of some statements from where a handler begins, with the accounts `K`. -/
theorem sweepOf_ran (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) {J : List Join} {n : Nat} {ss : List Stm} {outs : List Trail}
    (e : sweep (regionsOf K who) J n ⟨⟨begins K who, [], ss⟩, []⟩ = some outs) (r : Runs S statements ss g g') : ∃ o ∈ outs, ∃ ε, ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
      Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who) := by
  have few := B.walked.few
  have low : ∀ r ∈ regionsOf K who, 1 ≤ r → r ≤ 32 → input ≤ baseOf A D l r := fun r hr h1 h2 => by
    rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · have := lt i hi; rw [base_acct (by omega)]; have := B.walked.walk.low i (by omega); omega
  have long : Env.Long ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regionsOf K who) := by
    intro r hr h1 h2
    rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · have := lt i hi
      show aData + ((g.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0).toNat ≤ extOf L (i + 1)
      rw [base_acct (by omega), show g.load .b8 (.ofNat (A i + aLen)) = some (.ofNat (L i)) from B.walked.walk.len i (by omega)]
      have := B.walked.walk.most i (by omega); simp only [maxLen] at this
      rw [Option.getD_some, lit_toNat (by omega)]
      unfold extOf rData rProg; rw [ite_eq_right (by omega)]
      show aData + L i ≤ aData + L i + growth; omega
  have tt : Trail.tight ⟨⟨begins K who, [], ss⟩, []⟩ = true := by
    simp only [Trail.tight, Sym.scoped, begins, List.all_cons, List.all_nil, List.all_map, Bool.and_true, Bool.and_eq_true]
    exact ⟨rfl, rfl, List.all_eq_true.mpr fun _ _ => rfl⟩
  obtain ⟨o, hm, ε, G, H, l1, v1⟩ := sweep_sound T Y n e tt (begins_holds B.flat B.walked lt q) ⟨long, low⟩ (fun _ h => by cases h) (fun _ h => by cases h) r
  exact ⟨o, hm, ε, G.base, G.ext, G.g0, H, l1, v1⟩

/-- As `sweeps`, with the accounts `K`. -/
def sweepsIn (ls : List (List Nat)) (K : List Nat) (J : (Nat → Nat) → List Join) (h : Stm) (n : Nat) (ok : (Nat → Nat) → Trail → Bool) : Bool :=
  ls.all fun l => match sweep (regionsOf K (whoAt K l)) (J (whoAt K l)) n ⟨⟨begins K (whoAt K l), [], [h]⟩, []⟩ with
    | some outs => outs.all fun o => absurd_ o.at_.sym || ok (whoAt K l) o
    | none => false

/-- In every shape of them. -/
def sweepsOf (K : List Nat) (J : (Nat → Nat) → List Join) (h : Stm) (n : Nat) (ok : (Nat → Nat) → Trail → Bool) : Bool := sweepsIn (shapes K.length) K J h n ok

/-- Some shapes and then the others: a run through all at once may be more than the kernel has room for. -/
theorem sweepsIn_cut {ls : List (List Nat)} {K : List Nat} {J : (Nat → Nat) → List Join} {h : Stm} {n : Nat} {ok : (Nat → Nat) → Trail → Bool} (k : Nat) (a : sweepsIn (ls.take k) K J h n ok = true)
    (b : sweepsIn (ls.drop k) K J h n ok = true) : sweepsIn ls K J h n ok = true := by
  unfold sweepsIn at *
  rw [← List.take_append_drop k ls, List.all_append, a, b]; rfl

theorem sweptIn (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (lt : ∀ i ∈ K, i < c) {ls : List (List Nat)} {w : List Nat} (q : SameOf K A (whoAt K w)) (hw : w ∈ ls)
    {J : (Nat → Nat) → List Join} {h : Stm} {n k d : Nat} {ok : (Nat → Nat) → Trail → Bool}
    (e : sweepsIn ls K J h n ok = true) (r : h.eval S statements (k + 1) d g = .ok g') : ∃ who o ε, SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
      Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who) := by
  have := List.all_eq_true.mp e w hw
  split at this
  · rename_i outs ho
    obtain ⟨o, hm, ε, r⟩ := sweepOf_ran T Y B lt q ho (Runs.one r)
    have k := List.all_eq_true.mp this o hm
    rw [not_absurd r.2.2.2.1, Bool.false_or] at k
    exact ⟨_, o, ε, q, k, r⟩
  · cases this

theorem sweepsOf_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {J : (Nat → Nat) → List Join} {h : Stm} {n k d : Nat} {ok : (Nat → Nat) → Trail → Bool}
    (e : sweepsOf K J h n ok = true) (r : h.eval S statements (k + 1) d g = .ok g') : ∃ who o ε, SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
      Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who) := by
  obtain ⟨w, hw, q⟩ := shapedOf A nd
  exact sweptIn T Y B lt q hw e r

/-- Read the events of a successful handler at the walked addresses, with
the same environment for each event, the final state and the syscall log.
A note uses zero if the load from the event's output memory is absent. -/
theorem handler_events (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {J : (Nat → Nat) → List Join} {h : Stm} {n k d : Nat} {ok : (Nat → Nat) → Trail → Bool}
    (e : sweepsOf K J h n ok = true) (r : h.eval S statements (k + 1) d g = .ok g') :
    ∃ who o, ∃ ε : Env,
      (SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
        Holds ε (regionsOf K who) o.at_.sym g' ∧ ∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧
      ∀ event ∈ o.evs, ∃ before after,
        Holds ε (regionsOf K who) ⟨event.cells, [], event.given⟩ before ∧
        event.act.does S (baseOf A D l) before after ∧
        ∀ j r off, event.notes[j]? = some (r, off) →
          ε.gave (event.given + j) = (after.load .b8 (.ofNat (baseOf A D l r + off))).getD 0 := by
  obtain ⟨who, o, ε, q, ho, eb, ex, e0, final, log, events⟩ := sweepsOf_ok T Y B nd lt e r
  refine ⟨who, o, ε, ⟨q, ho, eb, ex, e0, final, log⟩, ?_⟩
  intro event he
  obtain ⟨before, after, holds, did, notes⟩ := events event he
  rw [← eb]
  exact ⟨before, after, holds, did, notes⟩

/-! ## Of accounts of which some are never one

A handler that asks first how many accounts it has and then `apart r ps` refuses to have two of a pair in `ps` be one account. So only the shapes that are left (`shapesBut`) have to be run through, and they are made without the others. -/

/-- The shapes in which no two of these pairs of places are one. -/
def shapesBut (ps : List (Nat × Nat)) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (shapesBut ps n).flatMap fun l => (l ++ [n]) :: ((List.range n).filter fun j => whoOf l j = j && !((List.range n).any fun i => whoOf l i = j && (ps.contains (i, n) || ps.contains (n, i)))).map (l ++ [·])

theorem shapedBut (A : Nat → Nat) {ps : List (Nat × Nat)} : ∀ c, (∀ p ∈ ps, p.1 < c → p.2 < c → A p.1 ≠ A p.2) → ∃ l ∈ shapesBut ps c, l.length = c ∧ Same c A (whoOf l)
  | 0, _ => ⟨[], List.mem_singleton_self _, rfl, ⟨fun _ h => by omega, fun _ _ h => by omega⟩⟩
  | c + 1, no => by
    obtain ⟨l, hl, len, S⟩ := shapedBut A c fun p hp h1 h2 => no p hp (by omega) (by omega)
    have old : ∀ x i, i < c → whoOf (l ++ [x]) i = whoOf l i := fun x i hi => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have new : ∀ x, whoOf (l ++ [x]) c = x := fun x => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
    by_cases h : ∃ j, j < c ∧ whoOf l j = j ∧ A j = A c
    · obtain ⟨j, hj, e, a⟩ := h
      refine ⟨l ++ [j], ?_, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · refine List.mem_flatMap.2 ⟨l, hl, List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩, rfl⟩)⟩
        simp only [e, decide_true, Bool.true_and, Bool.not_eq_true']
        rw [Bool.eq_false_iff]
        intro q
        obtain ⟨i, hi, q⟩ := List.any_eq_true.1 q
        have hi := List.mem_range.1 hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at q
        have ia : A i = A c := by rw [(S.first i hi).2.2, q.1, a]
        rcases q.2 with m | m
        · exact no _ m (by dsimp only; omega) (by dsimp only; omega) ia
        · exact no _ m (by dsimp only; omega) (by dsimp only; omega) ia.symm
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, old _ j hj]; exact ⟨by omega, e, a.symm⟩
      · have no : ∀ {i}, i < c + 1 → whoOf (l ++ [j]) i = i → i < c := fun {i} hi e => by
          by_cases c' : i < c
          · exact c'
          · obtain rfl : i = c := by omega
            rw [new] at e; omega
        have hi := no hi ei; have hk := no hk ek
        rw [old _ _ hi] at ei; rw [old _ _ hk] at ek
        exact S.apart i k hi hk ei ek ne
    · refine ⟨l ++ [c], List.mem_flatMap.2 ⟨l, hl, List.mem_cons_self⟩, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, new]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      · by_cases c1 : i < c <;> by_cases c2 : k < c
        · rw [old _ _ c1] at ei; rw [old _ _ c2] at ek; exact S.apart i k c1 c2 ei ek ne
        · obtain rfl : k = c := by omega
          rw [old _ _ c1] at ei; exact fun a => h ⟨i, c1, ei, a⟩
        · obtain rfl : i = c := by omega
          rw [old _ _ c2] at ek; exact fun a => h ⟨k, c2, ek, a.symm⟩
        · omega

/-- What a handler that begins so has: it is `apart r ps`, and the rest. -/
theorem apart_first (B : Began g0 g c A L D l) {r : Nat} {ps : List (Nat × Nat)} {k d : Nat} {u : GuestMem} (lt : ∀ p ∈ ps, p.1 < c ∧ p.2 < c) (e : (Crossing.apart r ps).eval S statements (k + 1) d g = .ok u) :
    u = g ∧ ∀ p ∈ ps, A p.1 ≠ A p.2 := by
  have few := B.walked.few
  have one : ∀ {p : Nat × Nat}, p.1 < c ∧ p.2 < c → ∀ {u : GuestMem} {k d : Nat}, (must r (ne (acct p.1) (acct p.2))).eval S statements (k + 1) d g = .ok u → u = g ∧ A p.1 ≠ A p.2 := fun {p} h {u k d} e => by
    obtain ⟨t, rfl⟩ := must_ok e
    obtain ⟨x, y, h1, h2, n⟩ := ne_held t
    refine ⟨rfl, fun q => n ?_⟩
    rw [show (acct p.1).val _ = wd _ (table + 8 * p.1) from at_val _ _, B.walked.walk.table _ h.1] at h1
    rw [show (acct p.2).val _ = wd _ (table + 8 * p.2) from at_val _ _, B.walked.walk.table _ h.2] at h2
    cases h1; cases h2; rw [q]
  unfold Crossing.apart at e
  induction ps generalizing u k d with
  | nil => cases e; exact ⟨rfl, fun _ h => by cases h⟩
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨a, b⟩ := one (lt p List.mem_cons_self) (u := u) e
      exact ⟨a, fun q hq => by cases List.mem_singleton.1 hq; exact b⟩
    | cons q ps =>
      obtain ⟨m, e1, e2⟩ := Res.bind_ok e
      obtain ⟨rfl, b⟩ := one (lt p List.mem_cons_self) (u := m) e1
      obtain ⟨a, b'⟩ := ih (fun x hx => lt x (List.mem_cons_of_mem _ hx)) e2
      exact ⟨a, fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ b) (b' x)⟩

/-- As `sweepsOf`, but for the shapes in which two accounts of a pair in `ps` are one. -/
def sweepsBut (ps : List (Nat × Nat)) (K : List Nat) (J : (Nat → Nat) → List Join) (h : Stm) (n : Nat) (ok : (Nat → Nat) → Trail → Bool) : Bool :=
  sweepsIn (shapesBut (ps.map fun p => (K.idxOf p.1, K.idxOf p.2)) K.length) K J h n ok

/-- **A handler that asks first that they are apart is run in the shapes that are left.** -/
theorem sweepsBut_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {ps : List (Nat × Nat)} (mem : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K)
    {J : (Nat → Nat) → List Join} {h : Stm} {n k d r : Nat} {ok : (Nat → Nat) → Trail → Bool} (first : ∃ r' q t, h = .seq (must r' q) (.seq (Crossing.apart r ps) t))
    (e : sweepsBut ps K J h n ok = true) (x : h.eval S statements (k + 1) d g = .ok g') : ∃ who o ε, SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
      Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who) := by
  obtain ⟨r', q', t, rfl⟩ := first
  obtain ⟨u, e0, e1⟩ := Res.bind_ok x
  obtain ⟨-, rfl⟩ := must_ok e0
  obtain ⟨u, e1, -⟩ := Res.bind_ok e1
  have no := (apart_first B (fun p hp => ⟨lt _ (mem p hp).1, lt _ (mem p hp).2⟩) e1).2
  obtain ⟨w, hw, q⟩ := shapedIn (shapesBut (ps.map fun p => (K.idxOf p.1, K.idxOf p.2)) K.length) A nd (shapedBut (fun n => A (K.getD n 0)) K.length fun p hp _ _ => by
    obtain ⟨p, hq, rfl⟩ := List.mem_map.1 hp
    have at_ : ∀ {i}, i ∈ K → K.getD (K.idxOf i) 0 = i := fun {i} h => by
      have lt := List.idxOf_lt_length_iff.2 h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_idxOf lt]
    show A (K.getD (K.idxOf p.1) 0) ≠ A (K.getD (K.idxOf p.2) 0)
    rw [at_ (mem p hq).1, at_ (mem p hq).2]; exact no p hq)
  exact sweptIn T Y B lt q hw e x

/-- Every run of the handler, given the accounts `K`, ends in a state that is as `ok` says. -/
def EndsAs (S : Runtime) (K : List Nat) (h : Stm) (ok : (Nat → Nat) → Trail → Bool) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → (∀ i ∈ K, i < c) → h.eval S statements (n + 1) 1 g = .ok g' →
    ∃ who o ε, SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧
      Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who)

theorem endsAs_of (T : Tidy' S) (Y : SystemDoes S) {K : List Nat} (nd : K.Nodup) {J : (Nat → Nat) → List Join} {h : Stm} {n : Nat} {ok : (Nat → Nat) → Trail → Bool} (e : sweepsOf K J h n ok = true) : EndsAs S K h ok :=
  fun B lt r => sweepsOf_ok T Y B nd lt e r
theorem endsAs_but (T : Tidy' S) (Y : SystemDoes S) {K : List Nat} (nd : K.Nodup) {ps : List (Nat × Nat)} (mem : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K) {J : (Nat → Nat) → List Join} {h : Stm} {n r : Nat}
    {ok : (Nat → Nat) → Trail → Bool} (first : ∃ r' q t, h = .seq (must r' q) (.seq (Crossing.apart r ps) t)) (e : sweepsBut ps K J h n ok = true) : EndsAs S K h ok :=
  fun B lt x => sweepsBut_ok T Y B nd lt mem first e x

end
#assert_std_axioms handler_events shaped sweeps_ok leaves_port sweepsOf_ok sweepsBut_ok endsAs_of endsAs_but
end SolanaLift.Vault
