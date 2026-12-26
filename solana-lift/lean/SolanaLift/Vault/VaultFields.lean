-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Sends
import SolanaLift.Vault.Shapes

/-!
# What a run on symbols says of every vault among its accounts

A handler is run on symbols with the accounts that it may write (`sweepsOf`). `Ending.good` is asked of each state that it comes to, and is decided: that every write lies in its account, and of each of those
accounts, either that it cannot have been a vault when the run began, or what became of the fields of a vault (`fieldsOk`); and that none is a vault afterwards that was none before. `good_fields` and `good_born`
say so of the memory, for every account that the transaction names: also for a vault that is given in a place where the handler looks for something else.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## Vaults in memory -/

/-- The word at `p`, and zero where there is none. -/
def at0 (g : GuestMem) (p : Nat) : UInt64 := (wd g p).getD 0
/-- The field at `o` of the vault whose header is at `a`. -/
def fld (g : GuestMem) (a o : Nat) : UInt64 := at0 g (a + (aData + o))

def vaultTag' : UInt64 := Kit.word "SSQVAULT"

/-- The account whose header is at `a` is a vault of the program whose address is at `p`. -/
structure VaultAt (g : GuestMem) (p a : Nat) : Prop where
  own : ∀ j, j < 4 → at0 g (a + (aOwner + 8 * j)) = at0 g (p + 8 * j)
  len : at0 g (a + aLen) = .ofNat vaultLen
  tag : fld g a 0 = vaultTag'

/-! ## What cannot be -/

/-- The constant that one of the facts says a word is. -/
def saidOf (fs : List (List Fact)) (v : V) : Option UInt64 := fs.findSome? fun
  | [⟨.eq, a, .lit x, true⟩] => if a = v then some x else none
  | _ => none
/-- The constant that a word is, by itself or by the facts. -/
def constOf (fs : List (List Fact)) : V → Option UInt64
  | .lit x => some x
  | .bin op a b => match constOf fs a, constOf fs b with
    | some x, some y => some (op.val x y)
    | _, _ => saidOf fs (.bin op a b)
  | v => saidOf fs v

/-- Two tests of the same words of which one says that the other does not hold. -/
def opposite (f g : Fact) : Bool := decide (f.a = g.a ∧ f.b = g.b) &&
  ((decide (f.op = g.op) && f.is != g.is) || ((decide (f.op = .eq ∧ g.op = .ne) || decide (f.op = .ne ∧ g.op = .eq)) && f.is == g.is))

def denied (fs : List (List Fact)) (f : Fact) : Bool := refuted fs f || (decide (f.op = .ne) && f.is && decide (f.a = f.b)) ||
  fs.any (fun | [g] => opposite f g | _ => false) || match constOf fs f.a, constOf fs f.b with
  | some x, some y => evalJcc64 f.op x y != f.is
  | _, _ => false

/-- Of some of the facts `fs` none of the tests can be as it says, by what `gs` say. -/
def against (gs fs : List (List Fact)) : Bool := fs.any fun l => l.all (denied gs)
/-- By what they say themselves. -/
def never (fs : List (List Fact)) : Bool := against fs fs
/-- With `gs` they cannot all be. -/
def excludes (gs fs : List (List Fact)) : Bool := against gs (gs ++ fs)
/-- One of the facts has this test, and of its others none can be. -/
def follows (fs : List (List Fact)) (f : Fact) : Bool := fs.any fun l => l.contains f && l.all fun g => g = f || denied fs g

section
variable {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem}

theorem saidOf_ok {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {v : V} {x : UInt64} (q : saidOf fs v = some x) : v.val ε = x := by
  obtain ⟨l, hl, e⟩ := List.exists_of_findSome?_eq_some q
  split at e
  · split at e
    · rename_i a _ q
      cases e; subst q
      obtain ⟨f, hf, k⟩ := h _ hl
      cases List.mem_singleton.1 hf
      simpa [Fact.holds, evalJcc64, V.val] using k
    · cases e
  · cases e

theorem constOf_ok {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) : ∀ {v : V} {x : UInt64}, constOf fs v = some x → v.val ε = x
  | .lit _, _, e => by cases e; rfl
  | .ptr .., _, e | .old .., _, e | .new _, _, e | .low .., _, e => saidOf_ok h e
  | .bin op a b, x, e => by
    unfold constOf at e
    split at e
    · rename_i y z hy hz
      cases e
      simp only [V.val, constOf_ok h hy, constOf_ok h hz]
    · exact saidOf_ok h e

theorem opposite_no {f g : Fact} (o : opposite f g = true) (k : g.holds ε) : ¬ f.holds ε := by
  obtain ⟨op, a, b, is⟩ := f; obtain ⟨op', a', b', is'⟩ := g
  simp only [opposite, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at o
  obtain ⟨⟨rfl, rfl⟩, o⟩ := o
  intro m
  simp only [Fact.holds] at k m
  rcases o with ⟨rfl, ne⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
  · exact ne (m.symm.trans k)
  · simp only [evalJcc64, bne] at k m
    cases h : (a.val ε == b.val ε) <;> rw [h] at k m <;> subst m <;> cases k
  · simp only [evalJcc64, bne] at k m
    cases h : (a.val ε == b.val ε) <;> rw [h] at k m <;> subst k <;> cases m

theorem denied_no {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {f : Fact} (d : denied fs f = true) : ¬ f.holds ε := by
  intro k
  unfold denied at d
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at d
  rcases d with ((d | d) | d) | d
  · exact refuted_no h d k
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨a, b⟩, e⟩ := d
    unfold Fact.holds at k
    rw [a, b, e] at k
    simp [evalJcc64] at k
  · obtain ⟨l, hl, d⟩ := List.any_eq_true.1 d
    split at d
    · obtain ⟨g, hg, q⟩ := h _ hl
      cases List.mem_singleton.1 hg
      exact opposite_no d q k
    · cases d
  · split at d
    · rename_i x y hx hy
      unfold Fact.holds at k
      rw [constOf_ok h hx, constOf_ok h hy] at k
      rw [k] at d; simp at d
    · cases d

theorem against_no {gs fs : List (List Fact)} (hg : ∀ l ∈ gs, ∃ f ∈ l, f.holds ε) (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) : against gs fs = false := by
  rw [Bool.eq_false_iff]
  intro n
  obtain ⟨l, hl, d⟩ := List.any_eq_true.1 n
  obtain ⟨f, hf, k⟩ := h l hl
  exact denied_no hg (List.all_eq_true.mp d f hf) k

theorem never_no {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) : never fs = false := against_no h h

theorem follows_ok {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {f : Fact} (e : follows fs f = true) : f.holds ε := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.1 e
  obtain ⟨g, hg, k⟩ := h l hl
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp (Bool.and_eq_true_iff.1 e).2 g hg) with q | q
  · exact of_decide_eq_true q ▸ k
  · exact absurd k (denied_no h q)
end

/-! ## What is asked of a state -/


/-- What makes the account in region `r` a vault, when `w o` is its word at `o`. -/
def vaultFacts (w : Nat → V) : List (List Fact) :=
  ((List.range 4).map fun j => [⟨.eq, w (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩]) ++ [[⟨.eq, w aLen, .lit (.ofNat vaultLen), true⟩], [⟨.eq, w (aData + 0), .lit vaultTag', true⟩]]
/-- It was one. -/
def wasVault (r : Nat) : List (List Fact) := vaultFacts fun o => .old .b8 r o
/-- The words that make a vault: whose it is, its length and its name. -/
def headWords_ : List Nat := [aOwner, aOwner + 8, aOwner + 16, aOwner + 24, aLen, aData + 0]
/-- It is one now, by those of the words that are known. -/
def isVaultNow (r : Nat) (cs : List Cell) : List (List Fact) := (vaultFacts fun o => .old .b8 r o).zipIdx.filterMap fun (l, i) => match l, Sym.look .b8 r (headWords_.getD i 0) cs with
  | [f], some v => some [{ f with a := v }]
  | _, _ => none

/-- The write lies in one of the regions `U`, and that is the heap or an account. -/
def Cell.inside (U : List Nat) : Cell → Bool
  | .word w r o _ => U.contains r && decide (r ≤ 32) && decide (o + size w ≤ room r)
  | .gone r o n => U.contains r && decide (r ≤ 32) && decide (o + n ≤ room r)
  | .tail r o => U.contains r && decide (r ≤ 32) && decide (o ≤ room r)

/-- What is asked of a state, where `K` are the accounts that were run with. `fields` is for the handler to say, of the region of a vault. -/
def Ending.good (K : List Nat) (who : Nat → Nat) (fields : Nat → Trail → Bool) (born : Nat → Trail → Bool) (o : Trail) : Bool :=
  let s := o.at_.sym
  Sym.look .b8 0 (tagAt - heap) s.cells = some (.old .b8 0 (tagAt - heap)) && s.cells.all (·.inside (regionsOf K who)) && K.all fun i => who i != i ||
    ((fields (i + 1) o || excludes (wasVault (i + 1)) s.facts) &&
     (headWords_.all (fun p => Sym.look .b8 (i + 1) p s.cells = some (.old .b8 (i + 1) p)) || excludes (isVaultNow (i + 1) s.cells) s.facts || born (i + 1) o))

/-! ## What that says of the memory -/

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {K : List Nat} {o : Trail}

/-- What can be read of an account: its header, and as much data as an account may grow by. -/
theorem word_there (W : Whole g D l) (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) {p : Nat} (hp : p + 8 ≤ aData + growth) : ∃ x, wd g (A i + p) = some x := by
  obtain ⟨y, hy⟩ := W.input
  have := B.walked.walk.low i hi; have t := B.walked.walk.top i hi; have := B.walked.high; have := B.walked.low
  simp only [span] at t
  exact load_below B.flat (q := D + l + 24) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl (by omega))

/-- A run's states, of an account that it was run with. -/
structure Region (ε : Env) (U : List Nat) (g : GuestMem) (r a : Nat) : Prop where
  start : ε.g0 = g
  there : r ∈ U
  base : ε.base r = a
  few : r ≤ 32
  pos : 1 ≤ r

theorem Region.old {U : List Nat} {r a : Nat} (R : Region ε U g r a) (p : Nat) : (V.old .b8 r p).val ε = at0 g (a + p) := by
  show (ε.g0.load .b8 (.ofNat (ε.base r + p))).getD 0 = _
  rw [R.start, R.base]; rfl

theorem Region.room_ {U : List Nat} {r a : Nat} (R : Region ε U g r a) : room r = aData + growth := by
  have := R.few; have := R.pos; unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The word that a state says is at `p` is there. -/
theorem Region.now {U : List Nat} {r a : Nat} (R : Region ε U g r a) (H : Holds ε U o.at_.sym g') {p : Nat} (there : ∃ x, wd g (a + p) = some x) (hp : p + 8 ≤ aData + growth) {v : V}
    (hl : Sym.look .b8 r p o.at_.sym.cells = some v) : at0 g' (a + p) = v.val ε := by
  obtain ⟨x, hx⟩ := there
  have := H.field (w := .b8) (o := p) R.there (by rw [R.room_]; exact hp) hl (y := x) (by rw [R.start]; show g.load .b8 (.ofNat (ε.base r + p)) = _; rw [R.base]; exact hx)
  unfold at0
  rw [show wd g' (a + p) = some (v.val ε) from by rw [← R.base]; exact this]; rfl

theorem vaultFacts_hold {w : Nat → V} (h1 : ∀ j, j < 4 → (w (aOwner + 8 * j)).val ε = (V.old .b8 rProg (8 * j)).val ε) (h2 : (w aLen).val ε = .ofNat vaultLen) (h3 : (w (aData + 0)).val ε = vaultTag') :
    ∀ l ∈ vaultFacts w, ∃ f ∈ l, f.holds ε := fun l hl => by
  simp only [vaultFacts, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact ⟨_, List.mem_singleton_self _, by simp only [Fact.holds, evalJcc64, h1 j hj, beq_self_eq_true]⟩
  · exact ⟨_, List.mem_singleton_self _, by simp only [Fact.holds, evalJcc64, h2, V.val, beq_self_eq_true]⟩
  · exact ⟨_, List.mem_singleton_self _, by simp only [Fact.holds, evalJcc64, h3, V.val, beq_self_eq_true]⟩

/-- An account of the run, with its region. -/
theorem region_of (B : Began g0 g c A L D l) (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (lt : ∀ i ∈ K, i < c) {j : Nat} (hj : j ∈ K) (wj : who j = j) : Region ε (regionsOf K who) g (j + 1) (A j) := by
  have := lt j hj; have := B.walked.few
  exact ⟨e0, mem_regionsOf.2 (.inr (.inr (.inr ⟨j, hj, wj, rfl⟩))), by rw [eb]; exact base_acct (by omega), by omega, by omega⟩

theorem prog_val (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (j : Nat) : (V.old .b8 rProg (8 * j)).val ε = at0 g (D + l + 8 * j) := by
  show (ε.g0.load .b8 (.ofNat (ε.base rProg + 8 * j))).getD 0 = _
  rw [e0, eb]; rfl

/-- Nothing is written outside of the accounts that the handler was run with, but for the heap. -/
theorem outside (B : Began g0 g c A L D l) (lt : ∀ i ∈ K, i < c) (H : Holds ε (regionsOf K who) o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L)
    (h : o.at_.sym.cells.all (·.inside (regionsOf K who)) = true) {p : Nat} (hp : input ≤ p) (far : ∀ j ∈ K, who j = j → p + 8 ≤ A j ∨ A j + span (L j) ≤ p) (small : p < 2 ^ 63) : wd g' p = wd g p := by
  have F := H.frame
  rw [e0] at F
  refine F.wd B.flat (by omega) fun w hw => ?_
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
  have ok := List.all_eq_true.mp h cl hc
  have few := B.walked.few
  have h0 : heap + 32768 ≤ input := by decide
  have rd : rData = 33 := rfl
  have rp : rProg = 34 := rfl
  have go : ∀ {r : Nat}, r ∈ regionsOf K who → r ≤ 32 → ∀ {q n : Nat}, q + n ≤ ε.ext r → p + 8 ≤ ε.base r + q ∨ ε.base r + q + n ≤ p := fun {r} hr r32 {q n} hq => by
    rw [ex] at hq; rw [eb]
    rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨j, hj, wj, rfl⟩
    · have e : extOf L 0 = 32768 := rfl
      have b : baseOf A D l 0 = heap := rfl
      rw [e] at hq; rw [b]; omega
    · omega
    · omega
    · have := lt j hj
      have e : extOf L (j + 1) = span (L j) := by unfold extOf; rw [ite_eq_right (by omega)]; rfl
      rw [e] at hq
      rw [base_acct (by omega)]
      have := far j hj wj; omega
  have wide_ : ∀ {r : Nat}, r ∈ regionsOf K who → room r ≤ ε.ext r := fun hr => H.lay.wide _ hr
  cases cl with
  | word w r q v =>
    simp only [Cell.inside, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
    have := wide_ ok.1.1
    exact go ok.1.1 ok.1.2 (n := size w) (by omega)
  | gone r q n =>
    simp only [Cell.inside, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
    have := wide_ ok.1.1
    exact go ok.1.1 ok.1.2 (n := n) (by omega)
  | tail r q =>
    simp only [Cell.inside, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
    have := wide_ ok.1.1
    exact go ok.1.1 ok.1.2 (n := ε.ext r - q) (by omega)

/-- The program's address is as it was. -/
theorem prog_stays (B : Began g0 g c A L D l) (lt : ∀ i ∈ K, i < c) (H : Holds ε (regionsOf K who) o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L)
    (h : o.at_.sym.cells.all (·.inside (regionsOf K who)) = true) (j : Nat) (hj : j < 4) : at0 g' (D + l + 8 * j) = at0 g (D + l + 8 * j) := by
  have := B.walked.low; have := B.walked.high
  unfold at0
  rw [outside B lt H e0 eb ex h (by omega) (fun i hi _ => .inr (by have := B.walked.walk.top i (lt i hi); omega)) (by omega)]

/-- **What `Ending.good` says of an account that the transaction names.** Either nothing of it was written; or it is one of those that the handler was run with, and then what was asked holds of it. -/
theorem good_account (W : Whole g D l) (B : Began g0 g c A L D l) (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) (H : Holds ε (regionsOf K who) o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l)
    (ex : ε.ext = extOf L) {fields born : Nat → Trail → Bool} (h : Ending.good K who fields born o = true) {i : Nat} (hi : i < c) :
    (∀ p, p + 8 ≤ aData + L i + growth → at0 g' (A i + p) = at0 g (A i + p)) ∨
      ∃ j ∈ K, who j = j ∧ A i = A j ∧ (VaultAt g (D + l) (A i) → fields (j + 1) o = true) ∧ (VaultAt g' (D + l) (A i) → VaultAt g (D + l) (A i) ∨ born (j + 1) o = true) := by
  simp only [Ending.good, Bool.and_eq_true] at h
  obtain ⟨⟨-, ins⟩, h⟩ := h
  by_cases hk : ∃ j ∈ K, A i = A j
  · right
    obtain ⟨j', hj', e'⟩ := hk
    obtain ⟨f1, f2, f3⟩ := q.first j' hj'
    have e : A i = A (who j') := e'.trans f3
    generalize who j' = j at f1 f2 e
    have R := region_of (ε := ε) B e0 eb lt f1 f2
    have k := List.all_eq_true.mp h j f1
    simp only [f2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at k
    obtain ⟨k1, k2⟩ := k
    have big : aData + 0 + 8 ≤ aData + growth ∧ aLen + 8 ≤ aData + growth ∧ aOwner + 32 ≤ aData + growth := by decide
    have old : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (A j + p) = some x := fun p hp => word_there W B (lt j f1) hp
    refine ⟨j, f1, f2, e, fun v => ?_, fun v => ?_⟩
    · rcases k1 with k1 | n
      · exact k1
      · rw [e] at v
        have was : ∀ l ∈ wasVault (j + 1), ∃ f ∈ l, f.holds ε :=
          vaultFacts_hold (fun j' hj => by rw [R.old, prog_val e0 eb]; exact v.own j' hj) (by rw [R.old]; exact v.len) (by rw [R.old]; exact v.tag)
        have no := against_no was fun l hl => (List.mem_append.1 hl).elim (was l) (H.facts l)
        exact absurd (n.symm.trans no) (by decide)
    · rw [e] at v ⊢
      rcases k2 with (k2 | n) | k2
      · left
        have same : ∀ p ∈ headWords_, at0 g' (A j + p) = at0 g (A j + p) := fun p hp => by
          have le : p + 8 ≤ aData + growth := (by decide : ∀ p ∈ headWords_, p + 8 ≤ aData + growth) p hp
          rw [R.now H (old p le) le (of_decide_eq_true (List.all_eq_true.mp k2 p hp)), R.old]
        exact ⟨fun j' hj => by rw [← same _ ((by decide : ∀ j, j < 4 → aOwner + 8 * j ∈ headWords_) j' hj), v.own j' hj, prog_stays B lt H e0 eb ex ins j' hj],
          by rw [← same aLen (by decide)]; exact v.len, by unfold fld; rw [← same (aData + 0) (by decide)]; exact v.tag⟩
      · exfalso
        have now_ : ∀ p, p + 8 ≤ aData + growth → ∀ u, Sym.look .b8 (j + 1) p o.at_.sym.cells = some u → u.val ε = at0 g' (A j + p) := fun p le u hu => (R.now H (old p le) le hu).symm
        have own_ : ∀ j', j' < 4 → at0 g' (A j + (aOwner + 8 * j')) = (V.old .b8 rProg (8 * j')).val ε := fun j' hj => by
          rw [prog_val e0 eb, v.own j' hj, prog_stays B lt H e0 eb ex ins j' hj]
        have facts : ∀ l ∈ isVaultNow (j + 1) o.at_.sym.cells, ∃ f ∈ l, f.holds ε := fun l hl => by
          obtain ⟨⟨l', i'⟩, hm, k⟩ := List.mem_filterMap.1 hl
          have at_ : ∀ {p : Nat} {b : V} {l : List Fact}, p + 8 ≤ aData + growth → at0 g' (A j + p) = b.val ε → (match ([⟨.eq, .old .b8 (j + 1) p, b, true⟩] : List Fact), Sym.look .b8 (j + 1) p o.at_.sym.cells with
              | [f], some v => some [{ f with a := v }] | _, _ => none) = some l → ∃ f ∈ l, f.holds ε := fun {p b l} le q k => by
            cases z : Sym.look .b8 (j + 1) p o.at_.sym.cells with
            | none => rw [z] at k; cases k
            | some u => rw [z] at k; cases k; exact ⟨_, List.mem_singleton_self _, by simp only [Fact.holds, evalJcc64, now_ p le u z, q, beq_self_eq_true]⟩
          have m : (l', i') ∈ [([⟨.eq, .old .b8 (j + 1) (aOwner + 8 * 0), .old .b8 rProg (8 * 0), true⟩], 0), ([⟨.eq, .old .b8 (j + 1) (aOwner + 8 * 1), .old .b8 rProg (8 * 1), true⟩], 1),
              ([⟨.eq, .old .b8 (j + 1) (aOwner + 8 * 2), .old .b8 rProg (8 * 2), true⟩], 2), ([⟨.eq, .old .b8 (j + 1) (aOwner + 8 * 3), .old .b8 rProg (8 * 3), true⟩], 3),
              ([⟨.eq, .old .b8 (j + 1) aLen, .lit (.ofNat vaultLen), true⟩], 4), (([⟨.eq, .old .b8 (j + 1) (aData + 0), .lit vaultTag', true⟩] : List Fact), 5)] := hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact at_ (by omega) (own_ 0 (by decide)) k
          · exact at_ (by omega) (own_ 1 (by decide)) k
          · exact at_ (by omega) (own_ 2 (by decide)) k
          · exact at_ (by omega) (own_ 3 (by decide)) k
          · exact at_ (by omega) v.len k
          · exact at_ (p := aData + 0) (b := .lit vaultTag') (by omega) v.tag k
        have no := against_no facts fun l hl => (List.mem_append.1 hl).elim (facts l) (H.facts l)
        exact absurd (n.symm.trans no) (by decide)
      · exact .inr k2
  · left
    intro p hp
    have := B.walked.walk.low i hi; have t := B.walked.walk.top i hi; have := B.walked.high; have := B.walked.low
    have sp : span (L i) = aData + L i + growth := rfl
    unfold at0
    rw [outside B lt H e0 eb ex ins (by omega) (fun j hj _ => ?_) (by omega)]
    rcases B.walked.walk.apart i j hi (lt j hj) with a | a | a
    · exact absurd ⟨j, hj, a.1⟩ hk
    · left; omega
    · right; omega

/-- The word that says which instruction it is stays. -/
theorem good_tag (H : Holds ε (regionsOf K who) o.at_.sym g') (e0 : ε.g0 = g) {fields born : Nat → Trail → Bool} (h : Ending.good K who fields born o = true) {t : UInt64} (ht : wd g tagAt = some t) : wd g' tagAt = some t := by
  simp only [Ending.good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact tag_kept H (mem_regionsOf.2 (.inl rfl)) h.1.1 (by rw [e0]; exact ht)

end
#assert_std_axioms never_no outside good_account good_tag
end SolanaLift.Vault
