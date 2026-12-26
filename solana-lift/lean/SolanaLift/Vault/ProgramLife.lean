-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept
import SolanaLift.Vault.Lands

/-!
# The program's other instructions, and which vault a run is of

Three instructions take no vault: a check is made (`TAKE_CHECK`), a check is closed (`CHECK_CLOSE`), and an account that is home goes to its program (`BACK`). `take_foot`, `check_close_foot` and
`back_foot` say what each did to every account of its transaction, for the books of any vault whatever.

`vault_there`: a handler that has a vault goes through only where that account is this program's and has a vault's name.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

/-! ## A piece of the text, in one shape -/

/-- Each state that the statements come to is as `ok` says, but for those that cannot be. -/
def runOk (Ks : List Nat) (who : Nat → Nat) (J : List Join) (ss : List Stm) (n : Nat) (ok : Trail → Bool) : Bool :=
  match sweep (regionsOf Ks who) J n ⟨⟨begins Ks who, [], ss⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || ok o
  | none => false

theorem runOk_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {J : List Join} {ss : List Stm} {n : Nat} {ok : Trail → Bool}
    (e : runOk Ks who J ss n ok = true) (r : Runs S statements ss g g') : ∃ o ε, ok o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regionsOf Ks who) o.at_.sym g' ∧
      ∀ e ∈ o.evs, e.holds S ε (regionsOf Ks who) := by
  unfold runOk at e
  split at e
  · rename_i outs ho
    obtain ⟨o, hm, ε, eb, ex, e0, H, -, evs⟩ := sweepOf_ran T Y B lt q ho r
    have k := List.all_eq_true.mp e o hm
    rw [not_absurd H, Bool.false_or] at k
    exact ⟨o, ε, k, eb, ex, e0, H, evs⟩
  · cases e

/-! ## What a run did to each account, whatever the vault -/

/-- Every account of the transaction is as it was and has no less, or is one of which `spec` speaks. -/
theorem touched (B : Began g0 g c A L D l) (W : Whole g D l) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) {spec : Nat → Bool} (hh : housed (regionsOf Ks who) o.at_.sym.cells = true)
    (t : (Ks.all fun i => who i != i || plain (regionsOf Ks who) (i + 1) o || spec i) = true) (i : Nat) (hi : i < c) :
    ((Acc.mk g (A i)).Like ⟨g', A i⟩ ∧ ((Acc.mk g (A i)).len ≠ 0 → ∃ m n, (Acc.mk g (A i)).hw aLamports = some m ∧ (Acc.mk g' (A i)).hw aLamports = some n ∧ m.toNat ≤ n.toNat)) ∨
      ∃ j ∈ Ks, who j = j ∧ A i = A j ∧ spec j = true := by
  have few := B.walked.few
  have tt : ∀ j ∈ Ks, who j = j → plain (regionsOf Ks who) (j + 1) o = true ∨ spec j = true := fun j hj wj => by
    have := List.all_eq_true.mp t j hj
    simpa only [Bool.or_eq_true, bne_iff_ne, wj, ne_eq, not_true, false_or] using this
  have t2 : (Ks.all fun i => who i != i || tame (regionsOf Ks who) (i + 1) o.at_.sym.cells || spec i) = true := List.all_eq_true.mpr fun j hj => by
    by_cases wj : who j = j
    · rcases tt j hj wj with h | h
      · simp only [plain, Bool.and_eq_true] at h; simp [h.1]
      · simp [h]
    · simp [wj]
  rcases accounts_after B lt q H e0 eb ex t2 hh i hi with like | s
  · by_cases hk : ∃ j ∈ Ks, A i = A j
    · obtain ⟨j', hj', e'⟩ := hk
      obtain ⟨f1, f2, f3⟩ := q.first j' hj'
      have e := e'.trans f3
      rcases tt _ f1 f2 with p | s
      · simp only [plain, Bool.and_eq_true] at p
        refine .inl ⟨like, fun nz => ?_⟩
        rw [e] at nz ⊢
        exact plain_more W B H (placeIn (who := who) B e0 eb (lt _ f1) f1 f2) p.2 nz
      · exact .inr ⟨_, f1, f2, e, s⟩
    · refine .inl ⟨like, fun _ => ?_⟩
      obtain ⟨x, hx⟩ := W.there B hi (o := aLamports) (by decide)
      refine ⟨x, x, hx, ?_, Nat.le_refl _⟩
      refine (beside_lam B H e0 hi (fun q' hq' => ?_) hh).trans hx
      rw [eb, ex]
      have sm := B.small hi
      have h0 : heap + 32768 ≤ input := by decide
      rcases mem_regionsOf.1 hq' with rfl | rfl | rfl | ⟨k, hk', wk, rfl⟩
      · left; show heap + 32768 ≤ A i; omega
      · right; show _ ≤ D; omega
      · right; show _ ≤ D + l; omega
      · have ck := lt k hk'
        have rd : rData = 33 := rfl
        have rp : rProg = 34 := rfl
        rw [base_acct (by omega), show extOf L (k + 1) = span (L k) by unfold extOf; rw [ite_eq_right (by omega)]; rfl]
        rcases B.walked.walk.apart i k hi ck with x | x | x
        · exact absurd x.1 fun e => hk ⟨k, hk', e⟩
        · right; simp only [span] at x; omega
        · left; exact x
  · exact .inr s

/-- What a run without a vault did: `Did` of each account, whatever vault is asked of and whatever addresses its records have. So the names that it kept or made are those of no vault's record. -/
def FootAny (Q : Asked) (T : Acc → Prop) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop :=
  ∀ (S : Runtime) V i, i < c → Did S Q T (progOf g D l) V (keyOf_ g A i) ⟨g, A i⟩ ⟨g', A i⟩

/-- What is asked of its states. -/
def loose (Ks : List Nat) (who : Nat → Nat) (spec : Nat → Trail → Bool) (o : Trail) : Bool :=
  Sym.look .b8 0 (tagAt - heap) o.at_.sym.cells = some (.old .b8 0 (tagAt - heap)) && housed (regionsOf Ks who) o.at_.sym.cells && Ks.all fun i => who i != i || plain (regionsOf Ks who) (i + 1) o || spec (i + 1) o

theorem foot_any (B : Began g0 g c A L D l) (W : Whole g D l) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) {spec : Nat → Trail → Bool} (t : loose Ks who spec o = true)
    (h : ∀ j ∈ Ks, who j = j → spec (j + 1) o = true → ∀ (S : Runtime) V, Did S Q Tx (progOf g D l) V (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩) : FootAny Q Tx g g' c A D l := fun S V i hi => by
  simp only [loose, Bool.and_eq_true] at t
  rcases touched B W lt q H e0 eb ex (spec := fun i => spec (i + 1) o) t.1.2 t.2 i hi with ⟨a, b⟩ | ⟨j, hj, wj, e, s⟩
  · exact .left a b
  · have := h j hj wj s S V
    rwa [← e, show keyOf_ g A j = keyOf_ g A i by unfold keyOf_; rw [e]] at this

theorem loose_tag {Ks : List Nat} {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g) {spec : Nat → Trail → Bool} (t : loose Ks who spec o = true) : TagSame g g' := fun x hx => by
  simp only [loose, Bool.and_eq_true, decide_eq_true_eq] at t
  exact tag_kept H (mem_regionsOf.2 (.inl rfl)) t.1.1 (by rw [e0]; exact hx)

/-- A record under another name, whose head stays or which is closed. -/
theorem other_did (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (p : Place ε U g A D l c j) (nz : progOf g D l ≠ Dg.zero)
    {u : UInt64} (hu : u ∈ otherNames) (ne : u ≠ vaultTag_) (n : named (j + 1) u o = true) (k : (headKept (j + 1) o && u != Settle.checkTag || gone_ (j + 1) o) = true) (S : Runtime) (V : Dg) :
    Did S Q Tx (progOf g D l) V (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb p.lt n
  have name : AtName S Q (progOf g D l) V (keyOf_ g A j) u := .other (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hu)) ne
  rcases Bool.or_eq_true_iff.1 k with k | k
  · simp only [Bool.and_eq_true, bne_iff_ne] at k
    obtain ⟨own', tag'⟩ := headKept_ok W B H p k.1 own tag
    exact .kept _ own tag name (fun e => absurd e k.2) (.inr ⟨own', tag', fun e => absurd e ne, unkind (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hu))⟩)
  · have z := gone_ok W B H e0 eb p.lt p.there k
    exact .kept _ own tag name (fun _ _ o' => absurd o' (z.not_own nz)) (.inl ⟨ne, z⟩)

/-! ## A check is closed -/

def closesCheck (r : Nat) (o : Trail) : Bool := named r Settle.checkTag o && gone_ r o

theorem check_close_foot (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (nz : progOf g D l ≠ Dg.zero) {n : Nat} (r : Settle.checkClose.eval S statements (n + 1) 1 g = .ok g') :
    TagSame g g' ∧ FootAny Q Tx g g' c A D l := by
  have lt : ∀ i ∈ [0, 1], i < c := by rw [count_is (N := 2) (by decide +kernel) B r]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (K := [0, 1]) (J := fun _ => []) (n := 4000) (ok := fun who o => loose [0, 1] who closesCheck o) (by decide) lt (by decide +kernel) r
  refine ⟨loose_tag H e0 says, foot_any B W lt q H e0 eb ex says fun j hj wj s S' V => ?_⟩
  simp only [closesCheck, Bool.and_eq_true] at s
  exact other_did W B H e0 eb (placeIn (who := who) B e0 eb (lt j hj) hj wj) nz (by simp [otherNames]) others_apart.1.symm s.1 (by simp [s.2]) S' V

/-! ## A check is made -/

/-- The four words of its owner are the program's address. -/
def ours (r : Nat) (o : Trail) : Bool := (List.range 4).all fun j => ([⟨.eq, .old .b8 r (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] : List Fact) ∈ o.at_.sym.facts

theorem ours_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j) (h : ours (j + 1) o = true) : (Acc.mk g (A j)).own (progOf g D l) := by
  simp only [ours, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine (own_iff W B p.lt).2 fun k hk x hx y hy => ?_
  have f := H.fact (h k hk)
  simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, p.start, p.at_, p.atp] at f
  rw [show g.load .b8 (.ofNat (A j + (aOwner + 8 * k))) = some x from hx, show g.load .b8 (.ofNat (D + l + 8 * k)) = some y from hy] at f
  exact f

def ownerKept (r : Nat) (o : Trail) : Bool := (List.range 4).all fun j => Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.old .b8 r (aOwner + 8 * j))

def takeJ : List Join := Settle.take.loops.map fun s => { stm := s, outs := [heapAt Settle.yI 8] }
def makesCheck (r : Nat) (o : Trail) : Bool := ours r o && ownerKept r o && Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.lit Settle.checkTag)
/-- A round of the loop that finds the new account zero. -/
def zeroRound : Stm := must 419 (Kit.eq (w8 (Settle.check + at_ Settle.yI) aData) 0) ++ put Settle.yI (at_ Settle.yI + 8)
/-- Up to the first round of the loop that finds the new account zero. -/
def takeStart : List Stm := Settle.take.list.take 11 ++ [zeroRound]
theorem take_start : ∃ t, Settle.take.list = Settle.take.list.take 11 ++ (.loop zeroRound t :: Settle.take.list.drop 12) := ⟨Kit.lt (at_ Settle.yI) (lit (8 * Settle.checkWords)), by decide +kernel⟩

theorem take_foot (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : Settle.take.eval S statements (n + 1) 1 g = .ok g') (told : Tx ⟨g', A 2⟩) :
    TagSame g g' ∧ FootAny Q Tx g g' c A D l := by
  have lt : ∀ i ∈ [2], i < c := by rw [count_is (N := 3) (by decide +kernel) B r]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (K := [2]) (J := fun _ => takeJ) (n := 4000) (ok := fun who o => loose [2] who makesCheck o && who 2 == 2) (by decide) lt (by decide +kernel) r
  rw [Bool.and_eq_true] at says
  have w2 : who 2 = 2 := eq_of_beq says.2
  have p := placeIn (who := who) (Ks := [2]) B e0 eb (lt 2 (by decide)) (by decide) w2
  -- It was zero.
  have zero : (Acc.mk g (A 2)).w 0 = some 0 := by
    obtain ⟨t, e⟩ := take_start
    have rs := Runs.list (Runs.one r)
    rw [e] at rs
    obtain ⟨m, r1, r2⟩ := Runs.cut rs
    obtain ⟨n1, d1, m1, r3, -⟩ := Runs.cons r2
    obtain ⟨m2, r4, -⟩ := Res.bind_ok r3
    have join : ∀ {a : List Stm} {s : Stm} {u v w : GuestMem} {i d : Nat}, Runs S statements a u v → s.eval S statements i d v = .ok w → Runs S statements (a ++ [s]) u w := fun {a} => by
      induction a with
      | nil => intro s u v w i d h e; cases h; exact Runs.one e
      | cons x a ih => intro s u v w i d ⟨i', d', m, e1, h⟩ e; exact ⟨i', d', m, e1, ih h e⟩
    have whole : Runs S statements takeStart g m2 := join (i := n1 + 1) (d := d1) r1 r4
    have e : ∀ l ∈ shapes 1, runOk [2] (whoAt [2] l) [] takeStart 4000 (fun o => ([⟨.eq, .old .b8 3 (aData + 0), .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts) = true := by decide +kernel
    obtain ⟨w, hw, q'⟩ := shapedOf A (K := [2]) (by decide)
    have ww : whoAt [2] w 2 = 2 := (by decide : ∀ l ∈ shapes 1, whoAt [2] l 2 = 2) w hw
    obtain ⟨o', ε', f, eb', -, e0', H', -⟩ := runOk_ok T Y B lt q' (e w hw) whole
    have p' := placeIn (who := whoAt [2] w) (Ks := [2]) B e0' eb' (lt 2 (by decide)) (by decide) ww
    have f := H'.fact (of_decide_eq_true f)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    exact (p'.old W B (o := aData + 0) (by decide)).trans (congrArg some f)
  refine ⟨loose_tag H e0 says.1, foot_any B W lt q H e0 eb ex says.1 fun j hj wj s S' V => ?_⟩
  cases List.mem_singleton.1 hj
  simp only [makesCheck, Bool.and_eq_true, decide_eq_true_eq, ownerKept, List.all_eq_true, List.mem_range] at s
  have own := ours_ok W B H p s.1.1
  refine .check own zero ?_ (p.word W B H (o := aData + 0) (by decide) s.2) told
  obtain ⟨y, a, b⟩ := own
  exact ⟨y, fun i hi => (p.same W B H (by simp only [aOwner]; omega) (s.1.2 i hi)).trans (a i hi), b⟩

/-! ## An account goes to its program -/

/-- Its owner is what four words were that are all zero. -/
def nobodyNow (r : Nat) (o : Trail) : Bool :=
  match Sym.look .b8 r (aOwner + 8 * 0) o.at_.sym.cells, Sym.look .b8 r (aOwner + 8 * 1) o.at_.sym.cells, Sym.look .b8 r (aOwner + 8 * 2) o.at_.sym.cells, Sym.look .b8 r (aOwner + 8 * 3) o.at_.sym.cells with
  | some a, some b, some c, some d => ([⟨.ne, .bin .or (.bin .or a b) (.bin .or c d), .lit 0, false⟩] : List Fact) ∈ o.at_.sym.facts
  | _, _, _, _ => false

theorem or_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl, Nat.or_eq_zero_iff] at this
  exact ⟨UInt64.toNat_inj.mp this.1, UInt64.toNat_inj.mp this.2⟩

theorem nobodyNow_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j) (h : nobodyNow (j + 1) o = true) : (Acc.mk g' (A j)).nobodys := by
  unfold nobodyNow at h
  split at h
  · rename_i x0 x1 x2 x3 h0 h1 h2 h3
    have f := H.fact (of_decide_eq_true h)
    simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] at f
    have f : (x0.val ε ||| x1.val ε) ||| (x2.val ε ||| x3.val ε) = 0 := f
    obtain ⟨a, b⟩ := or_zero f
    obtain ⟨z0, z1⟩ := or_zero a
    obtain ⟨z2, z3⟩ := or_zero b
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact (p.word W B H (by decide) h0).trans (congrArg some z0)
    · exact (p.word W B H (by decide) h1).trans (congrArg some z1)
    · exact (p.word W B H (by decide) h2).trans (congrArg some z2)
    · exact (p.word W B H (by decide) h3).trans (congrArg some z3)
  · cases h

/-- What only decides how much goes to whom is forgotten: which cost a byte has, the bytes of the signing address, and the tests that write nothing. -/
def backJ : List Join := rentJ ++ (Crossing.back.branches.filter fun s => match s with | .unless _ (.st _ (.lit a) _ _) => a == .ofNat xNeed | _ => false).map (fun s => { stm := s, outs := [heapAt xNeed 8] }) ++
  Crossing.back.list.filterMap fun s => match s with
    | .unless ⟨.ne, .ld .b8 (.lit a) 0, .lit n⟩ _ =>
      if a = .ofNat lenAt then some { stm := s, outs := if n = 1 then [] else [heapAt xBump 8, heapAt (nameAt 0) 8, heapAt slices 32, heapAt pdaAt 40, heapAt bumpAt 1] } else none
    | .unless ⟨.eq, .ld .b8 _ _, _⟩ _ => some { stm := s, outs := [] }
    | _ => none

/-- The account had no data, and has none, or is nobody's; or the shell, which stays or goes. -/
def handsBack (r : Nat) (o : Trail) : Bool := (ours r o && bare r o && (lenKept r o || nobodyNow r o)) || (named r shellTag o && (headKept r o || gone_ r o))

theorem back_did (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (p : Place ε U g A D l c j) (nz : progOf g D l ≠ Dg.zero)
    (s : handsBack (j + 1) o = true) (S : Runtime) (V : Dg) : Did S Q Tx (progOf g D l) V (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  simp only [handsBack, Bool.or_eq_true (_ && _) (_ && _), Bool.and_eq_true] at s
  rcases s with ⟨⟨a, b⟩, d⟩ | ⟨n, k⟩
  · have z : (Acc.mk g (A j)).len = 0 := by
      have f := H.fact (of_decide_eq_true b)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      unfold Acc.len Acc.hw
      rw [p.old W B (o := aLen) (by decide), f]; rfl
    refine .back (ours_ok W B H p a) z ?_
    rcases Bool.or_eq_true_iff.1 d with d | d
    · exact .inr ((lenKept_ok W B H p d).trans z)
    · exact .inl (nobodyNow_ok W B H p d)
  · refine other_did W B H e0 eb p nz (by simp [otherNames]) others_apart.2.1.symm n ?_ S V
    rw [Bool.or_eq_true] at k ⊢
    exact k.imp (fun k => by rw [k, Bool.true_and]; exact bne_iff_ne.2 others_apart.2.2.1.symm) id

/-- The account and the shell are two: the last step but the first two of its tests, which cannot both hold of a shell. -/
def backLast : Test × Stm := match Crossing.back.list.getLast? with | some (.unless t s) => (t, s) | _ => default
theorem back_text : Crossing.back.list = Crossing.back.list.dropLast ++ [.unless backLast.1 backLast.2] := by decide +kernel
theorem back_body : backLast.2.list = backLast.2.list.take 2 ++ backLast.2.list.drop 2 := (List.take_append_drop _ _).symm

/-- A shell without data. -/
def noShell (r : Nat) (o : Trail) : Bool := ([⟨.ge, .old .b8 r aLen, .lit (.ofNat sData), true⟩] : List Fact) ∈ o.at_.sym.facts && bare r o

/-- The shell in place `q` would be in two phases: such a state is none. -/
def twoPhases (q : Nat) (o : Trail) : Bool :=
  let p : V := .old .b1 q (sf sPhase)
  ([⟨.ne, p, .lit 4, false⟩] : List Fact) ∈ o.at_.sym.facts && (([⟨.ne, p, .lit 3, false⟩] : List Fact) ∈ o.at_.sym.facts || ([⟨.eq, p, .lit 3, true⟩] : List Fact) ∈ o.at_.sym.facts)

theorem not_twoPhases {o : Trail} (H : Holds ε U o.at_.sym g') {q : Nat} : twoPhases q o = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [twoPhases, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have f4 := H.fact h.1
  simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] at f4
  have f3 : (V.old .b1 q (sf sPhase)).val ε = (V.lit 3).val ε := by
    rcases h.2 with h | h
    · have f := H.fact h; simpa only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] using f
    · have f := H.fact h; simpa only [Fact.holds, evalJcc64, beq_iff_eq] using f
  exact absurd (show (3 : UInt64) = 4 from f3.symm.trans f4) (by decide)

/-- The first two tests of the last step, where it is taken. -/
def backShort : List Stm := must 0 (Kit.eq backLast.1.a backLast.1.b) :: backLast.2.list.take 2
theorem back_test : backLast.1 = Kit.ne backLast.1.a backLast.1.b := by decide +kernel

theorem back_runs_apart : ((shapes 4).filter fun l => whoAt [0, 2, 3, 4] l 2 != 0).all (fun l => runOk [0, 2, 3, 4] (whoAt [0, 2, 3, 4] l) backJ [Crossing.back] 4000 fun o => twoPhases (whoAt [0, 2, 3, 4] l 2 + 1) o || loose [0, 2, 3, 4] (whoAt [0, 2, 3, 4] l) handsBack o) = true := by
  decide +kernel
theorem back_runs_same : ((shapes 4).filter fun l => whoAt [0, 2, 3, 4] l 2 == 0).all (fun l =>
    runOk [0, 2, 3, 4] (whoAt [0, 2, 3, 4] l) backJ Crossing.back.list.dropLast 4000 (fun o => twoPhases (whoAt [0, 2, 3, 4] l 2 + 1) o || loose [0, 2, 3, 4] (whoAt [0, 2, 3, 4] l) handsBack o) &&
    runOk [0, 2, 3, 4] (whoAt [0, 2, 3, 4] l) backJ (Crossing.back.list.dropLast ++ backShort) 4000 fun o => twoPhases (whoAt [0, 2, 3, 4] l 2 + 1) o || noShell 1 o) = true := by
  decide +kernel

theorem Runs.glue {fs : List Stm} : ∀ {a b : List Stm} {u v w : GuestMem}, Runs S fs a u v → Runs S fs b v w → Runs S fs (a ++ b) u w
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, ⟨i, d, m, e, h⟩, k => ⟨i, d, m, e, Runs.glue h k⟩

theorem back_foot (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (nz : progOf g D l ≠ Dg.zero) {n : Nat} (r : Crossing.back.eval S statements (n + 1) 1 g = .ok g') :
    TagSame g g' ∧ FootAny Q Tx g g' c A D l := by
  have lt : ∀ i ∈ [0, 2, 3, 4], i < c := by rw [count_is (N := 5) (by decide +kernel) B r]; decide
  obtain ⟨w, hw, q⟩ := shapedOf A (K := [0, 2, 3, 4]) (by decide)
  have fin : ∀ {ss : List Stm}, runOk [0, 2, 3, 4] (whoAt [0, 2, 3, 4] w) backJ ss 4000 (fun o => twoPhases (whoAt [0, 2, 3, 4] w 2 + 1) o || loose [0, 2, 3, 4] (whoAt [0, 2, 3, 4] w) handsBack o) = true → Runs S statements ss g g' → TagSame g g' ∧ FootAny Q Tx g g' c A D l := fun e rs => by
    obtain ⟨o, ε, says, eb, ex, e0, H, -⟩ := runOk_ok T Y B lt q e rs
    rw [not_twoPhases H, Bool.false_or] at says
    exact ⟨loose_tag H e0 says, foot_any B W lt q H e0 eb ex says fun j hj wj s S' V => back_did W B H e0 eb (placeIn B e0 eb (lt j hj) hj wj) nz s S' V⟩
  by_cases h : whoAt [0, 2, 3, 4] w 2 = 0
  · have e := List.all_eq_true.mp back_runs_same w (List.mem_filter.2 ⟨hw, by simp [h]⟩)
    rw [Bool.and_eq_true] at e
    have rs := Runs.list (Runs.one r)
    rw [back_text] at rs
    obtain ⟨m, r1, r2⟩ := Runs.cut rs
    obtain ⟨n1, d1, r3⟩ := Runs.single r2
    rcases unless_ok r3 with ⟨-, e'⟩ | ⟨t, r4⟩
    · subst e'; exact fin e.1 r1
    · exfalso
      have r5 := Runs.list (Runs.one r4)
      rw [back_body] at r5
      obtain ⟨m2, r6, -⟩ := Runs.cut r5
      rw [back_test] at t
      obtain ⟨x, h1, h2⟩ := ne_false t
      have ph : (must 0 (Kit.eq backLast.1.a backLast.1.b)).eval S statements (n1 + 1) d1 m = .ok m := by
        have : (Kit.eq backLast.1.a backLast.1.b).val m = some true := by
          show (backLast.1.a.val m).bind (fun a => (backLast.1.b.val m).map fun b => evalJcc64 .eq a b) = _
          rw [h1, h2]; simp [evalJcc64]
        show (match (Kit.eq backLast.1.a backLast.1.b).val m with | none => Res.no | some true => .ok m | some false => .no) = _
        rw [this]
      obtain ⟨o, ε, says, eb, -, e0, H, -⟩ := runOk_ok T Y B lt q e.2 (Runs.glue r1 ⟨_, _, m, ph, r6⟩)
      rw [not_twoPhases H, Bool.false_or] at says
      simp only [noShell, Bool.and_eq_true, decide_eq_true_eq] at says
      have f1 := H.fact says.1
      have f2 := H.fact (of_decide_eq_true says.2)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f1 f2
      rw [f2] at f1
      revert f1
      show ¬ decide ((0 : UInt64) ≥ .ofNat sData) = true
      decide
  · exact fin (List.all_eq_true.mp back_runs_apart w (List.mem_filter.2 ⟨hw, by simp [h]⟩)) (Runs.one r)

/-! ## A handler's vault is one -/

/-- The account in place `r` was asked to be a vault of this program, of a vault's length. -/
def asked_ (r : Nat) (o : Trail) : Bool := named r vaultTag_ o && ([⟨.eq, .old .b8 r aLen, .lit (.ofNat vaultLen), true⟩] : List Fact) ∈ o.at_.sym.facts

/-- An account that is a vault of the program with the address `I`. -/
structure IsVault (x : Acc) (I : Dg) : Prop where
  own : x.own I
  tag : x.w 0 = some vaultTag_
  len : x.len = vaultLen

theorem asked_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (p : Place ε U g A D l c j) (h : asked_ (j + 1) o = true) :
    IsVault ⟨g, A j⟩ (progOf g D l) := by
  simp only [asked_, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb p.lt h.1
  have f := H.fact h.2
  simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
  refine ⟨own, tag, ?_⟩
  unfold Acc.len Acc.hw
  rw [p.old W B (o := aLen) (by decide), f]; exact lit_toNat (by decide)

/-- By its first statements, which are run by themselves with that account. -/
def asksFirst (v : Nat) (J : List Join) (ss : List Stm) : Bool := (shapes 1).all fun l => whoAt [v] l v == v && runOk [v] (whoAt [v] l) J ss 4000 (asked_ (v + 1))

theorem asksFirst_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {v : Nat} (hv : v < c) {J : List Join} {ss : List Stm} (e : asksFirst v J ss = true) {m : GuestMem} (r : Runs S statements ss g m) :
    IsVault ⟨g, A v⟩ (progOf g D l) := by
  obtain ⟨w, hw, q⟩ := shapedOf A (K := [v]) (by simp)
  have e := List.all_eq_true.mp e w hw
  rw [Bool.and_eq_true] at e
  have lt : ∀ i ∈ [v], i < c := fun i hi => by cases List.mem_singleton.1 hi; exact hv
  obtain ⟨o, ε, says, eb, -, e0, H, -⟩ := runOk_ok T Y B lt q e.2 r
  exact asked_ok W B H e0 eb (placeIn B e0 eb hv (List.mem_singleton_self v) (eq_of_beq e.1)) says

theorem asksTaken_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {v : Nat} (hv : v < c) {J : List Join} {s : Stm} (k : Nat) (e : asksFirst v J (s.list.take k) = true) {n : Nat}
    (r : s.eval S statements (n + 1) 1 g = .ok g') : v < c ∧ IsVault ⟨g, A v⟩ (progOf g D l) := by
  have rs := Runs.list (Runs.one r)
  rw [← List.take_append_drop k s.list] at rs
  obtain ⟨m, r1, -⟩ := Runs.cut rs
  exact ⟨hv, asksFirst_ok T Y B W hv e r1⟩

theorem asksLast_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {Ks : List Nat} (nd : Ks.Nodup) {v : Nat} (kv : v ∈ Ks) (lt : ∀ i ∈ Ks, i < c) {J : List Join} {s : Stm}
    (e : sweepsOf Ks (fun _ => J) s 4000 (fun who o => asked_ (who v + 1) o) = true) {n : Nat} (r : s.eval S statements (n + 1) 1 g = .ok g') : v < c ∧ IsVault ⟨g, A v⟩ (progOf g D l) := by
  obtain ⟨who, o, ε, q, says, eb, -, e0, H, -, -⟩ := sweepsOf_ok T Y B nd lt e r
  obtain ⟨f1, f2, f3⟩ := q.first v kv
  refine ⟨lt _ kv, ?_⟩
  rw [f3]
  exact asked_ok W B H e0 eb (placeIn B e0 eb (lt _ f1) f1 f2) says

theorem at_least {h t : Stm} {r N : Nat} (B : Began g0 g c A L D l) (hN : N < 2 ^ 64) (e : h = .seq (must r (Kit.le (lit N) (at_ countAt))) t) {n : Nat} (ran : h.eval S statements (n + 1) 1 g = .ok g') : N ≤ c := by
  subst e
  obtain ⟨m, h1, -⟩ := Res.bind_ok ran
  obtain ⟨x, y, e1, e2, le⟩ := le_held (must_ok h1).1
  cases e1
  rw [at_val, B.walked.count] at e2; cases e2
  have few := B.walked.few
  rw [lit_toNat hN, lit_toNat (n := c) (by omega)] at le; exact le

theorem land_vault (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : Crossing.land.eval S statements (n + 1) 1 g = .ok g') : 1 < c ∧ IsVault ⟨g, A 1⟩ (progOf g D l) := by
  have c6 := land_count T B r
  have rs := Runs.list (Runs.one r)
  rw [land_text] at rs
  obtain ⟨m, r1, r2⟩ := Runs.cut rs
  obtain ⟨n1, d1, m1, r3, -⟩ := Runs.cons r2
  have r4 := Runs.list (Runs.one r3)
  rw [take_text] at r4
  obtain ⟨m2, r5, -⟩ := Runs.cut r4
  exact ⟨by omega, asksFirst_ok T Y B W (by omega) (J := landJ id) (ss := landHead) (by decide +kernel) (Runs.glue r1 r5)⟩

/-- **Each handler that has a vault goes through only with a vault of this program there**, whatever accounts it is given. -/
theorem vault_there (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {op v n : Nat} {s : Stm} (hv : (op, v) ∈ onVault) (hs : (op, s) ∈ handlers)
    (r : s.eval S statements (n + 1) 1 g = .ok g') : v < c ∧ IsVault ⟨g, A v⟩ (progOf g D l) := by
  have at_ : ∀ {k : Nat}, (op, k) ∈ onVault → v = k := fun h => one_vault _ hv _ h rfl
  simp only [handlers, List.mem_cons, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hs
  · exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Life.opOpen) _ hv)
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksLast_ok T Y B W (Ks := [0, 1, 2]) (J := []) (by decide) (by decide) (by rw [count_is (N := 4) (by decide +kernel) B r]; decide) (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 7) B (by decide) rfl r; omega) (J := []) 8 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 4) (by decide +kernel) B r]; decide) (J := []) 11 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 2) (by decide +kernel) B r]; decide) (J := []) 5 (by decide +kernel) r
  · exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opCheckClose) _ hv)
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 3) (by decide +kernel) B r]; decide) (J := []) 6 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := check_settle_three B r; omega) (J := []) 5 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 1) (by decide +kernel) B r]; decide) (J := []) 3 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 4) (by decide +kernel) B r]; decide) (J := []) 7 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 5) (by decide +kernel) B r]; decide) (J := []) 11 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 3) (by decide +kernel) B r]; decide) (J := []) 5 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksLast_ok T Y B W (Ks := [0, 1, 2]) (J := postJ) (by decide) (by decide) (below (m := 4) (by decide) (four_first B rfl r)) (by decide +kernel) r
  · exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opTakeCheck) _ hv)
  · obtain rfl := at_ (k := 1) (by decide)
    have c5 : c = 5 := by obtain ⟨m, h1, -⟩ := Res.bind_ok r; obtain ⟨m, h1, -⟩ := Res.bind_ok h1; exact count_is (by decide +kernel) B h1
    exact asksTaken_ok T Y B W (by omega) (J := []) 1 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    have c4 : c = 4 := by obtain ⟨m, h1, -⟩ := Res.bind_ok r; exact count_is (by decide +kernel) B h1
    exact asksTaken_ok T Y B W (by omega) (J := []) 1 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := four_first B rfl r; omega) (J := []) 6 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 3) B (by decide) rfl r; omega) (J := []) 5 (by decide +kernel) r
  · obtain rfl := at_ (k := 4) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 7) (by decide +kernel) B r]; decide) (J := []) 13 (by decide +kernel) r
  · obtain rfl := at_ (k := 3) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 6) (by decide +kernel) B r]; decide) (J := sealedJ) 22 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact land_vault T Y B W r
  · exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Crossing.opBack) _ hv)
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := home_count B r; omega) (J := []) 11 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_five T B r]; decide) (J := []) 2 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 1) (by decide +kernel) B r]; decide) (J := []) 4 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 8) (by decide +kernel) B r]; decide) (J := []) 5 (by decide +kernel) r
  · obtain rfl := at_ (k := 3) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 6) (by decide +kernel) B r]; decide) (J := []) 9 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 14) B (by decide) rfl r; omega) (J := []) 9 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 8) B (by decide) rfl r; omega) (J := []) 6 (by decide +kernel) r
  · obtain rfl := at_ (k := 1) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 7) B (by decide) rfl r; omega) (J := []) 6 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 12) (by decide +kernel) B r]; decide) (J := []) 6 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by have := at_least (N := 1) B (by decide) rfl r; omega) (J := []) 3 (by decide +kernel) r
  · obtain rfl := at_ (k := 0) (by decide)
    exact asksTaken_ok T Y B W (by rw [count_is (N := 12) (by decide +kernel) B r]; decide) (J := []) 6 (by decide +kernel) r
  · exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Shown.opProgram) _ hv)
  · exact absurd (List.mem_map_of_mem (f := (·.1)) hs) ((by decide : ∀ x ∈ onVault, x.1 ∉ Shown.handled.map (·.1)) _ hv)

/-! ## A vault is made -/

/-- The account in place `r` was made in this run under this program, of a vault's length and with a vault's name, and has the lamports that it was made with. -/
def newVault (r : Nat) (o : Trail) : Bool := (o.evs.any fun e => ownBy r e o && (match e.act with | .create _ _ _ n => n == vaultLen | _ => false) && Sym.look .b8 r aLen o.at_.sym.cells = some (.new (e.given + 2))) &&
  Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.lit vaultTag_) && fundedBy r o

/-- **What `OPEN` does to each account of its transaction**: account 1 was nobody's and is a vault that has lamports, and every other is as it was and has no less. -/
theorem open_does (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : Life.open_.eval S statements (n + 1) 1 g = .ok g') :
    TagSame g g' ∧ 1 < c ∧ (Acc.mk g (A 1)).nobodys ∧ IsVault ⟨g', A 1⟩ (progOf g D l) ∧ (Priced S → Funded ⟨g', A 1⟩) ∧ ∀ i, i < c → A i = A 1 ∨ (Acc.mk g (A i)).Like ⟨g', A i⟩ ∧
      ((Acc.mk g (A i)).len ≠ 0 → ∃ m n, (Acc.mk g (A i)).hw aLamports = some m ∧ (Acc.mk g' (A i)).hw aLamports = some n ∧ m.toNat ≤ n.toNat) := by
  have c4 : c = 4 := by obtain ⟨m, h1, -⟩ := Res.bind_ok r; exact count_is (by decide +kernel) B h1
  have lt : ∀ i ∈ [0, 1], i < c := by rw [c4]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, evs⟩ := sweepsOf_ok T Y B (K := [0, 1]) (J := fun _ => []) (n := 4000)
    (ok := fun who o => loose [0, 1] who (fun r _ => r == who 1 + 1) o && newVault (who 1 + 1) o) (by decide) lt (by decide +kernel) r
  rw [Bool.and_eq_true] at says
  obtain ⟨says, made⟩ := says
  obtain ⟨f1, f2, f3⟩ := q.first 1 (by decide)
  have p := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  simp only [newVault, Bool.and_eq_true, decide_eq_true_eq] at made
  obtain ⟨⟨ev, tag⟩, fund⟩ := made
  obtain ⟨e, he, k⟩ := List.any_eq_true.1 ev
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨by_, act⟩, len⟩ := k
  obtain ⟨no, own⟩ := made_own W B H p (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) evs (List.any_eq_true.2 ⟨e, he, by_⟩)
  have ln : (Acc.mk g' (A (who 1))).len = vaultLen := by
    obtain ⟨ge, me, He, does, gave⟩ := evs e he
    simp only [ownBy, Bool.and_eq_true] at by_
    have act' := by_.1
    split at act
    · rename_i q' t k n ea
      rw [ea] at does act'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at act'
      obtain ⟨rfl, nt⟩ := act'
      obtain rfl := eq_of_beq act
      have does : Created S (ε.base q') (ε.base (who 1 + 1)) (ε.base rProg) k vaultLen ge me := does
      have g2 := gave 2 (who 1 + 1) aLen (by rw [nt]; rfl)
      rw [p.at_] at g2
      have z := does.now.len
      rw [p.base] at z
      rw [show me.load .b8 (.ofNat (A (who 1) + aLen)) = _ from z] at g2
      unfold Acc.len Acc.hw
      rw [p.word W B H (o := aLen) (by decide) len, show (V.new (e.given + 2)).val ε = ε.gave (e.given + 2) from rfl, g2]
      exact lit_toNat (by decide)
    · cases act
  have tg := loose_tag H e0 says
  simp only [loose, Bool.and_eq_true] at says
  refine ⟨tg, by omega, f3 ▸ no, f3 ▸ ⟨own, p.word W B H (o := aData + 0) (by decide) tag, ln⟩, f3 ▸ fundedBy_ok W B H p evs fund, fun i hi => ?_⟩
  rcases touched B W lt q H e0 eb ex (spec := fun i => i + 1 == who 1 + 1) says.1.2 says.2 i hi with h | ⟨j, -, -, e, s⟩
  · exact .inr h
  · obtain rfl : j = who 1 := by have := eq_of_beq s; omega
    exact .inl (e.trans f3.symm)

end
#assert_std_axioms check_close_foot take_foot back_foot vault_there open_does
end SolanaLift.Vault
