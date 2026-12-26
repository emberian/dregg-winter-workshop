-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Kept
import SolanaLift.Vault.AbsorbSound
import SolanaLift.Vault.ProgramLife

/-!
# What an instruction on an account of claims did

`handled_foot` identifies the claims account by opcode. Closing it credits the payer.
Every address distinct from the affected accounts keeps its owner, data and balance.
So the books of every vault are what they were, and the closed world of the program (`ProgramWorld`) has these instructions among its own.

That no other instruction makes or writes one is `ProgramWorld.claims_are_of_runs`; what one means is `Says`.
-/

namespace SolanaLift.Shown
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {Q : PanZk.Zkvm.SolanaSquared.Book.Asked} {g0 g g' m : GuestMem} {c D l : Nat} {A L : Nat → Nat} {C len : Nat}

/-! ## The functions that they call -/

attribute [local irreducible] headLen

/-- One that writes these places, none of a known word. -/
theorem kept_known {low : Nat} (P : Placed C len headLen) (K : Known_ known C len g) {W : List (Nat × Nat)} (k : Keeps W g m) (h : (W.all fun x => (decide (scratch ≤ x.1 ∧ x.1 + x.2 ≤ kindAt ∨ kindAt + 8 ≤ x.1 ∧ x.1 + x.2 ≤ heapEnd)) &&
    known.all fun t => decide (t.1 + 8 ≤ x.1 ∨ x.1 + x.2 ≤ t.1)) = true) : Known_ known C len m ∧ Keeps (owns C len low) g m :=
  kept_by parts_safe.1 P K k fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    refine ⟨?_, fun t ht => this.2 t ht⟩
    rcases this.1 with h | h
    · exact ⟨(scratch, kindAt - scratch), by simp [owns], by dsimp only; omega⟩
    · exact ⟨(kindAt + 8, heapEnd - (kindAt + 8)), by simp [owns], by dsimp only; omega⟩

theorem calls_fine {low : Nat} (hl : (functions.all fun s => s.safe known headLen low fine) = true) (P : Placed C len headLen) (f : Nat) (h : fine f = true) : ∃ b, statements[f]? = some b ∧ (b.safe known headLen low fine = true ∨
    ∀ n d g g', Known_ known C len g → b.eval S statements n d g = .ok g' → Known_ known C len g' ∧ Keeps (owns C len low) g g') := by
  simp only [fine, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨h1, h2⟩
  · refine ⟨_, rfl, .inr fun n d g g' K r => ?_⟩
    exact kept_known P K (permute_ok (fs := statements) (fRound := fRound) rfl K.flat r).2 (by decide +kernel)
  · refine ⟨_, rfl, .inr fun n d g g' K r => ?_⟩
    obtain ⟨p, hp, is⟩ := K.slots (sPos, .num 0 135) (by decide +kernel)
    obtain ⟨k, q, hq, lt⟩ := Absorb.absorb_foot (fs := statements) (fR := fRound) (fP := fPermute) rfl rfl K.flat hp (by have := is.2; omega) r
    have far : ∀ t ∈ known, t = (sPos, .num 0 135) ∨ t.1 + 8 ≤ lanes ∨ lanes + 480 ≤ t.1 := by decide +kernel
    have cl : lanes = 12884903088 := rfl
    have i0 : input = 17179869184 := rfl
    have lo := P.low; have hi := P.high
    refine ⟨⟨k.flat, fun t ht => ?_, ?_⟩, k.widen fun x hx => ⟨(kindAt + 8, heapEnd - (kindAt + 8)), by simp [owns], ?_⟩⟩
    · rcases far t ht with rfl | o
      · exact ⟨q, hq, Nat.zero_le _, by omega⟩
      · obtain ⟨v, hv, is⟩ := K.slots t ht
        have g_ := of_decide_eq_true (List.all_eq_true.mp parts_safe.1 t ht)
        have eh : heapEnd = 0x300008000 := rfl
        exact ⟨v, (k.wd K.flat (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega).trans hv, is⟩
    · exact (k.wd K.flat (by have : aLen = 80 := rfl; have : aData = 88 := rfl; omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; have : aLen = 80 := rfl; omega).trans K.size
    · cases List.mem_singleton.1 hx; decide
  · obtain ⟨i, rfl⟩ : ∃ i, f = 12 + i := ⟨f - 12, by simp only [fBase] at h1; omega⟩
    have lt : i < functions.length := by simp only [fBase] at h2; omega
    refine ⟨functions[i], ?_, .inl (List.all_eq_true.mp hl _ (List.getElem_mem lt))⟩
    rw [show statements = ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts) ++ (functions ++ (Vault.Stakers.functions ++ handlers.map (·.2))) by simp only [statements, List.append_assoc],
      List.getElem?_append_right (by show 12 ≤ 12 + i; omega), show 12 + i - ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts).length = i by
        show 12 + i - 12 = _; omega, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]

/-! ## Whose account it is -/

/-- Every write was to the heap. -/
def inHeap (o : Trail) : Bool := o.at_.sym.cells.all fun x => match x with
  | .word w q p _ => q == 0 && decide (p + size w ≤ 32768)
  | .gone q p n => q == 0 && decide (p + n ≤ 32768)
  | .tail _ _ => false

/-- What the words of `known` are when the account in place `r` was found. -/
def sets (r : Nat) (o : Trail) : Bool :=
  Sym.look .b8 0 (gClaims - heap) o.at_.sym.cells = some (.ptr r 0) && Sym.look .b8 0 (sPos - heap) o.at_.sym.cells = some (.lit 0) &&
  (pointers.all fun p => Sym.look .b8 0 (SolanaLift.Shown.g + p - heap) o.at_.sym.cells = some (.lit 0)) && Sym.look .b8 0 (tagAt - heap) o.at_.sym.cells = some (.old .b8 0 (tagAt - heap)) &&
  ([⟨.ge, .old .b8 r aLen, .lit (.ofNat (headLen + messageLen)), true⟩] : List Fact) ∈ o.at_.sym.facts && inHeap o

theorem known_are : ∀ t ∈ known, t = (gClaims, .acc 0 0) ∨ t = (sPos, .num 0 135) ∨ ∃ p ∈ pointers, t = (SolanaLift.Shown.g + p, pointer) := by decide +kernel

variable {who : Nat → Nat} {ε : Env} {U : List Nat}

/-- A word of the heap after such a run. -/
theorem heap_word (W : Whole g D l) (F : Flat g) {o : Trail} (H : Holds ε U o.at_.sym m) (h0 : 0 ∈ U) (e0 : ε.g0 = g) {p : Nat} {u : V} (hp : heap ≤ p ∧ p + 8 ≤ heap + 32768)
    (hl : Sym.look .b8 0 (p - heap) o.at_.sym.cells = some u) : wd m p = some (u.val ε) := by
  obtain ⟨y, hy⟩ := W.heap
  have hh : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  obtain ⟨x, hx⟩ := load_below F (q := heap + 32760) (p := p) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inr ⟨hp.1, by omega⟩)
  have e : ε.at_ 0 (p - heap) = .ofNat p := by
    show UInt64.ofNat (ε.base 0 + (p - heap)) = _
    rw [H.lay.heap, show heap + (p - heap) = p by omega]
  have := H.field (w := .b8) h0 (by show p - heap + 8 ≤ 32768; omega) hl (y := x) (by rw [e, e0]; exact hx)
  rwa [e] at this

/-- **When an instruction has found the account**: it is where `gClaims` says, long enough for a head, and nothing but the heap was written. -/
theorem found_ (B : Began g0 g c A L D l) (W : Whole g D l) {o : Trail} (H : Holds ε U o.at_.sym m) (h0 : 0 ∈ U) (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (p : Place ε U g A D l c j) (h : sets (j + 1) o = true) :
    Known_ known (A j) (L j) m ∧ Placed (A j) (L j) headLen ∧ TagSame g m ∧ Keeps [(heap, 32768)] g m := by
  have hh : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have la : aLen = 80 := rfl
  have da : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have sm := B.small p.lt
  have wk := B.walked.walk
  simp only [sets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have K : Keeps [(heap, 32768)] g m := by
    have fr := H.frame
    rw [e0] at fr
    refine fr.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
    have k := List.all_eq_true.mp h6 cl hc
    cases cl with
    | word w q p' v => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k; obtain ⟨rfl, k⟩ := k; simp only [Cell.range, H.lay.heap]; omega
    | gone q p' n => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k; obtain ⟨rfl, k⟩ := k; simp only [Cell.range, H.lay.heap]; omega
    | tail q p' => cases k
  have ex : (V.old .b8 (j + 1) aLen).val ε = .ofNat (L j) := by
    have := p.old W B (o := aLen) (by decide)
    rw [wk.len j p.lt] at this
    exact (Option.some.inj this).symm
  have long : headLen + messageLen ≤ L j := by
    have f := H.fact h5
    have f : decide (UInt64.ofNat (headLen + messageLen) ≤ (V.old .b8 (j + 1) aLen).val ε) = true := f
    rw [ex] at f
    have f := UInt64.le_iff_toNat_le.1 (of_decide_eq_true f)
    have big : headLen + messageLen < 2 ^ 64 := by decide +kernel
    rwa [lit_toNat big, lit_toNat (by omega)] at f
  refine ⟨⟨H.flat, fun t ht => ?_, ?_⟩, ⟨by omega, by omega, by omega, wk.most j p.lt⟩, fun x hx => tag_kept H h0 h4 (by rw [e0]; exact hx), K⟩
  · rcases known_are t ht with rfl | rfl | ⟨q, hq, rfl⟩
    · refine ⟨_, heap_word W B.flat H h0 e0 (p := gClaims) (by decide) h1, 0, Nat.le_refl _, Nat.le_refl _, ?_⟩
      show (ε.at_ (j + 1) 0).toNat = _
      rw [p.at_, lit_toNat (by omega)]
    · exact ⟨_, heap_word W B.flat H h0 e0 (p := sPos) (by decide) h2, Nat.zero_le _, Nat.zero_le _⟩
    · have r := (by decide +kernel : ∀ q ∈ pointers, heap ≤ SolanaLift.Shown.g + q ∧ SolanaLift.Shown.g + q + 8 ≤ heap + 32768) q hq
      exact ⟨_, heap_word W B.flat H h0 e0 (p := SolanaLift.Shown.g + q) r (h3 q hq), .inl (show (0 : UInt64).toNat ≤ _ from Nat.zero_le _)⟩
  · exact (K.wd B.flat (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega).trans (wk.len j p.lt)

/-! ## The other accounts, and this one -/

/-- What an instruction may have written in all: the heap, and the account's data from its byte `low` on. -/
def wrote_ (C len low : Nat) : List (Nat × Nat) := [(0, 2 ^ 32), (heap, 32768), (C + aData + low, len - low)]

theorem wrote_in (K : Keeps [(heap, 32768)] g m) {low : Nat} (K' : Keeps (owns C len low) m g') : Keeps (wrote_ C len low) g g' := by
  have hh : heap = 12884901888 := rfl
  have es : scratch = 12884902176 := rfl
  have ek : kindAt = 12884903064 := rfl
  have eh : heapEnd = 12884934656 := rfl
  refine (K.mono (by simp [wrote_])).trans (K'.widen fun x hx => ?_)
  simp only [owns, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, by dsimp only; omega⟩
  · exact ⟨(heap, 32768), by simp [wrote_], by dsimp only; omega⟩
  · exact ⟨(heap, 32768), by simp [wrote_], by dsimp only; omega⟩
  · exact ⟨(C + aData + low, len - low), by simp [wrote_], by dsimp only; omega⟩

theorem word_same (B : Began g0 g c A L D l) {i j low : Nat} (hi : i < c) (hj : j < c) (K : Keeps (wrote_ (A j) (L j) low) g g') {o : Nat} (ho : o + 8 ≤ aData + low) (hl : low ≤ 8) :
    wd g' (A i + o) = wd g (A i + o) := by
  have hh : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have da : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have si := B.small hi; have sj := B.small hj
  refine K.wd B.flat (by omega) fun x hx => ?_
  simp only [wrote_, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · right; dsimp only; omega
  · right; dsimp only; omega
  · dsimp only
    rcases B.walked.walk.apart i j hi hj with ⟨e, -⟩ | x | x
    · omega
    · simp only [span] at x; omega
    · simp only [span] at x; omega

/-- The owner, length, every data byte and the balance are unchanged. -/
def Unchanged (g g' : GuestMem) (a : Nat) : Prop :=
  (Acc.mk g a).Like ⟨g', a⟩ ∧ wd g' (a + aLamports) = wd g (a + aLamports)

/-- An alias of a modified account is allowed to reflect that modification. -/
def ExceptAt (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (ks : List Nat) : Prop :=
  ∀ i, i < c → (∀ j ∈ ks, A i ≠ A j) → Unchanged g g' (A i)

theorem other_same (B : Began g0 g c A L D l) {i j low : Nat} (hi : i < c) (hj : j < c) (hl : low ≤ 8)
    (ne : A i ≠ A j) (K : Keeps (wrote_ (A j) (L j) low) g g') : Unchanged g g' (A i) := by
  have hh : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have da : aData = 88 := rfl
  have la : aLen = 80 := rfl
  have oa : aOwner = 40 := rfl
  have lm : aLamports = 72 := rfl
  have gr : growth = 10240 := rfl
  have si := B.small hi; have sj := B.small hj
  have ln := B.len_is hi
  have ap := (B.walked.walk.apart i j hi hj).resolve_left fun h => ne h.1
  simp only [span] at ap
  have off_ : ∀ {a n : Nat}, A i ≤ a → a + n ≤ A i + aData + L i → Off (wrote_ (A j) (L j) low) a n := fun h1 h2 x hx => by
    simp only [wrote_, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
  exact ⟨like_of K B.flat (by rw [ln]; omega) (off_ (by omega) (by omega)) (off_ (by omega) (by rw [ln]; omega)),
    word_same B hi hj K (by omega) hl⟩

/-- Project the unchanged account to the footprint used by the vault. -/
theorem other_left (B : Began g0 g c A L D l) (W : Whole g D l) {i j low : Nat} (hi : i < c) (hj : j < c) (hl : low ≤ 8) (ne : A i ≠ A j) (K : Keeps (wrote_ (A j) (L j) low) g g') (S : Runtime) (I V k : Dg) :
    Did S Q Tx I V k ⟨g, A i⟩ ⟨g', A i⟩ := by
  obtain ⟨same, money⟩ := other_same B hi hj hl ne K
  obtain ⟨x, hx⟩ := W.there B hi (o := aLamports) (by decide)
  exact .left same fun _ => ⟨x, x, hx, money.trans hx, Nat.le_refl _⟩

/-- Outside the regions of a symbolic trace, even the balance is preserved. -/
theorem swept_frame (B : Began g0 g c A L D l) {ks : List Nat} (lt : ∀ i ∈ ks, i < c)
    (q : SameOf ks A who) {o : Trail} (H : Holds ε (regionsOf ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) {spec : Nat → Trail → Bool}
    (says : loose ks who spec o = true) : ExceptAt g g' c A ks := by
  intro i hi ne
  have few := B.walked.few
  simp only [loose, Bool.and_eq_true] at says
  have hh := says.1.2
  refine ⟨?_, beside_lam B H e0 hi (fun r hr => ?_) hh⟩
  · rcases accounts_after B lt q H e0 eb ex (spec := fun _ => true) (by simp) hh i hi with same | ⟨j, hj, -, eq, -⟩
    · exact same
    · exact absurd eq (ne j hj)
  · rw [eb, ex]
    have sm := B.small hi
    have h0 : heap + 32768 ≤ input := by decide
    rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨j, hj, -, rfl⟩
    · left; show heap + 32768 ≤ A i; omega
    · right; show _ ≤ D; omega
    · right; show _ ≤ D + l; omega
    · have cj := lt j hj
      have rd : rData = 33 := rfl
      have rp : rProg = 34 := rfl
      rw [base_acct (by omega), show extOf L (j + 1) = span (L j) by unfold extOf; rw [ite_eq_right (by omega)]; rfl]
      rcases B.walked.walk.apart i j hi cj with x | x | x
      · exact absurd x.1 (ne j hj)
      · right; simp only [span] at x; omega
      · left; exact x

theorem own_same (B : Began g0 g c A L D l) {j low : Nat} (hj : j < c) (hl : low ≤ 8) (K : Keeps (wrote_ (A j) (L j) low) g g') {I : Dg} (h : (Acc.mk g (A j)).own I) : (Acc.mk g' (A j)).own I := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨y, fun i hi => (word_same B hj hj K (by have : aOwner = 40 := rfl; have : aData = 88 := rfl; omega) hl).trans (a i hi), b⟩

theorem tag_is : tag = Settle.claimsTag := by decide +kernel

/-- **A run that wrote behind the account's name.** -/
theorem named_foot (by_ : ByClaims g) (B : Began g0 g c A L D l) (W : Whole g D l) {j : Nat} (hj : j < c) (own : (Acc.mk g (A j)).own (progOf g D l)) (tg : (Acc.mk g (A j)).w 0 = some Settle.claimsTag)
    (K : Keeps (wrote_ (A j) (L j) 8) g g') : FootAny Q Tx g g' c A D l := fun S V i hi => by
  by_cases e : A i = A j
  · rw [e]
    exact .claims by_ own (.inr tg) (.inr ⟨own_same B hj (Nat.le_refl _) K own, (word_same B hj hj K (o := aData + 0) (by omega) (Nat.le_refl _)).trans tg⟩)
  · exact other_left B W hi hj (Nat.le_refl _) e K S _ V _

/-- The word that says which instruction it is stays. -/
theorem tag_owned {low : Nat} (P : Placed C len headLen) (K : Known_ known C len m) (k : Keeps (owns C len low) m g') {x : UInt64} (h : wd m tagAt = some x) : wd g' tagAt = some x := by
  have hh : tagAt = 12884903064 := rfl
  have es : scratch = 12884902176 := rfl
  have ek : kindAt = 12884903064 := rfl
  have eh : heapEnd = 12884934656 := rfl
  have i0 : input = 17179869184 := rfl
  have lo := P.low
  refine (k.wd K.flat (by omega) fun y hy => ?_).trans h
  simp only [owns, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-! ## The instructions -/

theorem opened_runs : sweepsOf [0, 1] (fun _ => []) opened 400 (fun who o => sets (who 1 + 1) o && named (who 1 + 1) Settle.claimsTag o) = true := by decide +kernel

/-- At an ordinary claims operation the claims account is at slot 1. -/
def Retained (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (I : Dg) : Prop :=
  1 < c ∧ (Acc.mk g (A 1)).own I ∧ (Acc.mk g (A 1)).w 0 = some Settle.claimsTag ∧
  (Acc.mk g' (A 1)).own I ∧ (Acc.mk g' (A 1)).w 0 = some Settle.claimsTag ∧
  ExceptAt g g' c A [1]

/-- One that begins with `opened`, and after that writes where it may. -/
theorem body_foot (by_ : ByClaims g) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {b : Stm} (hb : b.safe known headLen 8 fine = true) {n : Nat}
    (r : (Stm.seq opened b).eval S statements (n + 1) 1 g = .ok g') :
    (TagSame g g' ∧ FootAny Q Tx g g' c A D l) ∧ Retained g g' c A (progOf g D l) := by
  obtain ⟨m, r1, r2⟩ := Res.bind_ok r
  have two : 2 ≤ c := at_least (N := 2) B (by decide) rfl r1
  have lt : ∀ i ∈ [0, 1], i < c := by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (by decide) lt opened_runs r1
  rw [Bool.and_eq_true] at says
  obtain ⟨f1, f2, f3⟩ := q.first 1 (by decide)
  have p := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  obtain ⟨own, tg⟩ := named_ok W B H e0 eb p.lt says.2
  obtain ⟨K, P, ts, k⟩ := found_ B W H (mem_regionsOf.2 (.inl rfl)) e0 eb p says.1
  obtain ⟨-, k'⟩ := safe_ok T parts_safe.1 P (calls_fine parts_safe.2 P) (n + 1) 1 b hb K r2
  have frame := wrote_in k k'
  refine ⟨⟨fun x hx => tag_owned P K k' (ts x hx), named_foot by_ B W p.lt own tg frame⟩,
    two, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [f3]
  · rwa [f3]
  · rw [f3]; exact own_same B p.lt (Nat.le_refl _) frame own
  · rw [f3]; exact (word_same B p.lt p.lt frame (o := aData + 0) (by omega) (Nat.le_refl _)).trans tg
  · intro i hi ne
    exact other_same B hi p.lt (Nat.le_refl _) (by rw [← f3]; exact ne 1 (by decide)) frame

/-! ### It is closed -/

def closes_ (r : Nat) (o : Trail) : Bool := named r Settle.claimsTag o && gone_ r o
def closeEffects (who : Nat → Nat) (o : Trail) : Bool :=
  loose [0, 1] who closes_ o && who 0 == 0 && who 1 == 1 && closes_ 2 o &&
  Sym.look .b8 2 aLamports o.at_.sym.cells = some (.lit 0) &&
  Sym.look .b8 2 aLen o.at_.sym.cells = some (.lit 0) &&
  Sym.look .b8 1 aLamports o.at_.sym.cells = some (.bin .add (.old .b8 1 aLamports) (.old .b8 2 aLamports)) &&
  rises 1 o.at_.sym.facts (.bin .add (.old .b8 1 aLamports) (.old .b8 2 aLamports))

theorem close_runs : sweepsOf [0, 1] (fun _ => []) close_ 4000 closeEffects = true := by decide +kernel

/-- The payer receives the entire balance of the closed account. -/
def Closed (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (I : Dg) : Prop :=
  1 < c ∧ A 0 ≠ A 1 ∧ (Acc.mk g (A 1)).own I ∧ (Acc.mk g (A 1)).w 0 = some Settle.claimsTag ∧
  (Acc.mk g' (A 1)).nobodys ∧ wd g' (A 1 + aLen) = some 0 ∧ wd g' (A 1 + aLamports) = some 0 ∧
  (∃ a b v : UInt64, wd g (A 0 + aLamports) = some a ∧ wd g (A 1 + aLamports) = some b ∧
    wd g' (A 0 + aLamports) = some v ∧ v.toNat = a.toNat + b.toNat) ∧
  ExceptAt g g' c A [0, 1]

theorem close_foot (by_ : ByClaims g) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : close_.eval S statements (n + 1) 1 g = .ok g') :
    (TagSame g g' ∧ FootAny Q Tx g g' c A D l) ∧ Closed g g' c A (progOf g D l) := by
  have two : 2 ≤ c := by obtain ⟨m, r1, -⟩ := Res.bind_ok r; exact at_least (N := 2) B (by decide) rfl r1
  have lt : ∀ i ∈ [0, 1], i < c := by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (by decide) lt close_runs r
  simp only [closeEffects, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨loose', w0⟩, w1⟩, closed⟩, zero⟩, len⟩, paid⟩, rose⟩ := says
  have p := placeIn (who := who) (Ks := [0, 1]) B e0 eb (lt 1 (by decide)) (by decide) w1
  have payer := placeIn (who := who) (Ks := [0, 1]) B e0 eb (lt 0 (by decide)) (by decide) w0
  simp only [closes_, Bool.and_eq_true] at closed
  obtain ⟨named', gone⟩ := closed
  obtain ⟨own, tag'⟩ := named_ok W B H e0 eb p.lt named'
  refine ⟨⟨loose_tag H e0 loose', foot_any B W lt q H e0 eb ex loose' ?_⟩, two,
    q.apart 0 (by decide) 1 (by decide) w0 w1 (by decide), own, tag', gone_ok W B H e0 eb p.lt p.there gone,
    p.word W B H (o := aLen) (by decide) len, p.word W B H (o := aLamports) (by decide) zero,
    ⟨_, _, _, payer.old W B (o := aLamports) (by decide), p.old W B (o := aLamports) (by decide),
      payer.word W B H (o := aLamports) (by decide) paid, ?_⟩,
    swept_frame B lt q H e0 eb ex loose'⟩
  · intro j hj wj s S' V
    simp only [closes_, Bool.and_eq_true] at s
    have z := placeIn (who := who) B e0 eb (lt j hj) hj wj
    obtain ⟨owned, tag1⟩ := named_ok W B H e0 eb z.lt s.1
    exact .claims by_ owned (.inr tag1) (.inl (gone_ok W B H e0 eb z.lt z.there s.2))
  · have more := rises_more H rose
    let a := (V.old .b8 1 aLamports).val ε
    let b := (V.old .b8 2 aLamports).val ε
    change a.toNat ≤ (a + b).toNat at more
    change (a + b).toNat = a.toNat + b.toNat
    rw [UInt64.toNat_add] at more ⊢
    have := a.toNat_lt; have := b.toNat_lt
    omega

/-! ### It is opened -/

/-- The first word of its data was zero. -/
def unnamed (r : Nat) (o : Trail) : Bool := ([⟨.eq, .old .b8 r (aData + 0), .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts
theorem open_runs : sweepsOf [0, 2] (fun _ => []) openStart 400 (fun who o => sets (who 2 + 1) o && ours (who 2 + 1) o && unnamed (who 2 + 1) o) = true := by decide +kernel

def Opened (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (I : Dg) : Prop :=
  2 < c ∧ (Acc.mk g (A 2)).own I ∧ (Acc.mk g (A 2)).w 0 = some 0 ∧
  (Acc.mk g' (A 2)).own I ∧ (Acc.mk g' (A 2)).w 0 = some Settle.claimsTag ∧
  ExceptAt g g' c A [2]

/-- **An account of the program whose data begins with zero gets the name of one of claims**, and every other is as it was. -/
theorem open_foot (by_ : ByClaims g) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : open_.eval S statements (n + 1) 1 g = .ok g') :
    (TagSame g g' ∧ FootAny Q Tx g g' c A D l) ∧ Opened g g' c A (progOf g D l) := by
  obtain ⟨m2, r12, r3⟩ := Res.bind_ok r
  obtain ⟨m1, r1, r2⟩ := Res.bind_ok r12
  have three : 3 ≤ c := at_least (N := 3) B (by decide) rfl r1
  have lt : ∀ i ∈ [0, 2], i < c := by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (by decide) lt open_runs r1
  simp only [Bool.and_eq_true] at says
  obtain ⟨⟨s1, s2⟩, s3⟩ := says
  obtain ⟨f1, f2, f3⟩ := q.first 2 (by decide)
  have p := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  have own := ours_ok W B H p s2
  have zero : (Acc.mk g (A (who 2))).w 0 = some 0 := by
    have f := H.fact (of_decide_eq_true s3)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    exact (p.old W B (o := aData + 0) (by decide)).trans (congrArg some f)
  obtain ⟨K1, P, ts, k1⟩ := found_ B W H (mem_regionsOf.2 (.inl rfl)) e0 eb p s1
  obtain ⟨K2, k2⟩ := safe_ok T parts_safe.1 P (calls_fine parts_safe_new P) (n + 1) 1 openBody open_safe K1 r2
  -- The name.
  have hh : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have da : aData = 88 := rfl
  have sm := B.small p.lt
  have here : claims.val m2 = some (.ofNat (A (who 2))) := by
    obtain ⟨v, hv, x, h1, h2, h3⟩ := K2.slots (gClaims, .acc 0 0) (by decide +kernel)
    have : v = .ofNat (A (who 2)) := UInt64.toNat_inj.mp (by rw [h3, lit_toNat (by omega)]; omega)
    subst this
    rw [show claims = at_ gClaims from rfl, at_val]; exact hv
  have r3 := Res.of_ok r3
  simp only [Option.bind_eq_some_iff] at r3
  obtain ⟨a, ha, v, hv, st⟩ := r3
  cases hv
  have ha : claims.val m2 = some a := ha
  rw [here] at ha; cases ha
  rw [ofNat_off _ (by decide)] at st
  have k3 := store_keeps K2.flat st
  have tg := store_load K2.flat st
  rw [lit_toNat (by have : hw 0 = 88 := rfl; omega)] at k3
  have long : 8 ≤ L (who 2) := Nat.le_trans (by decide +kernel) P.long
  have k3 : Keeps (owns (A (who 2)) (L (who 2)) 0) m2 g' := k3.widen fun x hx => ⟨(A (who 2) + aData + 0, L (who 2) - 0), by simp [owns], by
    cases List.mem_singleton.1 hx; have : hw 0 = 88 := rfl; simp only [size]; omega⟩
  have K := wrote_in k1 (k2.trans k3)
  have kept := own_same B p.lt (Nat.zero_le _) K own
  have tagged : (Acc.mk g' (A (who 2))).w 0 = some Settle.claimsTag := tag_is ▸ tg
  refine ⟨⟨fun x hx => tag_owned P K1 (k2.trans k3) (ts x hx), ?_⟩, three, ?_, ?_, ?_, ?_, ?_⟩
  · intro S V i hi
    by_cases e : A i = A (who 2)
    · rw [e]
      exact .claims by_ own (.inl zero) (.inr ⟨kept, tagged⟩)
    · exact other_left B W hi p.lt (Nat.zero_le _) e K S _ V _
  · rwa [f3]
  · rwa [f3]
  · rwa [f3]
  · rwa [f3]
  · intro i hi ne
    exact other_same B hi p.lt (Nat.zero_le _) (by rw [← f3]; exact ne 2 (by decide)) K

def ClaimsEffect (op : Nat) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (I : Dg) : Prop :=
  if op = 51 then Opened g g' c A I
  else if op = 58 then Closed g g' c A I
  else Retained g g' c A I

/-- OPEN names slot 2, CLOSE refunds slot 0 from slot 1, and all other instructions
retain the claims record at slot 1. Addresses outside each footprint are unchanged. -/
theorem handled_foot (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {x : Nat × Stm} (hx : x ∈ handled) (at_x : wd g tagAt = some (.ofNat x.1)) {n : Nat}
    (r : x.2.eval S statements (n + 1) 1 g = .ok g') :
    (TagSame g g' ∧ FootAny Q Tx g g' c A D l) ∧ ClaimsEffect x.1 g g' c A (progOf g D l) := by
  have by_ : ByClaims g := ⟨x, hx, at_x⟩
  by_cases h1 : x.1 = 51
  · obtain rfl : x = (51, open_) := (by decide +kernel : ∀ y ∈ handled, y.1 = 51 → y = (51, open_)) x hx h1
    exact open_foot by_ T Y B W r
  by_cases h2 : x.1 = 58
  · obtain rfl : x = (58, close_) := (by decide +kernel : ∀ y ∈ handled, y.1 = 58 → y = (58, close_)) x hx h2
    exact close_foot by_ T Y B W r
  rw [ClaimsEffect, ite_eq_right h1, ite_eq_right h2]
  have safe := List.all_eq_true.mp bodies_safe x (List.mem_filter.2 ⟨hx, by simp [h1, h2]⟩)
  obtain ⟨op, s⟩ := x
  dsimp only at safe r
  unfold body? at safe
  split at safe
  · rename_i b e
    split at e
    · rename_i a b' 
      split at e
      · rename_i ea; cases e; subst ea; exact body_foot by_ T Y B W safe r
      · cases e
    · cases e
  · cases safe

/-! ## The record of a sealed program -/

/-- The loop that hashes writes the sponge, its own numbers, and in the record whether it is done and the digest. -/
def programJ (who : Nat → Nat) : List Join :=
  { stm := raise yX yFrom, outs := [heapAt yX 8] } :: { stm := lower sLeft yTo, outs := [heapAt sLeft 8] } :: { stm := raise sLeft yX, outs := [heapAt sLeft 8] } :: { stm := lower yTo yTotal, outs := [heapAt yTo 8] } ::
  program.loops.map fun s => { stm := s, outs := [heapAt lanes 520, heapAt yFrom 16, heapAt yLeft 8, heapAt yX 8, ⟨who 2 + 1, hw rcDone, some 64⟩] }
/-- It was made, under the name of a record; or was one, and still is. -/
def recorded (r : Nat) (o : Trail) : Bool := (strange r o && Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.lit recordTag)) || (named r recordTag o && headKept r o)
def recordedWithPayer (who : Nat → Nat) (o : Trail) : Bool :=
  (strange (who 2 + 1) o && Sym.look .b8 (who 2 + 1) (aData + 0) o.at_.sym.cells = some (.lit recordTag)) ||
  (named (who 2 + 1) recordTag o && headKept (who 2 + 1) o && lamKept (who 0 + 1) o)

theorem program_runs : sweepsOf [0, 2] programJ program 6000 (fun who o =>
    loose [0, 2] who recorded o && recordedWithPayer who o) = true := by decide +kernel

theorem record_name : recordTag ∈ 0 :: otherNames ++ strangeNames ∧ recordTag ≠ vaultTag_ ∧ recordTag ≠ Settle.checkTag := by decide +kernel

/-- Either the record was made from a system account or its previous name was
retained. Slot 0 may fund creation. Every other distinct account is unchanged. -/
def ProgramRecord (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (I : Dg) : Prop :=
  c = 4 ∧ (Acc.mk g' (A 2)).own I ∧ (Acc.mk g' (A 2)).w 0 = some recordTag ∧
  ((Acc.mk g (A 2)).nobodys ∨ ((Acc.mk g (A 2)).own I ∧ (Acc.mk g (A 2)).w 0 = some recordTag ∧
    wd g' (A 0 + aLamports) = wd g (A 0 + aLamports))) ∧
  ExceptAt g g' c A [0, 2]

/-- CLAIMS_PROGRAM creates or retains the sealed program record. -/
theorem program_foot (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {n : Nat} (r : program.eval S statements (n + 1) 1 g = .ok g') :
    (TagSame g g' ∧ FootAny Q Tx g g' c A D l) ∧ ProgramRecord g g' c A (progOf g D l) := by
  have lt : ∀ i ∈ [0, 2], i < c := by rw [count_is (N := 4) (by decide +kernel) B r]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, evs⟩ := sweepsOf_ok T Y B (by decide) lt program_runs r
  rw [Bool.and_eq_true] at says
  obtain ⟨loose', recd⟩ := says
  have record : ProgramRecord g g' c A (progOf g D l) := by
    obtain ⟨f1, f2, f3⟩ := q.first 2 (by decide)
    have p := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
    have frame := swept_frame B lt q H e0 eb ex loose'
    unfold ProgramRecord
    rw [f3]
    simp only [recordedWithPayer, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, lamKept] at recd
    rcases recd with ⟨m, t⟩ | ⟨⟨a, k⟩, money⟩
    · obtain ⟨no, own, -⟩ := strange_ok W B H p (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) evs m
      exact ⟨count_is (N := 4) (by decide +kernel) B r, own, p.word W B H (o := aData + 0) (by decide) t, .inl no, frame⟩
    · obtain ⟨own, tag'⟩ := named_ok W B H e0 eb p.lt a
      obtain ⟨kept, tagged⟩ := headKept_ok W B H p k own tag'
      obtain ⟨g1, g2, g3⟩ := q.first 0 (by decide)
      have payer := placeIn (who := who) B e0 eb (lt _ g1) g1 g2
      have balance : wd g' (A 0 + aLamports) = wd g (A 0 + aLamports) := by
        rw [g3]
        exact payer.same W B H (o := aLamports) (by decide) money
      exact ⟨count_is (N := 4) (by decide +kernel) B r, kept, tagged, .inr ⟨own, tag', balance⟩, frame⟩
  refine ⟨⟨loose_tag H e0 loose', foot_any B W lt q H e0 eb ex loose' ?_⟩, record⟩
  intro j hj wj s S' V
  have p := placeIn (who := who) B e0 eb (lt j hj) hj wj
  have name : AtName S' Q (progOf g D l) V (keyOf_ g A j) recordTag := .other record_name.1 record_name.2.1
  simp only [recorded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at s
  rcases s with ⟨m, t⟩ | ⟨a, k⟩
  · obtain ⟨no, own, -⟩ := strange_ok W B H p (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) evs m
    exact .made recordTag no own (p.word W B H (o := aData + 0) (by decide) t) name record_name.2.2 (unkind record_name.1)
  · obtain ⟨own, tag⟩ := named_ok W B H e0 eb p.lt a
    obtain ⟨own', tag'⟩ := headKept_ok W B H p k own tag
    exact .kept recordTag own tag name (fun e => absurd e record_name.2.2) (.inr ⟨own', tag', fun e => absurd e record_name.2.1, unkind record_name.1⟩)

/-- A different word at the record address cannot represent a successful OPEN. -/
#tooth tooth_open_wrong_tag : ∀ {I : Dg} {u : UInt64}, u ≠ Settle.claimsTag →
    (Acc.mk g' (A 2)).w 0 = some u → ¬ Opened g g' c A I := by
  rintro I u bad read ⟨_, _, _, _, tag', -⟩
  exact bad (Option.some.inj (read.symm.trans tag'))

end
#assert_std_axioms other_same swept_frame body_foot close_foot open_foot handled_foot program_foot tooth_open_wrong_tag
end SolanaLift.Shown
