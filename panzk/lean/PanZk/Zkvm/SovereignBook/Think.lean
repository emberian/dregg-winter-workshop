-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Acts

/-! # What a reflex thinks, on words

`Rules` is what region `11` finds of one letter or the wakeup, and `rules_enc` that it is `Reflex.meets` and the acts that come of it. `Letters` is the same of region `10` and the letters of a cut. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- A word as a block. -/
def wordB (w : Word) : Dg := ⟨w, 0#64, 0#64, 0#64⟩

theorem wordB_inj {a b : Word} (h : wordB a = wordB b) : a = b := congrArg Dg.a h
theorem map_wordB {a b : List Word} (h : a.map wordB = b.map wordB) : a = b := by
  have := congrArg (List.map Dg.a) h
  simpa only [List.map_map, Function.comp_def, wordB, List.map_id'] using this
theorem words_blocks (ws : List Nat) : ws.map (numD · 0 0 0) = (ws.map w64).map wordB := by rw [List.map_map]; rfl

/-! ## The first rule that fires -/

/-- The counts of the rules `r` after one thing, and the rule that fired: the first that does, unless one has. -/
def walk (l : Option Letter) (luck : Nat) : List Rule → List Nat → Bool → List Nat × Option Rule
  | x :: xs, m :: ms, found =>
    if x.tag == (l.map fun l => l.words[0]?.getD 0) && decide (m < x.times) && decide (luck < x.odds) && !found then
      ((m + 1) :: (walk l luck xs ms true).1, some x)
    else (m :: (walk l luck xs ms found).1, (walk l luck xs ms found).2)
  | _, ms, _ => (ms, none)

theorem walk_found (l : Option Letter) (luck : Nat) : ∀ (xs : List Rule) (ms : List Nat), walk l luck xs ms true = (ms, none)
  | [], ms => by cases ms <;> rfl
  | _ :: _, [] => rfl
  | x :: xs, m :: ms => by simp [walk, walk_found l luck xs ms]

theorem walk_find (l : Option Letter) (luck : Nat) : ∀ (xs : List Rule) (ms pre : List Nat), xs.length = ms.length →
    match (xs.zipIdx pre.length).find? fun (x, j) => x.fires (pre ++ ms) l luck j with
    | none => walk l luck xs ms false = (ms, none)
    | some (x, j) => pre.length ≤ j ∧ j < pre.length + ms.length ∧ pre ++ (walk l luck xs ms false).1 = (pre ++ ms).set j (fired (pre ++ ms) j + 1) ∧ (walk l luck xs ms false).2 = some x
  | [], [], pre, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: xs, m :: ms, pre, h => by
    have at_ : fired (pre ++ m :: ms) pre.length = m := by simp [fired]
    have ih := walk_find l luck xs ms (pre ++ [m]) (Nat.succ.inj h)
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at ih
    rw [List.zipIdx_cons, List.find?_cons]
    dsimp only
    have same : x.fires (pre ++ m :: ms) l luck pre.length = (x.tag == (l.map fun l => l.words[0]?.getD 0) && decide (m < x.times) && decide (luck < x.odds) && !false) := by
      unfold Rule.fires; rw [at_, Bool.not_false, Bool.and_true]
    cases f : x.fires (pre ++ m :: ms) l luck pre.length with
    | true =>
      rw [f] at same
      simp only [walk, ← same, ite_true, walk_found]
      refine ⟨Nat.le_refl _, by simp, ?_, trivial⟩
      rw [at_]; simp
    | false =>
      rw [f] at same
      simp only [walk, ← same, Bool.false_eq_true, ite_false]
      revert ih
      cases (xs.zipIdx (pre.length + 1)).find? fun (x, j) => x.fires (pre ++ m :: ms) l luck j with
      | none => intro ih; rw [ih]
      | some y =>
        intro ⟨a, b, c, d⟩
        refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, d⟩
        rw [← c]; simp

/-- **A reflex with a count for each rule goes through its rules once.** -/
theorem meets_walk (H : Comp) (r : Reflex) (seed : Digest) (memory : List Nat) (i : Nat) (l : Option Letter) (len : r.length = memory.length) :
    r.meets H seed memory i l = ((walk l (draw H seed i) r memory false).1, ((walk l (draw H seed i) r memory false).2.map fun x => x.does.filterMap (·.act l)).getD []) := by
  have w := walk_find l (draw H seed i) r memory [] len
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at w
  unfold Reflex.meets
  revert w
  cases r.zipIdx.find? fun (x, j) => x.fires memory l (draw H seed i) j with
  | none => intro w; rw [w]; rfl
  | some y =>
    obtain ⟨x, j⟩ := y
    intro ⟨_, b, c, d⟩
    dsimp only at b c d ⊢
    rw [c, d]
    unfold count
    rw [show j + 1 - memory.length = 0 by omega]
    simp

theorem walk_length (l : Option Letter) (luck : Nat) : ∀ (xs : List Rule) (ms : List Nat) (f : Bool), (walk l luck xs ms f).1.length = ms.length
  | [], ms, _ => by cases ms <;> rfl
  | _ :: _, [], _ => rfl
  | x :: xs, m :: ms, f => by
    unfold walk
    split
    · simp [walk_length l luck xs ms]
    · simp [walk_length l luck xs ms]

/-! ## A rule's lane -/

/-- A rule as a lane has it: its two blocks, and how often it fired. -/
structure RuleW where
  head : Dg
  does : Dg
  count : Word

/-- What a rule is about: a letter or the wakeup, by its first word and its luck. -/
structure Thing where
  isL : Bool
  tag : Word
  luck : Word

def Thing.kind (t : Thing) : Word := if t.isL then 1#64 else 0#64

def FiresW (t : Thing) (found : Word) (r : RuleW) : Prop := ((r.head.a = t.kind ∧ r.head.b = t.tag) ∧ (r.count.toNat < r.head.d.toNat ∧ t.luck.toNat < r.head.c.toNat)) ∧ found = 0#64
instance (t : Thing) (found : Word) (r : RuleW) : Decidable (FiresW t found r) := inferInstanceAs (Decidable (_ ∧ _))

/-- The list whose digest is `d` does this. -/
def Done (H : Comp) (Q : Asked) (A : Around) (isL : Bool) (lf lh : Dg) (Is : Deed → Prop) (d : Dg) (st st' : St) : Prop :=
  ∃ ys : List Deed, ChainIn H Q Dg.zero (ys.map fun y => chain H y.blocks) ∧ chain H (ys.map fun y => chain H y.blocks) = d ∧ Deeds H Q A isL lf lh Is ys st st'

/-- The lanes of the rules `rs`. `n` is the digest of the new counts so far, and `m'` what it is in the end. -/
def RulesRun (H : Comp) (Q : Asked) (A : Around) (t : Thing) (lf lh : Dg) (Is : Deed → Prop) (st st' : St) (m' : Dg) : List RuleW → Word → Dg → Prop
  | [], found, n => n = m' ∧ (found = 0#64 → st = st')
  | r :: rs, found, n =>
    (FiresW t found r → Done H Q A t.isL lf lh Is r.does st st') ∧ Q n (wordB (r.count + if FiresW t found r then 1#64 else 0#64)) ∧
      RulesRun H Q A t lf lh Is st st' m' rs (if FiresW t found r then 1#64 else found) (H n (wordB (r.count + if FiresW t found r then 1#64 else 0#64)))

/-- What the rules of the mind with the digest `mind` make of a thing: the counts and the blocks before it, and after. -/
def Rules (H : Comp) (Q : Asked) (A : Around) (t : Thing) (lf lh : Dg) (Is : Deed → Prop) (mind m m' : Dg) (st st' : St) : Prop :=
  ∃ rs : List RuleW, (∀ r ∈ rs, ChainIn H Q Dg.zero [r.head, r.does]) ∧ ChainIn H Q (H Dg.zero reflexTag) (rs.map fun r => chain H [r.head, r.does]) ∧
    chainFrom H (H Dg.zero reflexTag) (rs.map fun r => chain H [r.head, r.does]) = mind ∧ ChainIn H Q Dg.zero (rs.map fun r => wordB r.count) ∧ chain H (rs.map fun r => wordB r.count) = m ∧
    RulesRun H Q A t lf lh Is st st' m' rs 0#64 Dg.zero

/-- The thing is this letter, or the wakeup. -/
structure IsThing (t : Thing) (l : Option Letter) (luck : Nat) : Prop where
  isL : t.isL = l.isSome
  tag : t.tag = w64 ((l.map fun l => l.words[0]?.getD 0).getD 0)
  luck : t.luck.toNat = luck

theorem first_fits {l : Option Letter} (fl : ∀ x, l = some x → FitsLetter x) : ((l.map fun l => l.words[0]?.getD 0).getD 0) < word64 := by
  cases l with
  | none => exact (by decide : 0 < word64)
  | some x =>
    show (x.words[0]?).getD 0 < word64
    cases e : x.words[0]? with
    | none => exact (by decide : 0 < word64)
    | some w => exact (fl x rfl).words w (List.mem_of_getElem? e)

theorem fires_iff {t : Thing} {l : Option Letter} {luck : Nat} (it : IsThing t l luck) (fl : ∀ x, l = some x → FitsLetter x) {x : Rule} (fx : FitsRule x) {m : Nat} (fm : m < word64) {r : RuleW}
    (hh : r.head = x.head) (hm : r.count = w64 m) (found : Bool) :
    FiresW t (if found then 1#64 else 0#64) r ↔ (x.tag == (l.map fun l => l.words[0]?.getD 0) && decide (m < x.times) && decide (luck < x.odds) && !found) = true := by
  have nf : ((if found then 1#64 else 0#64 : Word) = 0#64) ↔ found = false := by cases found <;> decide
  have tagIff : (r.head.a = t.kind ∧ r.head.b = t.tag) ↔ x.tag = l.map fun l => l.words[0]?.getD 0 := by
    have ff := first_fits fl
    rw [hh, it.tag]
    unfold Thing.kind Rule.head
    rw [it.isL]
    cases tg : x.tag with
    | none =>
      cases l with
      | none => simp [numD, w64]
      | some y => simp [numD, w64]
    | some k =>
      have fk := fx.tag k tg
      cases l with
      | none => simp [numD, w64]
      | some y =>
        simp only [Option.map_some, Option.getD_some, Option.some.injEq] at ff ⊢
        constructor
        · rintro ⟨_, h⟩; exact w64_inj fk ff h
        · intro h; exact ⟨rfl, by rw [h]; rfl⟩
  unfold FiresW
  rw [nf, tagIff, hm, w64_toNat fm, it.luck, hh]
  unfold Rule.head
  rw [numD_d fx.times, numD_c fx.odds]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

theorem rulesRun_enc (nb : ¬ Book.Broken H Q) {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {l : Option Letter} (fl : ∀ x, l = some x → FitsLetter x) {lf lh : Dg}
    (fr : From l lf lh) {Is : Deed → Prop} (is : ∀ (d : Does) (y : Deed), d.Fits → d.blocks H = y.blocks → Is y → y.v = w64 (d.amount l)) {t : Thing} {luck : Nat} (it : IsThing t l luck)
    {e : Ep} (ok : EpOk H Q e) {st' : St} {m' : Dg} :
    ∀ {xs : List Rule} {ms : List Nat} {rs : List RuleW} {found : Bool} {n : Dg}, (∀ x ∈ xs, FitsRule x) → (∀ x ∈ xs, RuleIn H Q x) → (∀ m ∈ ms, m < word64) →
      xs.map (Rule.dg H) = rs.map (fun r => chain H [r.head, r.does]) → (∀ r ∈ rs, ChainIn H Q Dg.zero [r.head, r.does]) → ms.map w64 = rs.map (·.count) →
      RulesRun H Q (around T s c) t lf lh Is (e.enc H) st' m' rs (if found then 1#64 else 0#64) n →
      m' = chainFrom H n ((walk l luck xs ms found).1.map (numD · 0 0 0)) ∧ ChainIn H Q n ((walk l luck xs ms found).1.map (numD · 0 0 0)) ∧ (∀ m ∈ (walk l luck xs ms found).1, m < word64) ∧
        (found = false → let e' := (((walk l luck xs ms found).2.map fun x => x.does).getD []).foldl (Ep.did T c.slot s.episode l) e; st' = e'.enc H ∧ EpOk H Q e')
  | [], [], [], found, n, _, _, _, _, _, _, ⟨h₁, h₂⟩ => ⟨h₁.symm, trivial, fun _ m => (nomatch m), fun f => ⟨(h₂ (by rw [f]; rfl)).symm, ok⟩⟩
  | [], _ :: _, [], _, _, _, _, _, _, _, e, _ => by cases e
  | [], _, _ :: _, _, _, _, _, _, e, _, _, _ => by cases e
  | _ :: _, _, [], _, _, _, _, _, e, _, _, _ => by cases e
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, e, _ => by cases e
  | x :: xs, m :: ms, r :: rs, found, n, fx, ix, fm, e₁, ir, e₂, ⟨h₁, h₂, h₃⟩ => by
    simp only [List.map_cons, List.cons.injEq] at e₁ e₂
    have rx := ix x List.mem_cons_self
    have hb := chain_eq nb rx.whole (ir r List.mem_cons_self) e₁.1
    simp only [List.cons.injEq, and_true] at hb
    obtain ⟨hh, hd⟩ := hb
    have fxx := fx x List.mem_cons_self
    have fmm := fm m List.mem_cons_self
    have iff := fires_iff it fl fxx fmm hh.symm e₂.1.symm found
    have rec_ := fun {found n} => rulesRun_enc nb ft (s := s) fs fl fr is it ok (m' := m') (st' := st') (xs := xs) (ms := ms) (rs := rs) (found := found) (n := n) (fun y m => fx y (List.mem_cons_of_mem _ m))
      (fun y m => ix y (List.mem_cons_of_mem _ m)) (fun y m => fm y (List.mem_cons_of_mem _ m)) e₁.2 (fun y m => ir y (List.mem_cons_of_mem _ m)) e₂.2
    by_cases f : FiresW t (if found then 1#64 else 0#64) r
    · have g := iff.1 f
      have fires := f
      simp only [f, ite_true] at h₂ h₃
      have nf : found = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at g; exact g.2
      have times : m + 1 < word64 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        have := g.1.1.2; have := fxx.times; omega
      have c1 : r.count + 1#64 = w64 (m + 1) := by rw [← e₂.1, show (1#64 : Word) = w64 1 from rfl, w64_add]
      rw [c1] at h₂ h₃
      obtain ⟨k₁, k₂, k₃, _⟩ := rec_ (found := true) h₃
      simp only [walk, g, ite_true]
      refine ⟨k₁, ⟨h₂, k₂⟩, ?_, fun _ => ?_⟩
      · intro y my
        rcases List.mem_cons.1 my with rfl | my
        · exact times
        · exact k₃ y my
      · obtain ⟨ys, q, hys, deeds⟩ := h₁ fires
        have same := chain_eq nb rx.does q ((hd.trans hys.symm : doesD H x.does = _))
        rw [it.isL] at deeds
        exact deeds_enc nb ft fs fl fr is ok fxx.does rx.each same deeds
    · have g : ¬ _ := fun h => f (iff.2 h)
      simp only [f, ite_false, BitVec.add_zero] at h₂ h₃
      rw [← e₂.1] at h₂ h₃
      obtain ⟨k₁, k₂, k₃, k₄⟩ := rec_ (found := found) h₃
      simp only [walk, g, ite_false]
      refine ⟨k₁, ⟨h₂, k₂⟩, ?_, k₄⟩
      intro y my
      rcases List.mem_cons.1 my with rfl | my
      · exact fmm
      · exact k₃ y my

/-! ## A letter, and all of them -/

/-- The counts and the episode after the thing at place `i`. -/
def meet (H : Comp) (T : Terms) (at_ ep : Nat) (r : Reflex) (seed : Digest) (i : Nat) (l : Option Letter) (x : List Nat × Ep) : List Nat × Ep :=
  ((r.meets H seed x.1 i l).1, (r.meets H seed x.1 i l).2.foldl (Ep.act T at_ ep) x.2)

def meetAll (H : Comp) (T : Terms) (at_ ep : Nat) (r : Reflex) (seed : Digest) : List (Option Letter × Nat) → List Nat × Ep → List Nat × Ep
  | [], x => x
  | (l, i) :: rest, x => meetAll H T at_ ep r seed rest (meet H T at_ ep r seed i l x)

theorem meetAll_eq (H : Comp) (T : Terms) (at_ ep : Nat) (r : Reflex) (seed : Digest) : ∀ (ls : List (Option Letter × Nat)) (m : List Nat) (e : Ep),
    meetAll H T at_ ep r seed ls (m, e) = ((r.all H seed m ls).1, (r.all H seed m ls).2.foldl (Ep.act T at_ ep) e)
  | [], _, _ => rfl
  | (l, i) :: rest, m, e => by
    unfold meetAll meet Reflex.all
    rw [meetAll_eq H T at_ ep r seed rest]
    simp only [List.foldl_append]

theorem meetAll_append (H : Comp) (T : Terms) (at_ ep : Nat) (r : Reflex) (seed : Digest) : ∀ (a b : List (Option Letter × Nat)) (x : List Nat × Ep),
    meetAll H T at_ ep r seed (a ++ b) x = meetAll H T at_ ep r seed b (meetAll H T at_ ep r seed a x)
  | [], _, _ => rfl
  | (_, _) :: a, b, _ => meetAll_append H T at_ ep r seed a b _

/-- What holds of the counts and the episode between two things. -/
structure Between (H : Comp) (Q : Asked) (r : Reflex) (x : List Nat × Ep) : Prop where
  len : r.length = x.1.length
  fits : ∀ m ∈ x.1, m < word64
  words : WordsIn H Q x.1
  ep : EpOk H Q x.2

theorem rules_enc (nb : ¬ Book.Broken H Q) {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {l : Option Letter} (fl : ∀ x, l = some x → FitsLetter x) {lf lh : Dg}
    (fr : From l lf lh) {Is : Deed → Prop} (is : ∀ (d : Does) (y : Deed), d.Fits → d.blocks H = y.blocks → Is y → y.v = w64 (d.amount l)) {t : Thing} {seed : Digest} {i : Nat}
    (it : IsThing t l (draw H seed i)) {r : Reflex} (fx : ∀ x ∈ r, FitsRule x) (ix : MindIn H Q (.reflex r)) {x : List Nat × Ep} (b : (∀ m ∈ x.1, m < word64) ∧ WordsIn H Q x.1 ∧ EpOk H Q x.2)
    {m' : Dg} {st' : St} (h : Rules H Q (around T s c) t lf lh Is ((Mind.reflex r).dg H) (wordsD H x.1) m' (x.2.enc H) st') :
    m' = wordsD H (meet H T c.slot s.episode r seed i l x).1 ∧ st' = (meet H T c.slot s.episode r seed i l x).2.enc H ∧ Between H Q r (meet H T c.slot s.episode r seed i l x) ∧
      r.length = x.1.length := by
  obtain ⟨rs, ir, q₁, e₁, q₂, e₂, run⟩ := h
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain ⟨each, whole⟩ := ix
  have s₁ := chain_eq nb whole (m := reflexTag :: rs.map fun (r : RuleW) => chain H [r.head, r.does]) ⟨whole.1, q₁⟩ e₁.symm
  simp only [List.cons.injEq, true_and] at s₁
  have s₂ := chain_eq nb b₂ q₂ e₂.symm
  have s₂ : x.1.map w64 = rs.map (·.count) := by
    rw [words_blocks] at s₂
    have : (x.1.map w64).map wordB = (rs.map (·.count)).map wordB := by rw [s₂, List.map_map]; rfl
    exact map_wordB this
  have len : r.length = x.1.length := by
    have a := congrArg List.length s₁; have b := congrArg List.length s₂
    simp only [List.length_map] at a b; omega
  obtain ⟨k₁, k₂, k₃, k₄⟩ := rulesRun_enc nb ft fs fl fr is it b₃ (found := false) fx each b₁ s₁ ir s₂ run
  obtain ⟨k₄, k₅⟩ := k₄ rfl
  have same : meet H T c.slot s.episode r seed i l x = ((walk l (draw H seed i) r x.1 false).1,
      (((walk l (draw H seed i) r x.1 false).2.map fun x => x.does).getD []).foldl (Ep.did T c.slot s.episode l) x.2) := by
    unfold meet
    rw [meets_walk H r seed x.1 i l len]
    refine Prod.ext rfl ?_
    show List.foldl _ _ _ = _
    cases (walk l (draw H seed i) r x.1 false).2 with
    | none => rfl
    | some y => exact did_all ..
  rw [same]
  exact ⟨k₁, k₄, ⟨by rw [walk_length]; exact len, k₃, k₂, k₅⟩, len⟩

/-- The block that the luck of the thing at place `i` is of. -/
def luckB (i : Word) : Dg := ⟨0x2f5447412f515353#64, 7#64, i, 0#64⟩
def luckW (H : Comp) (seed : Dg) (i : Word) : Word := (H seed (luckB i)).a &&& 255#64

theorem luck_draw (seed : Dg) (i : Nat) : (luckW H seed (w64 i)).toNat = draw H (wide seed) i := by
  unfold luckW draw luckB
  rw [nar_wide, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- Which of the words with the digest `d` is at place `k`, or `0`. -/
def WordAt (H : Comp) (Q : Asked) (d : Dg) (k v : Word) : Prop :=
  ∃ ws : List Word, ChainIn H Q Dg.zero (ws.map wordB) ∧ chain H (ws.map wordB) = d ∧ v = ws[k.toNat]?.getD 0#64

theorem wordAt_enc (nb : ¬ Book.Broken H Q) {ws : List Nat} (q : WordsIn H Q ws) {k v : Word} (h : WordAt H Q (wordsD H ws) k v) : v = w64 (ws[k.toNat]?.getD 0) := by
  obtain ⟨us, q', e, rfl⟩ := h
  have s := chain_eq nb q q' e.symm
  rw [words_blocks] at s
  have s := map_wordB s
  rw [← s, List.getElem?_map]
  cases ws[k.toNat]? <;> rfl

/-- The amount of a deed about the letter with these words: as it is, or a word of the letter; none of nobody's. -/
def Amounts (H : Comp) (Q : Asked) (isL : Bool) (words : Dg) (y : Deed) : Prop :=
  if y.a.c = 0#64 then y.v = y.a.d else if isL then WordAt H Q words y.a.d y.v else y.v = 0#64

theorem amounts_enc (nb : ¬ Book.Broken H Q) {l : Option Letter} {words : Dg} (hw : ∀ x, l = some x → words = wordsD H x.words ∧ WordsIn H Q x.words) :
    ∀ (d : Does) (y : Deed), d.Fits → d.blocks H = y.blocks → Amounts H Q l.isSome words y → y.v = w64 (d.amount l) := by
  intro d y fd hb h
  have key : ∀ n : Amount, n.Fits → y.a.c = w64 n.tag → y.a.d = w64 n.num → y.v = w64 (n.of l) := by
    intro n fn hc hn
    unfold Amounts at h
    cases n with
    | lit n => rw [ite_eq_left (show y.a.c = 0#64 from hc)] at h; rw [h, hn]; rfl
    | word k =>
      rw [ite_eq_right (show y.a.c ≠ 0#64 by rw [hc]; exact (by decide : w64 1 ≠ 0#64))] at h
      cases l with
      | none => exact h
      | some x =>
        obtain ⟨hw, qw⟩ := hw x rfl
        rw [hw] at h
        have := wordAt_enc nb qw h
        rw [hn, w64_toNat fn] at this
        exact this
  have zero : y.a.c = 0#64 → y.v = y.a.d := fun z => by unfold Amounts at h; rwa [ite_eq_left z] at h
  cases d with
  | pay to n | send to n | write to ws n | ask r n =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    exact key n fd (by rw [← hb.1]; rfl) (by rw [← hb.1]; rfl)
  | wake k | become m | soon p | payVec to ds =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    rw [zero (by rw [← hb.1]; rfl), ← hb.1]; rfl

/-- A letter as its lane has it. -/
structure LetterW where
  from_ : Dg
  hi : Dg
  words : Dg

def LetterW.blocks (x : LetterW) : List Dg := [x.from_, x.hi, x.words]

/-- The lanes of the letters from place `i` on: the counts and the blocks before them, and after. -/
def Letters (H : Comp) (Q : Asked) (A : Around) (mind seed : Dg) (m' : Dg) (st' : St) : List LetterW → Word → Dg → St → Prop
  | [], _, m, st => m = m' ∧ st = st'
  | x :: xs, i, m, st => ChainIn H Q Dg.zero x.blocks ∧ ∃ tag m₁ st₁, WordAt H Q x.words 0#64 tag ∧
      Rules H Q A ⟨true, tag, luckW H seed i⟩ x.from_ x.hi (Amounts H Q true x.words) mind m m₁ st st₁ ∧ Letters H Q A mind seed m' st' xs (i + 1#64) m₁ st₁

theorem letters_enc (nb : ¬ Book.Broken H Q) {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {seed : Dg} {r : Reflex} (fx : ∀ x ∈ r, FitsRule x)
    (ix : MindIn H Q (.reflex r)) {m' : Dg} {st' : St} : ∀ {ls : List Letter} {xs : List LetterW} {i : Nat} {x : List Nat × Ep}, (∀ l ∈ ls, FitsLetter l) → (∀ l ∈ ls, LetterIn H Q l) →
      ls.map (Letter.dg H) = xs.map (fun x => chain H x.blocks) → (∀ m ∈ x.1, m < word64) ∧ WordsIn H Q x.1 ∧ EpOk H Q x.2 →
      Letters H Q (around T s c) ((Mind.reflex r).dg H) seed m' st' xs (w64 i) (wordsD H x.1) (x.2.enc H) →
      let y := meetAll H T c.slot s.episode r (wide seed) ((ls.map some).zipIdx i) x
      m' = wordsD H y.1 ∧ st' = y.2.enc H ∧ ((∀ m ∈ y.1, m < word64) ∧ WordsIn H Q y.1 ∧ EpOk H Q y.2) ∧ y.1.length = x.1.length ∧ (ls ≠ [] → r.length = x.1.length)
  | [], [], _, _, _, _, _, b, ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm, b, rfl, fun h => absurd rfl h⟩
  | [], _ :: _, _, _, _, _, e, _, _ => by cases e
  | _ :: _, [], _, _, _, _, e, _, _ => by cases e
  | l :: ls, w :: xs, i, x, fl, il, e, b, ⟨q, tag, m₁, st₁, ht, hr, rest⟩ => by
    simp only [List.map_cons, List.cons.injEq] at e
    have li := il l List.mem_cons_self
    have hb := chain_eq nb li.whole q e.1
    simp only [Letter.blocks, LetterW.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨hf, hh, hw⟩ := hb
    have fl' : ∀ y, some l = some y → FitsLetter y := fun y h => by cases h; exact fl l List.mem_cons_self
    have fr : From (some l) w.from_ w.hi := fun y h => by cases h; exact ⟨hf.symm, by rw [← hh]; rfl⟩
    have hws : ∀ y, some l = some y → w.words = wordsD H y.words ∧ WordsIn H Q y.words := fun y h => by cases h; exact ⟨hw.symm, li.words⟩
    rw [← hw] at ht
    have it : IsThing ⟨true, tag, luckW H seed (w64 i)⟩ (some l) (draw H (wide seed) i) := ⟨rfl, wordAt_enc nb li.words ht, luck_draw seed i⟩
    obtain ⟨k₁, k₂, k₃, k₄⟩ := rules_enc nb ft fs fl' fr (amounts_enc nb hws) it fx ix b hr
    rw [k₁, k₂, show w64 i + 1#64 = w64 (i + 1) from w64_add i 1] at rest
    obtain ⟨g₁, g₂, g₃, g₄, _⟩ := letters_enc nb ft fs fx ix (i := i + 1) (fun y m => fl y (List.mem_cons_of_mem _ m)) (fun y m => il y (List.mem_cons_of_mem _ m)) e.2 ⟨k₃.fits, k₃.words, k₃.ep⟩ rest
    exact ⟨g₁, g₂, g₃, g₄.trans (k₃.len.symm.trans k₄), fun _ => k₄⟩

#assert_std_axioms walk_find meets_walk fires_iff rulesRun_enc meetAll_eq rules_enc luck_draw wordAt_enc amounts_enc letters_enc

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
