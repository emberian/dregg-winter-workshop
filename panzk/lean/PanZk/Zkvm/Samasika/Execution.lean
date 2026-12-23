-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ConsensusSound

/-!
# The chains of a run, and the slots that settle them

`ConsensusSound` compares a reader's chain with one whose later blocks are all by producers off the rules. Here producers
on the rules may be on both sides of a fork, as in a run they are: two of them win slots closer together than a block
travels, or one is shown a chain the others have not seen yet.

**A tree** (`Tree`) is every chain anybody has made, newest block first, with the two facts a run on the rules gives:
a producer on the rules makes one block in a slot it wins, and it builds on a chain at least as long as every block on
the rules that is `delay` slots old (`heard`). Blocks off the rules are in slots won off the rules; nothing else is asked
of them: any number in a slot, on any chains, shown to anybody at any time. A chain is `Viable` at a slot when it is at
least as long as every block on the rules that is `delay` old then: the chains that parties on the rules hold.

**A pivot** (`Pivot`) is a slot with one winner on the rules and none other within `delay` slots, from which the count of
slots won off the rules never catches up with the isolated slots won on the rules, to the left and to the right. It is
a condition on the slots won alone, and how often a stretch of slots has none is the odds to bound. The block of a
pivot is on every chain viable from `delay` slots later on (`viable_through_pivot`): this is the Catalan slot of Kiayias,
Quader and Russell (ePrint 2020/041), with a delay. `Quiet` is a run with a pivot in every slot.

From pivots, for the chains parties on the rules hold, the four properties of Ouroboros Genesis that Theorem 2 of
Ouroboros Samasika (ePrint 2020/352) is about:

* common prefix (`common_prefix`): two viable chains have the same blocks up to any pivot `delay` old;
* existential chain quality (`exists_ruled`): a viable chain has the block on the rules of every such pivot;
* chain growth (`growth`): between two pivots a viable chain has a block for every isolated slot won on the rules;
* chain quality (`quality`): of its blocks between two pivots, at most the slots won off the rules are off the rules.

And Lemma 4 of that paper (`fork_off_rules`): a chain that has parted from a viable one before a pivot has no block on the
rules after it. So the blocks a fork has later are counted by the slots won off the rules (`fork_sparse`), which is
what its density in the window after the fork is compared with.
-/

namespace PanZk.Zkvm.Samasika

set_option autoImplicit false

/-! ## Counting slots -/

theorem slotsIn_mono (w : Nat → Bool) (a : Nat) {b c : Nat} (h : b ≤ c) : slotsIn w a b ≤ slotsIn w a c := by
  induction c with
  | zero => rw [show b = 0 by omega]; exact Nat.le_refl _
  | succ c ih =>
    by_cases e : b = c + 1
    · rw [e]; exact Nat.le_refl _
    · rw [slotsIn_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem slotsIn_anti (w : Nat → Bool) {a a' : Nat} (h : a ≤ a') (b : Nat) : slotsIn w a' b ≤ slotsIn w a b := by
  induction b with
  | zero => rw [slotsIn_empty w (Nat.zero_le _)]; exact Nat.zero_le _
  | succ b ih =>
    rw [slotsIn_succ, slotsIn_succ]
    by_cases c : a' ≤ b ∧ w b = true
    · rw [ite_eq_left c, ite_eq_left ⟨Nat.le_trans h c.1, c.2⟩]; omega
    · rw [ite_eq_right c]; omega

theorem slotsIn_step {w : Nat → Bool} {a t : Nat} (h : a ≤ t) (hw : w t = true) : slotsIn w a (t + 1) = slotsIn w a t + 1 := by
  rw [slotsIn_succ, ite_eq_left ⟨h, hw⟩]

theorem slotsIn_succ_le (w : Nat → Bool) (a t : Nat) : slotsIn w a (t + 1) ≤ slotsIn w a t + 1 := by
  rw [slotsIn_succ]; split <;> omega

theorem isolated_won {delay : Nat} {w : Nat → Bool} {t : Nat} (h : isolated delay w t = true) : w t = true := by
  simp only [isolated, Bool.and_eq_true] at h; exact h.1

theorem isolated_of_lost {delay : Nat} {w : Nat → Bool} {t : Nat} (h : w t = false) : isolated delay w t = false := by
  simp [isolated, h]

/-- The slots won, as far as the shape of the chains depends on them: by some producer on the rules that is awake, by
some producer off the rules, by exactly one producer on the rules. -/
structure Wins where
  hon : Nat → Bool
  off : Nat → Bool
  sole : Nat → Bool
  sole_hon : ∀ t, sole t = true → hon t = true

/-- The slots that the producers `ps` win, by the integer threshold. -/
def winsOf (ps : List Producer) (total : Nat) : Wins where
  hon := won ps total true
  off := won ps total false
  sole t := decide ((ps.filter fun q => q.honest && wins (q.vrf t) q.stake total).length = 1)
  sole_hon t h := by
    have h1 : (ps.filter fun q => q.honest && wins (q.vrf t) q.stake total).length = 1 := of_decide_eq_true h
    obtain ⟨q, hq⟩ : ∃ q, q ∈ ps.filter fun q => q.honest && wins (q.vrf t) q.stake total :=
      List.exists_mem_of_length_pos (by omega)
    rw [List.mem_filter] at hq
    simp only [Bool.and_eq_true] at hq
    exact List.any_eq_true.mpr ⟨q, hq.1, by simp [hq.2.1, hq.2.2]⟩

/-! ## Chains -/

section
variable {β : Type} (slot : β → Nat)

/-- The slot of a chain's newest block; `0` for the genesis block alone. -/
def label : List β → Nat
  | [] => 0
  | b :: _ => slot b

/-- A chain's blocks in the slots `[a, b)`. -/
def inSpan (a b : Nat) (l : List β) : Nat := l.countP fun x => decide (a ≤ slot x) && decide (slot x < b)

/-- Every chain made up to slot `upto`, newest block first; the empty chain is the genesis block alone. -/
structure Tree (W : Wins) (delay upto : Nat) where
  chain : List β → Prop
  /-- The chain's newest block is by a producer on the rules. -/
  ruled : List β → Bool
  delay_pos : 0 < delay
  root : chain []
  tail : ∀ {b : β} {l : List β}, chain (b :: l) → chain l
  /-- A block is later than its parent. -/
  later : ∀ {b : β} {l : List β}, chain (b :: l) → label slot l < slot b
  ruled_chain : ∀ {l : List β}, ruled l = true → chain l
  ruled_nil : ruled [] = false
  ruled_before : ∀ {l : List β}, ruled l = true → label slot l < upto
  on_rules : ∀ {l : List β}, ruled l = true → W.hon (label slot l) = true
  off_rules : ∀ {b : β} {l : List β}, chain (b :: l) → ruled (b :: l) = false → W.off (slot b) = true
  /-- One producer on the rules makes one block in a slot. -/
  one : ∀ {l l' : List β}, ruled l = true → ruled l' = true → label slot l = label slot l' →
    W.sole (label slot l) = true → l = l'
  /-- A producer on the rules that wins a slot makes its block. -/
  made : ∀ t, 0 < t → t < upto → W.hon t = true → ∃ l, ruled l = true ∧ label slot l = t
  /-- A producer on the rules builds on a chain at least as long as every block on the rules `delay` slots old. -/
  heard : ∀ {l l' : List β}, ruled l = true → ruled l' = true → label slot l' + delay ≤ label slot l → l'.length < l.length

variable {slot} {W : Wins} {delay upto : Nat} (T : Tree slot W delay upto)

/-- A chain a party on the rules may hold at the beginning of slot `now`: of earlier blocks, and at least as long as
every block on the rules that is `delay` slots old. -/
def Tree.Viable (now : Nat) (l : List β) : Prop :=
  T.chain l ∧ label slot l < now ∧ ∀ l', T.ruled l' = true → label slot l' + delay ≤ now → l'.length ≤ l.length

/-- The genesis block, or a block on the rules. -/
def Tree.Base (l : List β) : Prop := l = [] ∨ T.ruled l = true

theorem Tree.chain_suffix : ∀ {l l' : List β}, T.chain l → l' <:+ l → T.chain l'
  | [], _, h, s => by rw [List.eq_nil_of_suffix_nil s]; exact h
  | _ :: l, _, h, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact h
    · exact Tree.chain_suffix (T.tail h) s

theorem Tree.label_suffix : ∀ {l l' : List β}, T.chain l → l' <:+ l → label slot l' ≤ label slot l
  | [], _, _, s => by rw [List.eq_nil_of_suffix_nil s]; exact Nat.le_refl _
  | b :: l, _, h, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Tree.label_suffix (T.tail h) s) (T.later h))

theorem Tree.le_label : ∀ {l : List β}, T.chain l → ∀ x ∈ l, slot x ≤ label slot l
  | b :: l, h, x, hx => by
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Tree.le_label (T.tail h) x hx) (T.later h))

theorem Tree.base_shorter {l l' : List β} (b : T.Base l') (r : T.ruled l = true) (h : label slot l' + delay ≤ label slot l) :
    l'.length < l.length := by
  rcases b with e | b
  · subst e
    cases l with
    | nil => rw [T.ruled_nil] at r; exact absurd r (by decide)
    | cons => exact Nat.succ_pos _
  · exact T.heard r b h

/-- **The chain on the rules grows by a block for every isolated slot won on the rules.** -/
theorem Tree.grows {l' : List β} (b : T.Base l') : ∀ n, label slot l' ≤ n → n < upto →
    ∃ l, T.Base l ∧ label slot l ≤ n ∧
      l'.length + slotsIn (isolated delay W.hon) (label slot l' + delay) (n + 1) ≤ l.length := by
  have hd := T.delay_pos
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h hu
    by_cases early : n < label slot l' + delay
    · exact ⟨l', b, h, by rw [slotsIn_empty _ (by omega)]; exact Nat.le_refl _⟩
    · obtain ⟨S, rfl⟩ : ∃ S, n = S + 1 := ⟨n - 1, by omega⟩
      by_cases iso : isolated delay W.hon (S + 1) = true
      · obtain ⟨l₁, r₁, e₁⟩ := T.made (S + 1) (Nat.succ_pos _) hu (isolated_won iso)
        obtain ⟨l₀, b₀, s₀, g₀⟩ := ih (S + 1 - delay) (by omega) (by omega) (by omega)
        have short := T.base_shorter b₀ r₁ (by omega)
        refine ⟨l₁, .inr r₁, Nat.le_of_eq e₁, ?_⟩
        rw [slotsIn_step (by omega) iso]
        simp only [isolated, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at iso
        have quiet : slotsIn (isolated delay W.hon) (label slot l' + delay) (S + 1) =
            slotsIn (isolated delay W.hon) (label slot l' + delay) (S + 1 - delay + 1) := by
          refine slotsIn_quiet (by omega) fun t h1 h2 => ?_
          have := (iso.2 (S + 1 - t) (by omega)).resolve_left (by omega)
          rw [show S + 1 - (S + 1 - t) = t by omega] at this
          exact isolated_of_lost this
        omega
      · obtain ⟨l₀, b₀, s₀, g₀⟩ := ih S (by omega) (by omega) (by omega)
        refine ⟨l₀, b₀, by omega, ?_⟩
        rw [slotsIn_succ, ite_eq_right fun x => iso x.2]
        exact g₀

/-- A chain is no longer than its last block on the rules and the slots won off the rules since. -/
theorem Tree.last_ruled : ∀ {v : List β}, T.chain v →
    ∃ u, T.Base u ∧ u <:+ v ∧ v.length ≤ u.length + slotsIn W.off (label slot u + 1) (label slot v + 1)
  | [], _ => ⟨[], .inl rfl, List.suffix_refl _, Nat.le_add_right _ _⟩
  | b :: l, h => by
    by_cases r : T.ruled (b :: l) = true
    · exact ⟨b :: l, .inr r, List.suffix_refl _, Nat.le_add_right _ _⟩
    · obtain ⟨u, bu, su, len⟩ := Tree.last_ruled (T.tail h)
      have h1 := T.label_suffix (T.tail h) su
      have h2 := T.later h
      have h3 := T.off_rules h (Bool.eq_false_iff.mpr r)
      refine ⟨u, bu, List.IsSuffix.trans su (List.suffix_cons b l), ?_⟩
      have m := slotsIn_mono W.off (label slot u + 1) (show label slot l + 1 ≤ slot b by omega)
      show l.length + 1 ≤ u.length + slotsIn W.off (label slot u + 1) (slot b + 1)
      rw [slotsIn_step (by omega) h3]
      omega

/-! ## Pivots -/

/-- **A pivot**: a slot with one winner on the rules, none other within `delay` slots, and the slots won off the rules
behind the isolated slots won on the rules over every stretch that ends at it, and never ahead of them over a stretch
that begins at it. -/
structure Pivot (W : Wins) (delay s : Nat) : Prop where
  late : delay ≤ s
  sole : W.sole s = true
  quiet : ∀ t, s < t + delay → t < s + delay → t ≠ s → W.hon t = false
  left : ∀ a, a + delay ≤ s → slotsIn W.off (a + 1) (s + 1) < slotsIn (isolated delay W.hon) (a + delay) (s + 1)
  right : ∀ b, s ≤ b → slotsIn W.off (s + 1) (b + 1) ≤ slotsIn (isolated delay W.hon) (s + delay) (b + 1 - delay)

/-- A pivot in every `k` slots in a row, from slot `a` to slot `b`. -/
def Pivots (W : Wins) (delay k a b : Nat) : Prop := ∀ u, a ≤ u → u + k ≤ b → ∃ s, u ≤ s ∧ s < u + k ∧ Pivot W delay s

variable {T}

theorem Pivot.pos {s : Nat} (p : Pivot W delay s) (hd : 0 < delay) : 0 < s := Nat.lt_of_lt_of_le hd p.late

/-- A slot on the rules other than the pivot is `delay` away from it. -/
theorem Pivot.apart {s t : Nat} (p : Pivot W delay s) (h : W.hon t = true) (ne : t ≠ s) : t + delay ≤ s ∨ s + delay ≤ t := by
  refine Classical.byContradiction fun c => ?_
  have := p.quiet t (by omega) (by omega) ne
  rw [h] at this; exact absurd this (by decide)

/-- The pivot is the one isolated slot of its last `delay`. -/
theorem Pivot.count {s : Nat} (p : Pivot W delay s) (hd : 0 < delay) (a : Nat) :
    slotsIn (isolated delay W.hon) a (s + 1) ≤ slotsIn (isolated delay W.hon) a (s + 1 - delay) + 1 := by
  have q : slotsIn (isolated delay W.hon) a s = slotsIn (isolated delay W.hon) a (s + 1 - delay) :=
    slotsIn_quiet (by omega) fun t h1 h2 => isolated_of_lost (p.quiet t (by omega) (by omega) (by omega))
  have := slotsIn_succ_le (isolated delay W.hon) a s
  omega

theorem Tree.pivot_block {s : Nat} (p : Pivot W delay s) (hs : s < upto) : ∃ P, T.ruled P = true ∧ label slot P = s :=
  T.made s (p.pos T.delay_pos) hs (W.sole_hon s p.sole)

section pivot
variable {s : Nat} (p : Pivot W delay s) (hs : s < upto) {P : List β} (hP : T.ruled P = true) (eP : label slot P = s)
include p hs hP eP

/-- **The pivot's block is deeper than every chain of blocks up to its slot.** -/
theorem Tree.pivot_deepest {v : List β} (hv : T.chain v) (lv : label slot v ≤ s) (ne : v ≠ P) : v.length < P.length := by
  have hd := T.delay_pos
  obtain ⟨u, bu, su, len⟩ := T.last_ruled hv
  have h1 := T.label_suffix hv su
  have far : label slot u + delay ≤ s ∨ u = P := by
    rcases bu with e | r
    · left; rw [e]; exact (Nat.zero_add _).symm ▸ p.late
    · by_cases e : label slot u = s
      · right; exact T.one r hP (e.trans eP.symm) (e ▸ p.sole)
      · rcases p.apart (T.on_rules r) e with h | h
        · exact .inl h
        · omega
  rcases far with far | e
  · obtain ⟨l₂, b₂, s₂, g₂⟩ := T.grows bu (s - delay) (by omega) (by omega)
    have short := T.base_shorter b₂ hP (by omega)
    have c := p.count hd (label slot u + delay)
    have l := p.left (label slot u) far
    have m := slotsIn_mono W.off (label slot u + 1) (show label slot v + 1 ≤ s + 1 by omega)
    rw [show s - delay + 1 = s + 1 - delay by omega] at g₂
    omega
  · subst e
    obtain ⟨w, rfl⟩ := su
    cases w with
    | nil => exact absurd rfl ne
    | cons x w =>
      have := T.later hv
      have := T.label_suffix (T.tail hv) (List.suffix_append w u)
      simp only [List.cons_append, label] at lv
      omega

/-- A chain that does not hold the pivot's block, and no block on the rules after it that does not, is shorter than the
pivot's chain and the slots won off the rules since. -/
theorem Tree.above_pivot : ∀ {t : List β}, T.chain t → ¬ P <:+ t →
    (∀ l, l <:+ t → T.ruled l = true → s < label slot l → P <:+ l) →
    t.length + 1 ≤ P.length + slotsIn W.off (s + 1) (label slot t + 1)
  | [], ht, no, _ => by
    have := T.pivot_deepest p hs hP eP ht (Nat.zero_le _) fun e => no (e ▸ List.suffix_refl _)
    exact Nat.le_trans this (Nat.le_add_right _ _)
  | b :: l, ht, no, all => by
    by_cases le : slot b ≤ s
    · have := T.pivot_deepest p hs hP eP ht le fun e => no (e ▸ List.suffix_refl _)
      exact Nat.le_trans this (Nat.le_add_right _ _)
    · have r : T.ruled (b :: l) = false := Bool.eq_false_iff.mpr fun r => no (all _ (List.suffix_refl _) r (by show s < slot b; omega))
      have h3 := T.off_rules ht r
      have h2 := T.later ht
      have ih := Tree.above_pivot (T.tail ht) (fun x => no (List.IsSuffix.trans x (List.suffix_cons b l)))
        fun l' x => all l' (List.IsSuffix.trans x (List.suffix_cons b l))
      have m := slotsIn_mono W.off (s + 1) (show label slot l + 1 ≤ slot b by omega)
      show l.length + 1 + 1 ≤ P.length + slotsIn W.off (s + 1) (slot b + 1)
      rw [slotsIn_step (by omega) h3]
      omega

/-- **Every later block on the rules is on the pivot's block.** -/
theorem Tree.ruled_through_pivot : ∀ c {l : List β}, T.ruled l = true → label slot l = c → s < c → P <:+ l := by
  have hd := T.delay_pos
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro l r e lt
    cases l with
    | nil => rw [T.ruled_nil] at r; exact absurd r (by decide)
    | cons b l₀ =>
      refine Classical.byContradiction fun no => ?_
      have hc := T.ruled_chain r
      have h2 := T.later hc
      have e' : slot b = c := e
      have above := T.above_pivot p hs hP eP (T.tail hc) (fun x => no (List.IsSuffix.trans x (List.suffix_cons b l₀)))
        fun l' x r' lt' => ih (label slot l') (by have := T.label_suffix (T.tail hc) x; omega) r' rfl lt'
      have far : s + delay ≤ c := by
        rcases p.apart (e ▸ T.on_rules r) (by omega) with h | h <;> omega
      have before := T.ruled_before r
      rw [e] at before
      obtain ⟨l₂, b₂, s₂, g₂⟩ := T.grows (.inr hP) (c - delay) (by omega) (by omega)
      have short := T.base_shorter b₂ r (by rw [e]; omega)
      have rt := p.right (c - 1) (by omega)
      rw [show c - 1 + 1 = c by omega] at rt
      have m1 := slotsIn_mono W.off (s + 1) (show label slot l₀ + 1 ≤ c by omega)
      have m2 := slotsIn_mono (isolated delay W.hon) (s + delay) (show c - delay ≤ c - delay + 1 by omega)
      rw [eP] at g₂
      simp only [List.length_cons] at short
      omega

/-- **The pivot's block is on every chain that is viable `delay` slots later.** -/
theorem Tree.viable_through_pivot {now : Nat} {t : List β} (hv : T.Viable now t) (hn : s + delay ≤ now) (hu : now ≤ upto) :
    P <:+ t := by
  have hd := T.delay_pos
  refine Classical.byContradiction fun no => ?_
  have above := T.above_pivot p hs hP eP hv.1 no fun l _ r lt => T.ruled_through_pivot p hs hP eP _ r rfl lt
  obtain ⟨l₂, b₂, s₂, g₂⟩ := T.grows (.inr hP) (now - delay) (by omega) (by omega)
  have long : l₂.length ≤ t.length := by
    rcases b₂ with e | r
    · rw [e]; exact Nat.zero_le _
    · exact hv.2.2 l₂ r (by omega)
  have rt := p.right (now - 1) (by omega)
  rw [show now - 1 + 1 = now by omega] at rt
  have m1 := slotsIn_mono W.off (s + 1) (show label slot t + 1 ≤ now by have := hv.2.1; omega)
  have m2 := slotsIn_mono (isolated delay W.hon) (s + delay) (show now - delay ≤ now - delay + 1 by omega)
  rw [eP] at g₂
  omega

end pivot

/-! ## What the pivots give -/

/-- A chain's blocks up to the slot of one of its blocks are that block's chain. -/
theorem Tree.upto_block {t P : List β} (ht : T.chain t) (hP : P <:+ t) :
    t.filter (fun x => decide (slot x ≤ label slot P)) = P := by
  obtain ⟨w, rfl⟩ := hP
  induction w with
  | nil => exact List.filter_eq_self.mpr fun x hx => decide_eq_true (T.le_label ht x hx)
  | cons x w ih =>
    have h1 := T.later ht
    have h2 := T.label_suffix (T.tail ht) (List.suffix_append w P)
    rw [List.cons_append, List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
    exact ih (T.tail ht)

theorem filter_slot_le {l l' : List β} {m s : Nat} (h : m ≤ s)
    (e : l.filter (fun x => decide (slot x ≤ s)) = l'.filter (fun x => decide (slot x ≤ s))) :
    l.filter (fun x => decide (slot x ≤ m)) = l'.filter (fun x => decide (slot x ≤ m)) := by
  have := congrArg (List.filter fun x => decide (slot x ≤ m)) e
  simp only [List.filter_filter] at this
  have c : (fun x : β => decide (slot x ≤ m) && decide (slot x ≤ s)) = fun x => decide (slot x ≤ m) := by
    funext x
    by_cases g : slot x ≤ m
    · simp [g, Nat.le_trans g h]
    · simp [g]
  rwa [c] at this

/-- **Common prefix.** Two chains that are viable `delay` slots after a pivot have the same blocks up to it. -/
theorem Tree.common_prefix {s n₁ n₂ : Nat} {t₁ t₂ : List β} (p : Pivot W delay s) (v₁ : T.Viable n₁ t₁)
    (v₂ : T.Viable n₂ t₂) (h₁ : s + delay ≤ n₁) (h₂ : s + delay ≤ n₂) (u₁ : n₁ ≤ upto) (u₂ : n₂ ≤ upto) :
    t₁.filter (fun x => decide (slot x ≤ s)) = t₂.filter (fun x => decide (slot x ≤ s)) := by
  have hs : s < upto := by have := T.delay_pos; omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p hs
  have a := T.upto_block v₁.1 (T.viable_through_pivot p hs hP eP v₁ h₁ u₁)
  have b := T.upto_block v₂.1 (T.viable_through_pivot p hs hP eP v₂ h₂ u₂)
  rw [eP] at a b
  rw [a, b]

/-- **Common prefix, with a pivot in every `k` slots.** A chain held at slot `n₁` and one held then or later have the
same blocks up to any slot `k + delay` before `n₁`. -/
theorem Tree.common_prefix_slots {k a m n₁ n₂ : Nat} {t₁ t₂ : List β} (ps : Pivots W delay k a upto)
    (v₁ : T.Viable n₁ t₁) (v₂ : T.Viable n₂ t₂) (am : a ≤ m) (h₁ : m + k + delay ≤ n₁) (le : n₁ ≤ n₂) (u₂ : n₂ ≤ upto) :
    t₁.filter (fun x => decide (slot x ≤ m)) = t₂.filter (fun x => decide (slot x ≤ m)) := by
  have := T.delay_pos
  obtain ⟨s, h1, h2, p⟩ := ps m am (by omega)
  exact filter_slot_le h1 (T.common_prefix p v₁ v₂ (by omega) (by omega) (by omega) u₂)

/-- **Existential chain quality.** A viable chain has the block on the rules of every pivot `delay` slots old. -/
theorem Tree.exists_ruled {s now : Nat} {t : List β} (p : Pivot W delay s) (v : T.Viable now t) (h : s + delay ≤ now)
    (u : now ≤ upto) : ∃ P, T.ruled P = true ∧ label slot P = s ∧ P <:+ t := by
  have hs : s < upto := by have := T.delay_pos; omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p hs
  exact ⟨P, hP, eP, T.viable_through_pivot p hs hP eP v h u⟩

theorem countP_split (l : List β) {a b : Nat} (h : a ≤ b) :
    l.countP (fun x => decide (slot x ≤ a)) + inSpan slot (a + 1) (b + 1) l = l.countP (fun x => decide (slot x ≤ b)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [inSpan, List.countP_cons, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    by_cases h1 : slot x ≤ a
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · by_cases h2 : slot x ≤ b
      · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h2]; omega
      · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right h2]; omega

/-- The blocks between two pivots, on their own chains. -/
theorem Tree.between_pivots {s₁ s₂ : Nat} (p₁ : Pivot W delay s₁) (p₂ : Pivot W delay s₂) (lt : s₁ < s₂) (hs : s₂ < upto)
    {P₁ P₂ : List β} (r₁ : T.ruled P₁ = true) (e₁ : label slot P₁ = s₁) (r₂ : T.ruled P₂ = true) (e₂ : label slot P₂ = s₂) :
    P₁ <:+ P₂ ∧ P₁.length + slotsIn (isolated delay W.hon) (s₁ + delay) (s₂ + 1) ≤ P₂.length := by
  have hd := T.delay_pos
  have su := T.ruled_through_pivot p₁ (by omega) r₁ e₁ s₂ r₂ e₂ lt
  refine ⟨su, ?_⟩
  have far : s₁ + delay ≤ s₂ := by
    rcases p₁.apart (W.sole_hon _ p₂.sole) (by omega) with h | h <;> omega
  obtain ⟨l₂, b₂, s₂', g₂⟩ := T.grows (.inr r₁) (s₂ - delay) (by omega) (by omega)
  have short := T.base_shorter b₂ r₂ (by omega)
  have c := p₂.count hd (s₁ + delay)
  rw [e₁, show s₂ - delay + 1 = s₂ + 1 - delay by omega] at g₂
  omega

/-- **Chain growth.** Between two pivots, a viable chain has a block for every isolated slot won on the rules. -/
theorem Tree.growth {s₁ s₂ now : Nat} {t : List β} (p₁ : Pivot W delay s₁) (p₂ : Pivot W delay s₂) (lt : s₁ < s₂)
    (v : T.Viable now t) (h : s₂ + delay ≤ now) (u : now ≤ upto) :
    slotsIn (isolated delay W.hon) (s₁ + delay) (s₂ + 1) ≤ inSpan slot (s₁ + 1) (s₂ + 1) t := by
  have hd := T.delay_pos
  obtain ⟨P₁, r₁, e₁⟩ := T.pivot_block p₁ (show s₁ < upto by omega)
  obtain ⟨P₂, r₂, e₂⟩ := T.pivot_block p₂ (show s₂ < upto by omega)
  have a := T.upto_block v.1 (T.viable_through_pivot p₁ (by omega) r₁ e₁ v (by omega) u)
  have b := T.upto_block v.1 (T.viable_through_pivot p₂ (by omega) r₂ e₂ v h u)
  have g := (T.between_pivots p₁ p₂ lt (by omega) r₁ e₁ r₂ e₂).2
  have c := countP_split (slot := slot) t (Nat.le_of_lt lt)
  rw [e₁] at a; rw [e₂] at b
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, a, b] at c
  omega

/-- A chain's blocks off the rules in the slots `[a, b)`. -/
def Tree.offIn (T : Tree slot W delay upto) (a b : Nat) : List β → Nat
  | [] => 0
  | x :: l => (if a ≤ slot x ∧ slot x < b ∧ T.ruled (x :: l) = false then 1 else 0) + T.offIn a b l

/-- And those on the rules. -/
def Tree.ruledIn (T : Tree slot W delay upto) (a b : Nat) : List β → Nat
  | [] => 0
  | x :: l => (if a ≤ slot x ∧ slot x < b ∧ T.ruled (x :: l) = true then 1 else 0) + T.ruledIn a b l

theorem Tree.inSpan_eq (a b : Nat) : ∀ l : List β, inSpan slot a b l = T.ruledIn a b l + T.offIn a b l
  | [] => rfl
  | x :: l => by
    have ih := Tree.inSpan_eq a b l
    simp only [inSpan, List.countP_cons, Bool.and_eq_true, decide_eq_true_eq, Tree.ruledIn, Tree.offIn] at ih ⊢
    by_cases h : a ≤ slot x ∧ slot x < b
    · by_cases r : T.ruled (x :: l) = true
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, r⟩, ite_eq_right (by simp [r])]; omega
      · rw [ite_eq_left h, ite_eq_right (fun c => r c.2.2), ite_eq_left ⟨h.1, h.2, Bool.eq_false_iff.mpr r⟩]; omega
    · rw [ite_eq_right h, ite_eq_right (fun c => h ⟨c.1, c.2.1⟩), ite_eq_right (fun c => h ⟨c.1, c.2.1⟩)]; omega

/-- A chain's blocks off the rules are in slots won off the rules, one a slot. -/
theorem Tree.offIn_le (a b : Nat) : ∀ {l : List β}, T.chain l →
    T.offIn a b l ≤ slotsIn W.off a (min b (label slot l + 1))
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have ih := Tree.offIn_le a b (T.tail h)
    have h2 := T.later h
    show (if a ≤ slot x ∧ slot x < b ∧ T.ruled (x :: l) = false then 1 else 0) + T.offIn a b l ≤
      slotsIn W.off a (min b (slot x + 1))
    by_cases c : a ≤ slot x ∧ slot x < b ∧ T.ruled (x :: l) = false
    · have m := slotsIn_mono W.off a (show min b (label slot l + 1) ≤ slot x by omega)
      rw [ite_eq_left c, show min b (slot x + 1) = slot x + 1 by omega, slotsIn_step c.1 (T.off_rules h c.2.2)]
      omega
    · have m := slotsIn_mono W.off a (show min b (label slot l + 1) ≤ min b (slot x + 1) by omega)
      rw [ite_eq_right c]; omega

/-- **Chain quality.** Of a viable chain's blocks between two pivots, those on the rules are at least the isolated slots
won on the rules less the slots won off the rules. -/
theorem Tree.quality {s₁ s₂ now : Nat} {t : List β} (p₁ : Pivot W delay s₁) (p₂ : Pivot W delay s₂) (lt : s₁ < s₂)
    (v : T.Viable now t) (h : s₂ + delay ≤ now) (u : now ≤ upto) :
    slotsIn (isolated delay W.hon) (s₁ + delay) (s₂ + 1) ≤
      T.ruledIn (s₁ + 1) (s₂ + 1) t + slotsIn W.off (s₁ + 1) (s₂ + 1) := by
  have g := T.growth p₁ p₂ lt v h u
  have o := T.offIn_le (s₁ + 1) (s₂ + 1) v.1
  have m := slotsIn_mono W.off (s₁ + 1) (Nat.min_le_left (s₂ + 1) (label slot t + 1))
  rw [T.inSpan_eq] at g
  omega

/-! ## A fork -/

/-- **No block on the rules on a fork after a pivot.** A chain that differs from a viable one in the blocks up to a
pivot has, after it, only blocks by producers off the rules. This is Lemma 4 of Ouroboros Samasika, with the pivot for
its `sl_fork + s_CG + Δ`. -/
theorem Tree.fork_off_rules {s now : Nat} {t u : List β} (p : Pivot W delay s) (v : T.Viable now t) (h : s + delay ≤ now)
    (hu : now ≤ upto) (cu : T.chain u)
    (parted : u.filter (fun x => decide (slot x ≤ s)) ≠ t.filter (fun x => decide (slot x ≤ s))) :
    ∀ l, l <:+ u → s < label slot l → T.ruled l = false := by
  have hs : s < upto := by have := T.delay_pos; omega
  obtain ⟨P, hP, eP⟩ := T.pivot_block p hs
  intro l su lt
  refine Bool.eq_false_iff.mpr fun r => parted ?_
  have a := T.upto_block cu (List.IsSuffix.trans (T.ruled_through_pivot p hs hP eP _ r rfl lt) su)
  have b := T.upto_block v.1 (T.viable_through_pivot p hs hP eP v h hu)
  rw [eP] at a b
  rw [a, b]

/-- A chain whose blocks from slot `a` on are all off the rules has no more of them in `[a, b)` than the slots won off
the rules there. -/
theorem Tree.sparse_of_off (a b : Nat) : ∀ {u : List β}, T.chain u →
    (∀ l, l <:+ u → a ≤ label slot l → T.ruled l = false) → inSpan slot a b u ≤ slotsIn W.off a b := by
  intro u cu off
  have e : T.ruledIn a b u = 0 := by
    induction u with
    | nil => rfl
    | cons x l ih =>
      have := ih (T.tail cu) fun l' s => off l' (List.IsSuffix.trans s (List.suffix_cons x l))
      show (if a ≤ slot x ∧ slot x < b ∧ T.ruled (x :: l) = true then 1 else 0) + T.ruledIn a b l = 0
      rw [this, ite_eq_right fun c => by
        have := off (x :: l) (List.suffix_refl _) c.1
        rw [c.2.2] at this; exact absurd this (by decide)]
  have o := T.offIn_le a b cu
  have m := slotsIn_mono W.off a (Nat.min_le_left b (label slot u + 1))
  rw [T.inSpan_eq, e]
  omega

/-- **A fork's blocks after a pivot are counted by the slots won off the rules.** -/
theorem Tree.fork_sparse {s now a b : Nat} {t u : List β} (p : Pivot W delay s) (v : T.Viable now t) (h : s + delay ≤ now)
    (hu : now ≤ upto) (cu : T.chain u)
    (parted : u.filter (fun x => decide (slot x ≤ s)) ≠ t.filter (fun x => decide (slot x ≤ s))) (sa : s < a) :
    inSpan slot a b u ≤ slotsIn W.off a b :=
  T.sparse_of_off a b cu fun l su le => T.fork_off_rules p v h hu cu parted l su (by omega)

end

/-! ## A run

Every slot is won by one producer on the rules and none off them, and a block arrives within the slot: one chain, and
every slot a pivot. The conditions above are of something. -/

namespace Quiet

def W : Wins := ⟨fun t => decide (0 < t), fun _ => false, fun t => decide (0 < t), fun _ h => h⟩

/-- The chain with a block in every slot up to `n`. -/
def upTo : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: upTo n

theorem label_upTo : ∀ n, label id (upTo n) = n
  | 0 => rfl
  | _ + 1 => rfl

theorem length_upTo : ∀ n, (upTo n).length = n
  | 0 => rfl
  | n + 1 => by rw [upTo, List.length_cons, length_upTo n]

def tree (N : Nat) : Tree (β := Nat) id W 1 (N + 1) where
  chain l := l = upTo l.length ∧ l.length ≤ N
  ruled l := decide (l ≠ [] ∧ l = upTo l.length ∧ l.length ≤ N)
  delay_pos := Nat.one_pos
  root := ⟨rfl, Nat.zero_le _⟩
  tail h := by
    obtain ⟨e, n⟩ := h
    rw [List.length_cons, upTo] at e
    exact ⟨(List.cons.inj e).2, by rw [List.length_cons] at n; omega⟩
  later h := by
    obtain ⟨e, _⟩ := h
    rw [List.length_cons, upTo] at e
    have := (List.cons.inj e).1
    have l2 := congrArg (label id) (List.cons.inj e).2
    rw [label_upTo] at l2
    show _ < id _
    simp only [id] at this ⊢
    omega
  ruled_chain h := (of_decide_eq_true h).2
  ruled_nil := decide_eq_false fun h => h.1 rfl
  ruled_before h := by
    obtain ⟨_, e, n⟩ := of_decide_eq_true h
    have := congrArg (label id) e
    rw [label_upTo] at this
    omega
  on_rules {l} h := by
    obtain ⟨ne, e, _⟩ := of_decide_eq_true h
    have := congrArg (label id) e
    rw [label_upTo] at this
    have : 0 < l.length := List.length_pos_iff.mpr ne
    exact decide_eq_true (by omega)
  off_rules {b l} h r := by
    have : decide (b :: l ≠ [] ∧ b :: l = upTo (b :: l).length ∧ (b :: l).length ≤ N) = true :=
      decide_eq_true ⟨List.cons_ne_nil _ _, h.1, h.2⟩
    exact absurd (this.symm.trans r) (by decide)
  one {l l'} h h' e _ := by
    obtain ⟨_, a, _⟩ := of_decide_eq_true h
    obtain ⟨_, b, _⟩ := of_decide_eq_true h'
    have a' := congrArg (label id) a
    have b' := congrArg (label id) b
    rw [label_upTo] at a' b'
    rw [a, b, show l.length = l'.length by omega]
  made t pos lt _ := by
    refine ⟨upTo t, decide_eq_true ⟨?_, by rw [length_upTo], by rw [length_upTo]; omega⟩, label_upTo t⟩
    intro e
    have := congrArg List.length e
    rw [length_upTo] at this
    exact absurd this (by simp; omega)
  heard {l l'} h h' le := by
    obtain ⟨_, a, _⟩ := of_decide_eq_true h
    obtain ⟨_, b, _⟩ := of_decide_eq_true h'
    have a' := congrArg (label id) a
    have b' := congrArg (label id) b
    rw [label_upTo] at a' b'
    omega

theorem none_off (a b : Nat) : slotsIn W.off a b = 0 := by
  simp [slotsIn, W]

/-- Every slot is a pivot. -/
theorem pivot {s : Nat} (h : 0 < s) : Pivot W 1 s where
  late := h
  sole := decide_eq_true h
  quiet t h1 h2 ne := absurd (show t = s by omega) ne
  left a le := by
    have iso : isolated 1 W.hon s = true := by simp [isolated, W, h]
    rw [none_off, slotsIn_step le iso]
    exact Nat.succ_pos _
  right b _ := by rw [none_off]; exact Nat.zero_le _

theorem pivots (N : Nat) : Pivots W 1 1 1 N := fun u h _ => ⟨u, Nat.le_refl _, Nat.lt_succ_self _, pivot h⟩

end Quiet

#assert_std_axioms Quiet.pivot Tree.grows Tree.pivot_deepest Tree.ruled_through_pivot Tree.viable_through_pivot Tree.common_prefix
  Tree.common_prefix_slots Tree.exists_ruled Tree.growth Tree.quality Tree.fork_off_rules Tree.fork_sparse

end PanZk.Zkvm.Samasika
