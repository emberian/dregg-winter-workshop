-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Program

/-!
# An agent's digests, opened

`AgentIn H Q s`: the blocks that the commitment of `s` is made of were asked, down to its letters, payments and rules. Two agents with one commitment then have the same blocks, or two blocks have one digest
(`Broken`). `Fits` bounds an agent's numbers, so that the words in its blocks are those numbers. Every move keeps both (`Sound.lean`).
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The blocks that were asked -/

section
variable (H : Comp) (Q : Asked)

def WordsIn (ws : List Nat) : Prop := ChainIn H Q Dg.zero (ws.map (numD · 0 0 0))

structure LetterIn (l : Letter) : Prop where
  words : WordsIn H Q l.words
  whole : ChainIn H Q Dg.zero (l.blocks H)

structure LettersIn (ls : List Letter) : Prop where
  each : ∀ l ∈ ls, LetterIn H Q l
  whole : ChainIn H Q Dg.zero (ls.map (Letter.dg H))

structure DueIn (d : Due) : Prop where
  words : ∀ ws, d.way = .letter ws → WordsIn H Q ws
  whole : ChainIn H Q Dg.zero (d.blocks H)

structure DuesIn (ds : List Due) : Prop where
  each : ∀ d ∈ ds, DueIn H Q d
  whole : ChainIn H Q Dg.zero (ds.map (Due.dg H))

/-- The blocks of `pairD a b`. -/
def PairIn (a b : Dg) : Prop := ¬(a = Dg.zero ∧ b = Dg.zero) → Q a b

def AmountsIn (l : List (Asset × Nat)) : Prop := ChainIn H Q Dg.zero (l.map fun x => numD x.1.toNat x.2 0 0)

structure CutIn (c : Cut) : Prop where
  letters : LettersIn H Q c.letters
  spent : AmountsIn H Q c.assetSpent
  budgets : AmountsIn H Q c.assetBudgets
  assets : PairIn Q (amountsD H c.assetSpent) (amountsD H c.assetBudgets)
  whole : ChainIn H Q Dg.zero (c.blocks H)

structure DoesIn (d : Does) : Prop where
  words : ∀ to ws n, d = .write to ws n → WordsIn H Q ws
  whole : ChainIn H Q Dg.zero (d.blocks H)

structure RuleIn (r : Rule) : Prop where
  each : ∀ d ∈ r.does, DoesIn H Q d
  does : ChainIn H Q Dg.zero (r.does.map (Does.dg H))
  whole : ChainIn H Q Dg.zero [r.head, doesD H r.does]

def MindIn : Mind Reflex → Prop
  | .reflex r => (∀ x ∈ r, RuleIn H Q x) ∧ ChainIn H Q Dg.zero (reflexTag :: r.map (Rule.dg H))
  | .vk d => ChainIn H Q Dg.zero [tagD 2 0 0, nar d, hi d]

def NextIn : Option (Digest × Nat) → Prop
  | none => True
  | some (d, n) => Q (nar d) (hiN d n)

structure AssetsIn (vs : List AssetVault) (ds : List AssetDue) : Prop where
  vaults : ChainIn H Q Dg.zero (vs.map fun v => numD v.asset.toNat v.treasury v.spent 0)
  dues : ChainIn H Q Dg.zero (ds.map fun d => chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas])
  pair : PairIn Q (chain H (vs.map fun v => numD v.asset.toNat v.treasury v.spent 0))
    (chain H (ds.map fun d => chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas]))

/-- The blocks of an agent's ten digests. -/
structure PartsIn (s : Agent Reflex) : Prop where
  mind : MindIn H Q s.mind
  memory : WordsIn H Q s.memory
  inbox : LettersIn H Q s.inbox
  cut : ∀ c, s.cut = some c → CutIn H Q c
  dues : DuesIn H Q s.dues
  next : NextIn Q s.next
  assets : AssetsIn H Q s.assetVaults s.assetDues

structure AgentIn (s : Agent Reflex) : Prop extends PartsIn H Q s where
  whole : ChainIn H Q Dg.zero (agentTag :: s.blocks H)

structure TermsIn (T : Terms) : Prop where
  roots : ChainIn H Q Dg.zero (T.roots.map nar)
  caps : ChainIn H Q Dg.zero (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0)
  soon : ChainIn H Q Dg.zero (T.soonVks.map fun d => H (nar d) (hi d))
  whole : ChainIn H Q Dg.zero (termsTag :: T.blocks H)

end

/-! ## Numbers that a word holds -/

/-- Numbers of a word are below it. -/
notation "word64" => (18446744073709551616 : Nat)

structure FitsLetter (l : Letter) : Prop where
  fee : l.fee < lim
  words : ∀ w ∈ l.words, w < word64

structure FitsCut (c : Cut) : Prop where
  slot : c.slot < lim
  reward : c.reward < lim
  /-- An episode is about something. -/
  some_ : c.letters ≠ [] ∨ c.woke = true
  letters : ∀ l ∈ c.letters, FitsLetter l

structure FitsDue (d : Due) : Prop where
  lamports : d.lamports < lim
  last : d.last < word64

def _root_.PanZk.Zkvm.SolanaSquared.Sovereign.Amount.Fits (n : Amount) : Prop := n.num < word64

def _root_.PanZk.Zkvm.SolanaSquared.Sovereign.Does.Fits : Does → Prop
  | .pay _ n | .send _ n | .write _ _ n | .ask _ n => n.Fits
  | .wake k => k < word64
  | _ => True

structure FitsRule (r : Rule) : Prop where
  tag : ∀ t, r.tag = some t → t < word64
  odds : r.odds < word64
  times : r.times < word64
  does : ∀ d ∈ r.does, Does.Fits d

structure FitsTerms (T : Terms) : Prop where
  least : T.least < lim
  reserve : T.reserve < lim
  cap : T.epochCap < lim
  epoch : T.epochSlots < word64
  bounty : T.bounty < lim
  room : T.room < 2 ^ 32
  words : T.words < 2 ^ 32
  lapse : T.lapse ≤ 2 ^ 32
  delay : T.delay ≤ 2 ^ 32
  depth : 1 ≤ T.depth ∧ T.depth ≤ 32

structure Fits (T : Terms) (s : Agent Reflex) : Prop where
  treasury : s.treasury < lim
  epoch : s.epoch < word64
  episode : s.episode < lim
  fees : fees s.inbox < lim
  wake : ∀ n, s.wakeAt = some n → n < word64
  memory : ∀ m ∈ s.memory, m < word64
  short : s.memory.length ≤ T.words
  inbox : ∀ l ∈ s.inbox, FitsLetter l
  cut : ∀ c, s.cut = some c → FitsCut c
  dues : ∀ d ∈ s.dues, FitsDue d
  mind : ∀ r, s.mind = .reflex r → ∀ x ∈ r, FitsRule x

/-! ## What the blocks say -/

variable {H : Comp} {Q : Asked}

theorem numD_a {a b c d : Nat} (h : a < word64) : (numD a b c d).a.toNat = a := w64_toNat h
theorem numD_b {a b c d : Nat} (h : b < word64) : (numD a b c d).b.toNat = b := w64_toNat h
theorem numD_c {a b c d : Nat} (h : c < word64) : (numD a b c d).c.toNat = c := w64_toNat h
theorem numD_d {a b c d : Nat} (h : d < word64) : (numD a b c d).d.toNat = d := w64_toNat h

theorem w64_inj {a b : Nat} (ha : a < word64) (hb : b < word64) (h : w64 a = w64 b) : a = b := by rw [← w64_toNat ha, h, w64_toNat hb]

theorem w64_of_toNat (x : Word) : w64 x.toNat = x := by simp [w64]

theorem w64_add (a b : Nat) : w64 a + w64 b = w64 (a + b) := (BitVec.ofNat_add ..).symm

theorem w64_sub {a b : Nat} (h : b ≤ a) (ha : a < word64) : w64 a - w64 b = w64 (a - b) := by
  have e : b < word64 := Nat.lt_of_le_of_lt h ha
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, w64_toNat e, w64_toNat ha]; exact h), w64_toNat ha, w64_toNat e, w64_toNat (by omega)]

theorem w64_eq_zero {a : Nat} (h : a < word64) : w64 a = 0#64 ↔ a = 0 :=
  ⟨fun e => w64_inj h (by decide) e, fun e => by rw [e]; rfl⟩

theorem lim_lt : lim < word64 := by decide
theorem lt_word {a : Nat} (h : a < lim) : a < word64 := Nat.lt_trans h lim_lt

theorem fee_le {ls : List Letter} {l : Letter} (h : l ∈ ls) : l.fee ≤ fees ls := by
  induction ls with
  | nil => cases h
  | cons x ls ih =>
    simp only [fees, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem hi_wide (x : Dg) : hi (wide x) = Dg.zero := by
  have z : ∀ i, 256 ≤ i → (wide x).getLsbD i = false := wide_low x
  unfold hi Dg.zero
  congr 1 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] <;> rw [z _ (by omega)] <;> simp

/-- A key whose blocks are those of four words is these four words. -/
theorem wide_nar {k : Digest} (h : hi k = Dg.zero) : wide (nar k) = k := by
  simp only [hi, Dg.zero, Dg.mk.injEq, and_true] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have g₁ := congrArg (·.getLsbD (i - 256)) h₁
  have g₂ := congrArg (·.getLsbD (i - 320)) h₂
  have g₃ := congrArg (·.getLsbD (i - 384)) h₃
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at g₁ g₂ g₃
  simp only [wide, nar, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases a : i < 64
  · simp [a]
  by_cases b : i < 128
  · simp [a, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  by_cases c : i < 192
  · simp [a, show ¬ i - 64 < 64 by omega, show i - 64 - 64 < 64 by omega, show 128 + (i - 64 - 64) = i by omega]
  by_cases d : i < 256
  · simp [a, show ¬ i - 64 < 64 by omega, show ¬ i - 64 - 64 < 64 by omega, show i - 64 - 64 - 64 < 64 by omega, show 192 + (i - 64 - 64 - 64) = i by omega]
  have r : k.getLsbD i = false := by
    by_cases e : i < 320
    · simpa [show i - 256 < 64 by omega, show 256 + (i - 256) = i by omega] using g₁
    by_cases f : i < 384
    · simpa [show i - 320 < 64 by omega, show 320 + (i - 320) = i by omega] using g₂
    · simpa [show i - 384 < 64 by omega, show i - 384 < 16 by omega, show 384 + (i - 384) = i by omega] using g₃
  simp [a, show ¬ i - 64 < 64 by omega, show ¬ i - 64 - 64 < 64 by omega, show ¬ i - 64 - 64 - 64 < 64 by omega, r]

theorem pairD_zero (nb : ¬ Book.Broken H Q) {a b : Dg} (q : PairIn Q a b) (h : pairD H a b = Dg.zero) : a = Dg.zero ∧ b = Dg.zero := by
  unfold pairD at h
  split at h
  · assumption
  · rename_i n; exact absurd h (block_ne_zero nb (q n))

/-- Only an empty list's chain is zero. -/
theorem nil_of_chain (nb : ¬ Book.Broken H Q) {l : List Dg} (q : ChainIn H Q Dg.zero l) (h : chain H l = Dg.zero) : l = [] :=
  Classical.byContradiction fun ne => chain_ne_zero nb q ne h

/-- An agent of lamports alone: no other asset, and no payment of one. -/
theorem no_assets (nb : ¬ Book.Broken H Q) {vs : List AssetVault} {ds : List AssetDue} (q : AssetsIn H Q vs ds) (h : assetsD H vs ds = Dg.zero) : vs = [] ∧ ds = [] := by
  obtain ⟨a, b⟩ := pairD_zero nb q.pair h
  exact ⟨List.map_eq_nil_iff.1 (nil_of_chain nb q.vaults a), List.map_eq_nil_iff.1 (nil_of_chain nb q.dues b)⟩

theorem no_amounts (nb : ¬ Book.Broken H Q) {c : Cut} (q : CutIn H Q c) (h : pairD H (amountsD H c.assetSpent) (amountsD H c.assetBudgets) = Dg.zero) : c.assetSpent = [] ∧ c.assetBudgets = [] := by
  obtain ⟨a, b⟩ := pairD_zero nb q.assets h
  exact ⟨List.map_eq_nil_iff.1 (nil_of_chain nb q.spent a), List.map_eq_nil_iff.1 (nil_of_chain nb q.budgets b)⟩

/-- Terms that name lamports alone, and no key of a promise. -/
structure Plain (T : Terms) : Prop where
  caps : T.assetCaps = []
  soon : T.soonVks = []

theorem plain_of (nb : ¬ Book.Broken H Q) {T : Terms} (q : TermsIn H Q T) (h₄ : chain H (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0) = Dg.zero)
    (h₅ : chain H (T.soonVks.map fun d => H (nar d) (hi d)) = Dg.zero) : Plain T :=
  ⟨List.map_eq_nil_iff.1 (nil_of_chain nb q.caps h₄), List.map_eq_nil_iff.1 (nil_of_chain nb q.soon h₅)⟩

#assert_std_axioms w64_sub fee_le hi_wide wide_nar pairD_zero nil_of_chain no_assets no_amounts plain_of

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
