import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ZkLeanHashOf`: the hashes the book computes for an expression

`exprHash H env e` hashes a summary word whose bit 10 says whether `e` is a closed constructor
normal form *in `env`*. The expression regions do not compute that word: `R_6` lets a row leave the
bit clear on a constructor constant (it must be authenticated only when set), and leaves bits
`11..15` to the prover. So one expression can have several hashes in the table, and none of the
region theorems can conclude `h = exprHash H env e`.

`HashOf H Q e h` is what they do conclude: `h` is the root of the hash tree of `e` over summary
words that carry the right tag, and every block of the tree is in `Q`. The canonical hash is one of
them (`hashOf_exprHash`), and where `H` is injective on `Q` a hash still determines the expression
(`HashOf.inj`), which is all that comparing two hashes is used for.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-- `h` is the hash of an expression node with the 32-bit summary word `w` (of tag `t`) and payload `w2..w7`,
and `Q` holds of its block. -/
def ExprNode (H : Sponge64) (Q : Block64 → Prop) (t : Nat) (w w2 w3 w4 w5 w6 w7 : BitVec 64) (h : Hash256) : Prop :=
  (w.toNat % 256 = t ∧ w.toNat < 2 ^ 32) ∧ Q (domExprNode, w, w2, w3, w4, w5, w6, w7) ∧ h = H (domExprNode, w, w2, w3, w4, w5, w6, w7)

/-- `u` hashes to `h` with all blocks in `Q`. -/
def LvlHashed (H : Sponge64) (Q : Block64 → Prop) (u : Level) (h : Hash256) : Prop :=
  h = lvlHash H u ∧ (∀ x ∈ lvlHashBlocks H u, Q x) ∧ levelBounded64 u

def LvlsHashed (H : Sponge64) (Q : Block64 → Prop) (us : List Level) (h : Hash256) : Prop :=
  h = lvlListHash H us ∧ (∀ x ∈ lvlListHashBlocks H us, Q x) ∧ ∀ u ∈ us, levelBounded64 u

/-- `h` is a hash of `e`: see the module header. -/
def HashOf (H : Sponge64) (Q : Block64 → Prop) : Expr → Hash256 → Prop
  | .bvar i, h => i < 2 ^ 64 ∧ ∃ w, ExprNode H Q 0 w (BitVec.ofNat 64 i) 0#64 0#64 0#64 0#64 0#64 h
  | .fvar x, h => x < 2 ^ 64 ∧ ∃ w, ExprNode H Q 1 w (BitVec.ofNat 64 x) 0#64 0#64 0#64 0#64 0#64 h
  | .sort u, h => ∃ w hu, LvlHashed H Q u hu ∧ ExprNode H Q 2 w hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 0#64 0#64 h
  | .const c us, h => c < 2 ^ 64 ∧ ∃ w n hus, LvlsHashed H Q us hus ∧
      ExprNode H Q 3 w (BitVec.ofNat 64 c) n hus.1 hus.2.1 hus.2.2.1 hus.2.2.2 h
  | .app f a, h => ∃ w hf ha, HashOf H Q f hf ∧ HashOf H Q a ha ∧ Q (hashPairBlock hf ha) ∧
      ExprNode H Q 4 w (hashPair H hf ha).1 (hashPair H hf ha).2.1 (hashPair H hf ha).2.2.1 (hashPair H hf ha).2.2.2 0#64 0#64 h
  | .lam t b, h => ∃ w hf ha, HashOf H Q t hf ∧ HashOf H Q b ha ∧ Q (hashPairBlock hf ha) ∧
      ExprNode H Q 5 w (hashPair H hf ha).1 (hashPair H hf ha).2.1 (hashPair H hf ha).2.2.1 (hashPair H hf ha).2.2.2 0#64 0#64 h
  | .forallE t b, h => ∃ w hf ha, HashOf H Q t hf ∧ HashOf H Q b ha ∧ Q (hashPairBlock hf ha) ∧
      ExprNode H Q 6 w (hashPair H hf ha).1 (hashPair H hf ha).2.1 (hashPair H hf ha).2.2.1 (hashPair H hf ha).2.2.2 0#64 0#64 h
  | .letE t v b, h => ∃ w ht hv hb, HashOf H Q t ht ∧ HashOf H Q v hv ∧ HashOf H Q b hb ∧
      Q (hashPairBlock ht hv) ∧ Q (hashPairBlock (hashPair H ht hv) hb) ∧
      ExprNode H Q 7 w (hashPair H (hashPair H ht hv) hb).1 (hashPair H (hashPair H ht hv) hb).2.1
        (hashPair H (hashPair H ht hv) hb).2.2.1 (hashPair H (hashPair H ht hv) hb).2.2.2 0#64 0#64 h
  | .lit (.natVal n), h => n < 2 ^ 64 ∧ ∃ w, ExprNode H Q 8 w (BitVec.ofNat 64 n) 0#64 0#64 0#64 0#64 0#64 h
  | .proj s i e, h => s < 2 ^ 64 ∧ i < 2 ^ 64 ∧ ∃ w hx, HashOf H Q e hx ∧
      ExprNode H Q 9 w (BitVec.ofNat 64 s) (BitVec.ofNat 64 i) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 h

/-- Every hash of `e` is the hash of a node block with `e`'s tag. -/
theorem HashOf.node {H : Sponge64} {Q : Block64 → Prop} {e : Expr} {h : Hash256} (he : HashOf H Q e h) :
    ∃ w w2 w3 w4 w5 w6 w7, ExprNode H Q (exprTag e) w w2 w3 w4 w5 w6 w7 h := by
  cases e with
  | bvar i => obtain ⟨_, w, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | fvar i => obtain ⟨_, w, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | sort u => obtain ⟨w, hu, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | const c us => obtain ⟨_, w, n, hus, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | app f a => obtain ⟨w, _, _, _, _, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | lam f a => obtain ⟨w, _, _, _, _, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | forallE f a => obtain ⟨w, _, _, _, _, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | letE t v b => obtain ⟨w, _, _, _, _, _, _, _, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | lit l => cases l; obtain ⟨_, w, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩
  | proj s i e => obtain ⟨_, _, w, _, _, hn⟩ := he; exact ⟨_, _, _, _, _, _, _, hn⟩

theorem ExprNode.inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {t t' : Nat} {h : Hash256}
    {w w2 w3 w4 w5 w6 w7 w' w2' w3' w4' w5' w6' w7' : BitVec 64}
    (h1 : ExprNode H Q t w w2 w3 w4 w5 w6 w7 h) (h2 : ExprNode H Q t' w' w2' w3' w4' w5' w6' w7' h) :
    t = t' ∧ w2 = w2' ∧ w3 = w3' ∧ w4 = w4' ∧ w5 = w5' ∧ w6 = w6' ∧ w7 = w7' := by
  obtain ⟨ht, hq, he⟩ := h1
  obtain ⟨ht', hq', he'⟩ := h2
  obtain ⟨_, a1, a2, a3, a4, a5, a6, a7⟩ := block64_eq (hH _ _ hq hq' (he.symm.trans he'))
  dsimp only at a1 a2 a3 a4 a5 a6 a7
  exact ⟨by rw [← ht.1, ← ht'.1, a1], a2, a3, a4, a5, a6, a7⟩

theorem HashOf.tag_eq {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {e e' : Expr} {h : Hash256}
    (h1 : HashOf H Q e h) (h2 : HashOf H Q e' h) : exprTag e = exprTag e' := by
  obtain ⟨_, _, _, _, _, _, _, n1⟩ := h1.node
  obtain ⟨_, _, _, _, _, _, _, n2⟩ := h2.node
  exact (n1.inj hH n2).1

theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **Where `H` is injective on `Q`, a hash determines its expression.** -/
theorem HashOf.inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ {e e' : Expr} {h : Hash256}, HashOf H Q e h → HashOf H Q e' h → e = e' := by
  intro e
  -- two nodes of a binary constructor
  have pair : ∀ {f f' a a' : Expr} {hf hf' ha ha' : Hash256},
      (∀ {e' h}, HashOf H Q f h → HashOf H Q e' h → f = e') → (∀ {e' h}, HashOf H Q a h → HashOf H Q e' h → a = e') →
      HashOf H Q f hf → HashOf H Q a ha → HashOf H Q f' hf' → HashOf H Q a' ha' →
      Q (hashPairBlock hf ha) → Q (hashPairBlock hf' ha') → hashPair H hf ha = hashPair H hf' ha' →
      f = f' ∧ a = a' := by
    intro f f' a a' hf hf' ha ha' i1 i2 h1 h2 h1' h2' q q' heq
    obtain ⟨rfl, rfl⟩ := hH.hashPair_inj q q' heq
    exact ⟨i1 h1 h1', i2 h2 h2'⟩
  induction e with
  | bvar i =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨b1, w1, n1⟩ := h1; obtain ⟨b2, w2, n2⟩ := h2
    rw [ofNat64_inj b1 b2 (n1.inj hH n2).2.1]
  | fvar i =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨b1, w1, n1⟩ := h1; obtain ⟨b2, w2, n2⟩ := h2
    rw [ofNat64_inj b1 b2 (n1.inj hH n2).2.1]
  | sort u =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨w1, hu, ⟨a1, a2, a3⟩, n1⟩ := h1; obtain ⟨w2, hu', ⟨b1, b2, b3⟩, n2⟩ := h2
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n1.inj hH n2
    have := hash256_of_words c0 c1 c2 c3
    rw [lvlHash_inj_on hH a2 b2 a3 b3 (a1.symm.trans (this.trans b1))]
  | const c us =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨e1, w1, n, hu, ⟨a1, a2, a3⟩, n1⟩ := h1; obtain ⟨e2, w2, n', hu', ⟨b1, b2, b3⟩, n2⟩ := h2
    obtain ⟨_, cc, _, c0, c1, c2, c3⟩ := n1.inj hH n2
    have := hash256_of_words c0 c1 c2 c3
    rw [ofNat64_inj e1 e2 cc, lvlListHash_inj_on hH a2 b2 a3 b3 (a1.symm.trans (this.trans b1))]
  | app f a i1 i2 =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨w1, hf, ha, f1, a1, q1, n1⟩ := h1; obtain ⟨w2, hf', ha', f2, a2, q2, n2⟩ := h2
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n1.inj hH n2
    obtain ⟨rfl, rfl⟩ := pair i1 i2 f1 a1 f2 a2 q1 q2 (hash256_of_words c0 c1 c2 c3)
    rfl
  | lam f a i1 i2 =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨w1, hf, ha, f1, a1, q1, n1⟩ := h1; obtain ⟨w2, hf', ha', f2, a2, q2, n2⟩ := h2
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n1.inj hH n2
    obtain ⟨rfl, rfl⟩ := pair i1 i2 f1 a1 f2 a2 q1 q2 (hash256_of_words c0 c1 c2 c3)
    rfl
  | forallE f a i1 i2 =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨w1, hf, ha, f1, a1, q1, n1⟩ := h1; obtain ⟨w2, hf', ha', f2, a2, q2, n2⟩ := h2
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n1.inj hH n2
    obtain ⟨rfl, rfl⟩ := pair i1 i2 f1 a1 f2 a2 q1 q2 (hash256_of_words c0 c1 c2 c3)
    rfl
  | letE t v b i1 i2 i3 =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨w1, h1t, h1v, h1b, t1, v1, b1, q1, q1', n1⟩ := h1
    obtain ⟨w2, h2t, h2v, h2b, t2, v2, b2, q2, q2', n2⟩ := h2
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n1.inj hH n2
    obtain ⟨htv, rfl⟩ := hH.hashPair_inj q1' q2' (hash256_of_words c0 c1 c2 c3)
    obtain ⟨rfl, rfl⟩ := pair i1 i2 t1 v1 t2 v2 q1 q2 htv
    rw [i3 b1 b2]
  | lit l =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    rename_i l'
    cases l; cases l'
    obtain ⟨b1, w1, n1⟩ := h1; obtain ⟨b2, w2, n2⟩ := h2
    rw [ofNat64_inj b1 b2 (n1.inj hH n2).2.1]
  | proj s i x ih =>
    intro e' h h1 h2
    have ht := h1.tag_eq hH h2
    cases e' <;> try (simp [exprTag] at ht; done)
    obtain ⟨s1, i1, w1, hx, x1, n1⟩ := h1; obtain ⟨s2, i2, w2, hx', x2, n2⟩ := h2
    obtain ⟨_, cs, ci, c0, c1, c2, c3⟩ := n1.inj hH n2
    obtain rfl := hash256_of_words c0 c1 c2 c3
    rw [ofNat64_inj s1 s2 cs, ofNat64_inj i1 i2 ci, ih x1 x2]

theorem exprSummaryWord_lt (env : Env) (e : Expr) : (exprSummaryWord env e).toNat < 2 ^ 32 := by
  have ht : exprTag e < 256 := by cases e <;> simp [exprTag]
  simp only [exprSummaryWord, BitVec.toNat_ofNat]
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
  have := Nat.mod_lt e.bvarRange (show 0 < 65536 by decide)
  split <;> split <;> split <;> omega

theorem exprSummaryWord_ok (env : Env) (e : Expr) :
    (exprSummaryWord env e).toNat % 256 = exprTag e ∧ (exprSummaryWord env e).toNat < 2 ^ 32 :=
  ⟨exprSummaryWord_tag_mod env e, exprSummaryWord_lt env e⟩

/-- **The canonical hash is a hash.** -/
theorem hashOf_exprHash (H : Sponge64) (Q : Block64 → Prop) (env : Env) : ∀ e : Expr,
    exprBounded64 e → (∀ x ∈ exprHashBlocks H env e, Q x) → HashOf H Q e (exprHash H env e)
  | .bvar i, hb, hq => ⟨hb, _, exprSummaryWord_ok env (.bvar i), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .fvar i, hb, hq => ⟨hb, _, exprSummaryWord_ok env (.fvar i), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .sort u, hb, hq => ⟨_, lvlHash H u, ⟨rfl, fun x hx => hq x (by simp [exprHashBlocks, hx]), hb⟩,
      exprSummaryWord_ok env (.sort u), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .const c us, hb, hq => ⟨hb.1, _, _, lvlListHash H us, ⟨rfl, fun x hx => hq x (by simp [exprHashBlocks, hx]), hb.2⟩,
      exprSummaryWord_ok env (.const c us), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .app f a, hb, hq => ⟨_, _, _, hashOf_exprHash H Q env f hb.1 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hashOf_exprHash H Q env a hb.2 (fun x hx => hq x (by simp [exprHashBlocks, hx])), hq _ (by simp [exprHashBlocks]),
      exprSummaryWord_ok env (.app f a), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .lam f a, hb, hq => ⟨_, _, _, hashOf_exprHash H Q env f hb.1 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hashOf_exprHash H Q env a hb.2 (fun x hx => hq x (by simp [exprHashBlocks, hx])), hq _ (by simp [exprHashBlocks]),
      exprSummaryWord_ok env (.lam f a), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .forallE f a, hb, hq => ⟨_, _, _, hashOf_exprHash H Q env f hb.1 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hashOf_exprHash H Q env a hb.2 (fun x hx => hq x (by simp [exprHashBlocks, hx])), hq _ (by simp [exprHashBlocks]),
      exprSummaryWord_ok env (.forallE f a), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .letE t v b, hb, hq => ⟨_, _, _, _, hashOf_exprHash H Q env t hb.1 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hashOf_exprHash H Q env v hb.2.1 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hashOf_exprHash H Q env b hb.2.2 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      hq _ (by simp [exprHashBlocks]), hq _ (by simp [exprHashBlocks]),
      exprSummaryWord_ok env (.letE t v b), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .lit (.natVal n), hb, hq => ⟨hb, _, exprSummaryWord_ok env (.lit (.natVal n)), hq _ (by simp [exprHashBlocks]), rfl⟩
  | .proj s i e, hb, hq => ⟨hb.1, hb.2.1, _, _,
      hashOf_exprHash H Q env e hb.2.2 (fun x hx => hq x (by simp [exprHashBlocks, hx])),
      exprSummaryWord_ok env (.proj s i e), hq _ (by simp [exprHashBlocks]), rfl⟩

/-- A table hash that equals the canonical hash of `e'` is a hash of `e'` only. -/
theorem HashOf.eq_of_exprHash {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {env : Env}
    {e e' : Expr} (h : HashOf H Q e (exprHash H env e')) (hb : exprBounded64 e')
    (hq : ∀ x ∈ exprHashBlocks H env e', Q x) : e = e' :=
  h.inj hH (hashOf_exprHash H Q env e' hb hq)

/-- `Q` may grow. -/
theorem HashOf.mono {H : Sponge64} {Q Q' : Block64 → Prop} (hsub : ∀ x, Q x → Q' x) : ∀ {e : Expr} {h : Hash256},
    HashOf H Q e h → HashOf H Q' e h
  | .bvar _, _, ⟨b, w, t, q, e⟩ => ⟨b, w, t, hsub _ q, e⟩
  | .fvar _, _, ⟨b, w, t, q, e⟩ => ⟨b, w, t, hsub _ q, e⟩
  | .sort _, _, ⟨w, hu, ⟨a, c, d⟩, t, q, e⟩ => ⟨w, hu, ⟨a, fun x hx => hsub x (c x hx), d⟩, t, hsub _ q, e⟩
  | .const _ _, _, ⟨b, w, n, hu, ⟨a, c, d⟩, t, q, e⟩ =>
      ⟨b, w, n, hu, ⟨a, fun x hx => hsub x (c x hx), d⟩, t, hsub _ q, e⟩
  | .app _ _, _, ⟨w, hf, ha, f, a, p, t, q, e⟩ => ⟨w, hf, ha, f.mono hsub, a.mono hsub, hsub _ p, t, hsub _ q, e⟩
  | .lam _ _, _, ⟨w, hf, ha, f, a, p, t, q, e⟩ => ⟨w, hf, ha, f.mono hsub, a.mono hsub, hsub _ p, t, hsub _ q, e⟩
  | .forallE _ _, _, ⟨w, hf, ha, f, a, p, t, q, e⟩ => ⟨w, hf, ha, f.mono hsub, a.mono hsub, hsub _ p, t, hsub _ q, e⟩
  | .letE _ _ _, _, ⟨w, h1, h2, h3, a, b, c, p, p', t, q, e⟩ =>
      ⟨w, h1, h2, h3, a.mono hsub, b.mono hsub, c.mono hsub, hsub _ p, hsub _ p', t, hsub _ q, e⟩
  | .lit (.natVal _), _, ⟨b, w, t, q, e⟩ => ⟨b, w, t, hsub _ q, e⟩
  | .proj _ _ _, _, ⟨b, b', w, hx, x, t, q, e⟩ => ⟨b, b', w, hx, x.mono hsub, t, hsub _ q, e⟩

/-! ## The free-variable bound of a row -/

/-- Upper bound (`1 + max fvar id`, or `0` if none) on free variable indices occurring in `e`,
matching bitfield `mword >> 32` maintained by `R_6` and `R_7`. -/
def exprFvBound : Expr → Nat
  | .fvar x => x + 1
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a | .lam f a | .forallE f a => max (exprFvBound f) (exprFvBound a)
  | .letE t v b => max (max (exprFvBound t) (exprFvBound v)) (exprFvBound b)
  | .proj _ _ e => exprFvBound e

theorem exprFvBound_of_hasFVar_false : ∀ e : Expr, e.hasFVar = false → exprFvBound e = 0
  | .fvar _, h => by simp [Expr.hasFVar] at h
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, h | .lam f a, h | .forallE f a, h => by
    simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
    simp [exprFvBound, exprFvBound_of_hasFVar_false f h.1, exprFvBound_of_hasFVar_false a h.2]
  | .letE t v b, h => by
    simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
    simp [exprFvBound, exprFvBound_of_hasFVar_false t h.1.1, exprFvBound_of_hasFVar_false v h.1.2,
      exprFvBound_of_hasFVar_false b h.2]
  | .proj _ _ e, h => exprFvBound_of_hasFVar_false e h

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.HashOf.inj
  PanZk.ZkLean.SemVmBookSound.hashOf_exprHash
  PanZk.ZkLean.SemVmBookSound.HashOf.mono
