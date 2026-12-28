-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingVenue

/-!
# Legs of a program that is told where it is

A program under a `provenKey` states what its account was, is and gained. That is enough where the account's rule asks for nothing else, as a market's does. It is not where value leaves for
somebody that the program names: the claim says which transaction the leg is in, the transaction says who is paid, and the program's statement would say neither. Whoever makes the batch could then put
the proof into a transaction that pays another.

* `boundKey_inj`, `boundKey_is_no_program`, `boundKey_is_not_one`: a `boundKey` is of one list of programs, terms and asset; no lane for a `provenKey` takes a leg of it; and nobody signs for it.
* `bound_leg`: so whatever shows a leg of such an account is a statement of one of its programs that names the leg's own transaction, count, slot, account and instance.
  A transaction names every account in it and every exit, and an account's count only goes up: so the proof shows that one leg.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRefine (SRec)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (ordersKey rightsKey kidAt)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

theorem boundKey_inj (nb : ¬ Book.Broken H Q) {l l' : List Dg} {terms terms' : Dg} {a a' : Word} (hl : ChainIn H Q Dg.zero l) (hl' : ChainIn H Q Dg.zero l')
    (h : ChainIn H Q (boundHead a) (provenBlocks (chain H l) terms)) (h' : ChainIn H Q (boundHead a') (provenBlocks (chain H l') terms'))
    (e : boundKey H (chain H l) terms a = boundKey H (chain H l') terms' a') : l = l' ∧ terms = terms' ∧ a = a' := by
  unfold boundKey at e
  obtain ⟨e₁, e₂⟩ := chainFrom_inj nb (by simp [provenBlocks]) h h' e
  simp only [provenBlocks, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e₂
  simp only [boundHead, Dg.mk.injEq, and_true, true_and] at e₁
  exact ⟨chain_eq nb hl hl' e₂.1, e₂.2, e₁⟩

/-- **No proof that does not say where it is shows a leg of such an account.** -/
theorem boundKey_is_no_program (nb : ¬ Book.Broken H Q) {names terms names' terms' : Dg} {a a' : Word} (h : ChainIn H Q (boundHead a) (provenBlocks names terms))
    (h' : ChainIn H Q (provenHead a') (provenBlocks names' terms')) : boundKey H names terms a ≠ provenKey H names' terms' a' := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [provenBlocks]) h h' e).1) (by decide : (23#64 : Word) ≠ 18#64)

/-- **Nobody signs for it.** -/
theorem boundKey_is_not_one (nb : ¬ Book.Broken H Q) {names terms : Dg} {asset : Word} (hq : ChainIn H Q (boundHead asset) (provenBlocks names terms))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (boundKey H names terms asset) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = boundHead asset ∨ H a b = genOf j) :=
  tailed_is_not_one nb (by decide : (23#64 : Word) ≠ 0#64) hq h

theorem pairedKey_inj (nb : ¬ Book.Broken H Q) {l l' : List Dg} {terms terms' : Dg} {a a' : Word} (hl : ChainIn H Q Dg.zero l) (hl' : ChainIn H Q Dg.zero l')
    (h : ChainIn H Q (pairedHead a) (provenBlocks (chain H l) terms)) (h' : ChainIn H Q (pairedHead a') (provenBlocks (chain H l') terms'))
    (e : pairedKey H (chain H l) terms a = pairedKey H (chain H l') terms' a') : l = l' ∧ terms = terms' ∧ a = a' := by
  unfold pairedKey at e
  obtain ⟨e₁, e₂⟩ := chainFrom_inj nb (by simp [provenBlocks]) h h' e
  simp only [provenBlocks, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e₂
  simp only [pairedHead, Dg.mk.injEq, and_true, true_and] at e₁
  exact ⟨chain_eq nb hl hl' e₂.1, e₂.2, e₁⟩

/-- **No unbound lane (lane 14) takes a leg of a `pairedKey`.** -/
theorem pairedKey_is_no_program (nb : ¬ Book.Broken H Q) {names terms names' terms' : Dg} {a a' : Word} (h : ChainIn H Q (pairedHead a) (provenBlocks names terms))
    (h' : ChainIn H Q (provenHead a') (provenBlocks names' terms')) : pairedKey H names terms a ≠ provenKey H names' terms' a' := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [provenBlocks]) h h' e).1) (by decide : (24#64 : Word) ≠ 18#64)

/-- **No single-claim bound lane (lane 18) takes a leg of a `pairedKey`.** -/
theorem pairedKey_is_not_bound (nb : ¬ Book.Broken H Q) {names terms names' terms' : Dg} {a a' : Word} (h : ChainIn H Q (pairedHead a) (provenBlocks names terms))
    (h' : ChainIn H Q (boundHead a') (provenBlocks names' terms')) : pairedKey H names terms a ≠ boundKey H names' terms' a' := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [provenBlocks]) h h' e).1) (by decide : (24#64 : Word) ≠ 23#64)

/-- **Nobody signs for a `pairedKey`.** -/
theorem pairedKey_is_not_one (nb : ¬ Book.Broken H Q) {names terms : Dg} {asset : Word} (hq : ChainIn H Q (pairedHead asset) (provenBlocks names terms))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (pairedKey H names terms asset) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = pairedHead asset ∨ H a b = genOf j) :=
  tailed_is_not_one nb (by decide : (24#64 : Word) ≠ 0#64) hq h

/-- A path of one level or more ends in the digest of a block that was asked. -/
theorem path_last : ∀ {sibs : List Dg} {i : Nat} {v r : Dg}, Path H Q sibs i v r → sibs.length ≠ 0 → ∃ x y, Q x y ∧ H x y = r
  | [], _, _, _, _, h => absurd rfl h
  | [s], i, v, r, h, _ => by
    unfold Path at h
    split at h
    · exact ⟨s, v, h.1, h.2.2⟩
    · exact ⟨v, s, h.1, h.2.2⟩
  | s :: t :: l, i, v, r, h, _ => by
    unfold Path at h
    split at h
    · exact path_last h.2 (by simp)
    · exact path_last h.2 (by simp)

/-- The key of a program that knows of rights, as the rights' book reads it, is a `boundKey` whose list of shapes ends with the mark. -/
theorem markedKey_is_bound (l : List Dg) (terms : Dg) (a : Word) : markedKey H (chain H l) terms a = boundKey H (chain H (l ++ [rightsMark])) terms a := by
  unfold markedKey boundKey markedBlocks provenBlocks
  rw [show chain H (l ++ [rightsMark]) = H (chain H l) rightsMark from by simp [chain, chainFrom]]
  rfl

/-- The key of the last account of a transaction of rights is nobody's: a one-time signature under it, a proof of a program under it, an order or a cell shows a digest that is one of four constants. So **a leg of that
account, in a transaction whose claims are all shown, is of a transaction whose rights moved as its record says** (`Rights`). It is what a program that pays for rights that come back rests on. -/
theorem last_leg_is_of_rights {Says : Dg → (Nat → Word) → Prop} {inst tx key com before : Dg} {d0 a d1 nonce slot : Word}
    (h : (provenBackend H Q Says inst).leg (wide rightsKeyOf) (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ H x y = rightsKeyOf) ∨ (∃ home kind, rightVk rightsPerm home kind = rightsKeyOf) ∨ ∃ os rs, Rights H Q rightsPerm tx inst slot os rs := by
  have one : ∀ {j : Nat} {m : Dg} {s : Sig} {path : List Dg}, SigOk H Q rightsKeyOf j m s path → ∃ x y, Q x y ∧ H x y = rightsKeyOf := fun o => by
    obtain ⟨_, len, _, _, _, _, up⟩ := o
    exact path_last up (by rw [len]; decide)
  classical
  obtain ⟨tx', key', com', d0', a', d1', before', v, nonce', slot', ev, es, ⟨ps, path, _, _, o⟩ | ⟨S, l', terms', name, e, hc, _⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | ⟨S, l', terms', name, e, hc, _⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | leg | ⟨S, l', terms', name, _, _, _, _, _, _, e, hc, _⟩⟩ := of_decide_eq_true h
  · exact .inl (one (wide_inj ev ▸ o))
  · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hc
    exact .inl ⟨x, y, q, d.symm.trans ((wide_inj ev).trans e).symm⟩
  · obtain ⟨s, path, o'⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ o'))
  · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hc
    exact .inl ⟨x, y, q, d.symm.trans ((wide_inj ev).trans e).symm⟩
  · obtain ⟨s, path, o'⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ o'))
  · simp only [legSt, LegStatement.mk.injEq] at es
    obtain ⟨t, _, _, s, _⟩ := es
    obtain rfl := wide_inj t
    obtain rfl := BitVec.eq_of_toNat_eq s
    obtain ⟨os, rs, all, ⟨o, ho, sg, e, _⟩ | ⟨r, _, e, _⟩ | _⟩ := leg
    · obtain ⟨i, good⟩ := all.owners.of_mem ho
      obtain ⟨_, _, s, path, o'⟩ := good.signed sg
      exact .inl (one ((wide_inj ev).trans e ▸ o'))
    · exact .inr (.inl ⟨r.home, r.kind, ((wide_inj ev).trans e).symm⟩)
    · exact .inr (.inr ⟨os, rs, all⟩)
  · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hc
    exact .inl ⟨x, y, q, d.symm.trans ((wide_inj ev).trans e).symm⟩

/-- **What shows a leg of such an account says where it is.** The verifiers that a closed proof stands for take a leg under a `boundKey` only from a statement of one of the key's own programs, on its terms, that goes from
the leg's commitment before to the one after with its gains, and names the leg's transaction, count, slot, account and instance. Or one of some blocks was hit that nothing is the digest of but by chance. -/
theorem bound_leg (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {inst tx key com before terms : Dg} {l : List Dg} {asset d0 a d1 nonce slot : Word}
    (hl : ChainIn H Q Dg.zero l) (hk : ChainIn H Q (boundHead asset) (provenBlocks (chain H l) terms))
    (h : (provenBackend H Q Says inst).leg (wide (boundKey H (chain H l) terms asset)) (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = boundHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ name ∈ l, ∃ (S : Nat → Word) (d1' : Word), Says name S ∧ Gains S before com terms d0 d1' ∧ deltasOf d0 a d1 = deltasOf d0 asset d1' ∧ Where S tx key inst nonce slot := by
  have one : ∀ {j : Nat} {m : Dg} {s : Sig} {path : List Dg}, SigOk H Q (boundKey H (chain H l) terms asset) j m s path →
      ∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = boundHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind) := fun o => by
    obtain ⟨x, y, q, e⟩ := boundKey_is_not_one nb hk o
    exact ⟨x, y, q, e.imp id (Or.imp id fun e => .inl ⟨_, e⟩)⟩
  classical
  obtain ⟨tx', key', com', d0', a', d1', before', v, nonce', slot', ev, es, ⟨ps, path, _, _, o⟩ | ⟨S, l', terms', name, e, hc, _⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | ⟨S, l', terms', name, e, hc, hl', m, says, g, w⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | leg | ⟨S, l', terms', name, _, _, _, _, _, _, e, hc, _⟩⟩ := of_decide_eq_true h
  · exact .inl (one (wide_inj ev ▸ o))
  · exact absurd ((wide_inj ev).trans e) (boundKey_is_no_program nb hk hc)
  · obtain ⟨s, path, o'⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ o'))
  · obtain ⟨rfl, rfl, rfl⟩ := boundKey_inj nb hl hl' hk hc ((wide_inj ev).trans e)
    simp only [legSt, LegStatement.mk.injEq] at es
    obtain ⟨t, k, n, s, b, c, ds⟩ := es
    obtain rfl := wide_inj t
    obtain rfl := wide_inj k
    obtain rfl := BitVec.eq_of_toNat_eq n
    obtain rfl := BitVec.eq_of_toNat_eq s
    obtain rfl := wide_inj b
    obtain rfl := wide_inj c
    obtain rfl : d0 = d0' := by injection (List.cons.inj ds).1
    exact .inr ⟨name, m, S, d1', says, g, ds, w⟩
  · obtain ⟨_, _, paid⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ paid))
  · obtain ⟨os, rs, all, ⟨o, ho, sg, e, _⟩ | ⟨r, _, e, _⟩ | ⟨e, _⟩⟩ := leg
    · obtain ⟨i, good⟩ := all.owners.of_mem ho
      obtain ⟨_, _, s, path, o'⟩ := good.signed sg
      exact .inl (one ((wide_inj ev).trans e ▸ o'))
    · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
      exact .inl ⟨x, y, q, .inr (.inr (.inr (.inr ⟨r.home, r.kind, d.symm.trans ((wide_inj ev).trans e)⟩)))⟩
    · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
      exact .inl ⟨x, y, q, .inr (.inr (.inr (.inl (d.symm.trans ((wide_inj ev).trans e)))))⟩
  · exact absurd ((wide_inj ev).trans e).symm (pairedKey_is_not_bound nb hc hk)

/-- **What shows a leg under a `pairedKey` says where it is AND names its companion leg.** Neither one-time signatures,
lane 14 (`provenKey`), lane 18 (`boundKey`), nor rights legs can discharge a `pairedKey` account: only `pairedProg` can. -/
theorem paired_leg (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {inst tx key com before terms : Dg} {l : List Dg} {asset d0 a d1 nonce slot : Word}
    (hl : ChainIn H Q Dg.zero l) (hk : ChainIn H Q (pairedHead asset) (provenBlocks (chain H l) terms))
    (h : (provenBackend H Q Says inst).leg (wide (pairedKey H (chain H l) terms asset)) (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ name ∈ l, ∃ (S : Nat → Word) (d1' : Word) (peer com₁ before₁ vk₁ : Dg) (paid nonce₁ : Word),
        Says name S ∧ Gains S before com terms d0 d1' ∧ deltasOf d0 a d1 = deltasOf d0 asset d1' ∧ Where S tx key inst nonce slot ∧
        Paired S peer paid ∧ ChainIn H Q Dg.zero (legOf tx peer com₁ paid 0#64 0#64 before₁ vk₁ inst nonce₁ slot) := by
  have one : ∀ {j : Nat} {m : Dg} {s : Sig} {path : List Dg}, SigOk H Q (pairedKey H (chain H l) terms asset) j m s path →
      ∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind) := fun o => by
    obtain ⟨x, y, q, e⟩ := pairedKey_is_not_one nb hk o
    exact ⟨x, y, q, e.imp id (Or.imp id fun e => .inl ⟨_, e⟩)⟩
  classical
  obtain ⟨tx', key', com', d0', a', d1', before', v, nonce', slot', ev, es, ⟨ps, path, _, _, o⟩ | ⟨S, l', terms', name, e, hc, _⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | ⟨S, l', terms', name, e, hc, _⟩ |
    ⟨o, _, _, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | leg |
    ⟨S, l', terms', name, peer, com₁, before₁, vk₁, paid, nonce₁, e, hc, hl', m, says, g, w, pr, hq₁⟩⟩ := of_decide_eq_true h
  · exact .inl (one (wide_inj ev ▸ o))
  · exact absurd ((wide_inj ev).trans e) (pairedKey_is_no_program nb hk hc)
  · obtain ⟨s, path, o'⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ o'))
  · exact absurd ((wide_inj ev).trans e) (pairedKey_is_not_bound nb hk hc)
  · obtain ⟨_, _, paid'⟩ := good.signed
    exact .inl (one ((wide_inj ev).trans e ▸ paid'))
  · obtain ⟨os, rs, all, ⟨o, ho, sg, e, _⟩ | ⟨r, _, e, _⟩ | ⟨e, _⟩⟩ := leg
    · obtain ⟨i, good⟩ := all.owners.of_mem ho
      obtain ⟨_, _, s, path, o'⟩ := good.signed sg
      exact .inl (one ((wide_inj ev).trans e ▸ o'))
    · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
      exact .inl ⟨x, y, q, .inr (.inr (.inr (.inr ⟨r.home, r.kind, d.symm.trans ((wide_inj ev).trans e)⟩)))⟩
    · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
      exact .inl ⟨x, y, q, .inr (.inr (.inr (.inl (d.symm.trans ((wide_inj ev).trans e)))))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := pairedKey_inj nb hl hl' hk hc ((wide_inj ev).trans e)
    simp only [legSt, LegStatement.mk.injEq] at es
    obtain ⟨t, k, n, s, b, c, ds⟩ := es
    obtain rfl := wide_inj t
    obtain rfl := wide_inj k
    obtain rfl := BitVec.eq_of_toNat_eq n
    obtain rfl := BitVec.eq_of_toNat_eq s
    obtain rfl := wide_inj b
    obtain rfl := wide_inj c
    obtain rfl : d0 = d0' := by injection (List.cons.inj ds).1
    exact .inr ⟨name, m, S, d1', peer, com₁, before₁, vk₁, paid, nonce₁, says, g, ds, w, pr, hq₁⟩

/-- **Directly from a `ClosingRun` (`closingBook`), any discharged `pairedKey` claim `y₀` is immediately followed in the
batch's claims by its companion claim `y₁`, and `y₁` stays in the closing's output `left` list for L1.** -/
theorem closingRun_paired_leaves_companion (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns)
    {pre inst left : Dg} {r : Word} (run : ClosingRun H Q C mem pre inst (chain H ns) r left)
    {cs ls : List Dg} (hcs : ChainIn H Q Dg.zero cs) (hcs_eq : chain H cs = (kidAt mem 0).claims)
    (hls : ChainIn H Q Dg.zero ls) (hls_eq : chain H ls = left)
    {tx key com before terms : Dg} {l : List Dg} {asset d0 a d1 nonce slot : Word}
    (hk : ChainIn H Q (pairedHead asset) (provenBlocks (chain H l) terms))
    (hy_q : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot))
    (hmem : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot) ∈ cs)
    (hclosed : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot) ∉ ls) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ (y₁ : Dg) (preC postC : List Dg),
        PairedWith H Q C mem inst (chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot)) y₁ ∧
        cs = preC ++ chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot) :: y₁ :: postC ∧
        y₁ ∈ ls := by
  let y₀ := chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H l) terms asset) inst nonce slot)
  let Single : Dg → Prop := fun y =>
    NonPairedShown H Q Says inst y ∨
      ExecutionHeld H Q (ev inst) inst y ∨
      ∃ g program ds es l' base j, Below H Q C mem inst (chain H ns) y g program ds es l' base j
  obtain ⟨marks, _, pm, hmc, hme, hmk, hmo⟩ := run.walked.walked_full
    (Single := Single) (By' := fun _ => True)
    (fun y hy => hy.elim (fun bp => .inl (bp.nonPaired sound)) (fun hb => .inr (.inr hb)))
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun x x' hs => by
      obtain ⟨m, mc, me, all⟩ := hs.nonPaired nb sound hns signed righted joined
      exact ⟨m, mc, me, fun y hy => (all y hy).elim .inl (fun e => .inr (.inl e))⟩)
  have hcs_m : marks.map (·.1) = cs := chain_eq nb hmc hcs (hme.trans hcs_eq.symm)
  have hls_m : kept marks = ls := chain_eq nb hmk hls (hmo.symm.trans hls_eq.symm)
  have htrue : (y₀, true) ∈ marks := by
    rcases shown_or_kept (hcs_m ▸ hmem) with ht | hk'
    · exact ht
    · exact absurd (hls_m ▸ hk') hclosed
  rcases pm y₀ htrue with hsingle | ⟨y₁, preM, postM, hp, hmarks⟩
  · left
    have one : ∀ {j : Nat} {m : Dg} {s : Sig} {path : List Dg}, SigOk H Q (pairedKey H (chain H l) terms asset) j m s path →
        ∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind) := fun o => by
      obtain ⟨x, y, q, e⟩ := pairedKey_is_not_one nb hk o
      exact ⟨x, y, q, e.imp id (Or.imp id fun e => .inl ⟨_, e⟩)⟩
    rcases hsingle with ⟨tx', key', com', d0', a', d1', before', vk', nonce', slot', ey, hy', pr⟩ |
        (⟨tx', slot', fee', items', e', _, hEvHash, hEvEq⟩ | ⟨_, _, _, _, _, _, hStuck, hStuckEq⟩) |
        ⟨g, program, ds, es, l', base, j, b⟩
    · have eqb := chain_eq nb hy_q hy' ey
      simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at eqb
      obtain ⟨_, _, _, _, _, evk, _⟩ := eqb
      rcases pr with ⟨S, l', terms', name, e, hc, _⟩ | ⟨o, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ |
        ⟨S, l', terms', name, e, hc, _⟩ | ⟨o, _, _, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | leg
      · exact absurd (evk.trans e) (pairedKey_is_no_program nb hk hc)
      · obtain ⟨s, path, o'⟩ := good.signed
        exact one (evk.trans e ▸ o')
      · exact absurd (evk.trans e) (pairedKey_is_not_bound nb hk hc)
      · obtain ⟨s, path, o'⟩ := good.signed
        exact one (evk.trans e ▸ o')
      · obtain ⟨os, rs, all, ⟨o, ho, sg, e, _⟩ | ⟨r, _, e, _⟩ | ⟨e, _⟩⟩ := leg
        · obtain ⟨i, good⟩ := all.owners.of_mem ho
          obtain ⟨_, _, s, path, o'⟩ := good.signed sg
          exact one (evk.trans e ▸ o')
        · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
          exact ⟨x, y, q, .inr (.inr (.inr (.inr ⟨r.home, r.kind, d.symm.trans (evk.trans e)⟩)))⟩
        · obtain ⟨x, y, q, d⟩ := tailed_last (by simp [provenBlocks]) hk
          exact ⟨x, y, q, .inr (.inr (.inr (.inl (d.symm.trans (evk.trans e)))))⟩
    · have eqb := chain_eq nb hy_q hEvHash.claim hEvEq.symm
      have hlast := congrArg List.getLast? eqb
      rw [Discharge.blocks, last_ev] at hlast
      simp only [legOf, callOf, evEnd, List.cons_append, List.nil_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some.injEq, Dg.mk.injEq] at hlast
      exact absurd hlast.1 (by decide : (1#64 : Word) ≠ 9#64)
    -- The claim of a failed call has four blocks, and a leg's has eight.
    · exact absurd (congrArg List.length (chain_eq nb hy_q hStuck hStuckEq.symm)) (by simp [legOf, callOf, stuckOf])
    · have eqb := chain_eq nb hy_q b.asked b.leg
      simp only [ChildLeg.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at eqb
      obtain ⟨_, _, _, _, _, evk, _⟩ := eqb
      have elk : ledgerVk H program g.code = ledgerKey H program (chain H ns) := by rw [ledgerVk, b.code]; rfl
      rw [elk] at evk
      exact absurd evk.symm (ledgerKey_is_not_paired nb b.key hk)
  · right
    refine ⟨y₁, preM.map (·.1), postM.map (·.1), hp, ?_, ?_⟩
    · rw [← hcs_m, hmarks, List.map_append]; rfl
    · rw [← hls_m, hmarks, kept_append]
      exact List.mem_append_right _ List.mem_cons_self

#assert_std_axioms markedKey_is_bound path_last last_leg_is_of_rights boundKey_inj boundKey_is_no_program boundKey_is_not_one bound_leg
  pairedKey_inj pairedKey_is_no_program pairedKey_is_not_bound pairedKey_is_not_one paired_leg closingRun_paired_leaves_companion

end PanZk.Zkvm.SolanaSquared.Closing
