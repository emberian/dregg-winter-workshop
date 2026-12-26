-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CourseLife

/-!
# What happened on Solana is a life of the program

`life_of_history`: a `History`, which is of the specification's transactions, is a `Vault.Life` with the same runs, in the same order, and the same accounts at its end. So the premise of the vault's theorems that Solana ran the model of
their proofs is a theorem about the specification.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

section
variable {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop} {rs : List Past_} {clock now : Nat} {W W' : World} {f g : Svm.Pubkey → Svm.Account}

/-- **What else happened is a step of the life.** -/
theorem other_step (was : Life anyDay keccak Q (dgK I) Vs out rs clock W) (on : clock ≤ now) (hw : ShowsW W f) (hw' : ShowsW W' g) (h : ∀ k, Aside I (Ours Q I Vs) k (f k) (g k)) : Life anyDay keccak Q (dgK I) Vs out rs now W' := by
  have all : ∀ (P : Dg → Prop), (∀ k, P (dgK k)) → ∀ d, P d := fun P hP d => by rw [← dgK_keyOf d]; exact hP _
  refine .other was on hw'.sound (all _ fun k own len fd => ?_) (all _ fun k no own long => ?_) (all _ fun k ours z => ?_)
  · rcases (h k).each with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
    · exact ⟨shows_like (hw.sound _) (hw'.sound _) (hw.shows_ k) (hw'.shows_ k) h1 h2, shows_less (hw.shows_ k) (hw'.shows_ k) h3⟩
    · refine absurd ⟨((hw.shows_ k).own_iff I).1 own, fun z => ?_⟩ h1
      obtain ⟨n, h4, h5⟩ := fd
      obtain ⟨n', h6, h7⟩ := (hw.shows_ k).lamports
      cases h4.symm.trans h6
      exact h5 (UInt64.toNat_inj.mp (h7.trans z))
  · rcases (h k).each with ⟨h1, h2, -⟩ | ⟨-, h1⟩
    · exact .inr ⟨((hw.shows_ k).own_iff I).2 (h1.symm.trans (((hw'.shows_ k).own_iff I).1 own)), shows_like (hw.sound _) (hw'.sound _) (hw.shows_ k) (hw'.shows_ k) h1 h2⟩
    · exact .inl (shows_zero (hw'.sound _) (hw'.shows_ k) (h1 (((hw'.shows_ k).own_iff I).1 own)) long)
  · exact (hw'.shows_ k).nobodys_iff.2 ((h k).quiet ours ((hw.shows_ k).nobodys_iff.1 z))

/-- What the tables `t` and `u` have at each address, when `u` comes from `t` while the program did not run. -/
theorem look_aside {t u : Svm.TxnCtx} {B : Svm.Pubkey → Svm.Account} (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) (o : Others I t u) (q : Quiet (Ours Q I Vs) t u) (h1 : (look t B Svm.Pubkey.sysvarInstructions).owner ≠ I)
    (h2 : (look u B Svm.Pubkey.sysvarInstructions).owner ≠ I) (k : Svm.Pubkey) : Aside I (Ours Q I Vs) k (look t B k) (look u B k) := by
  by_cases e : k = Svm.Pubkey.sysvarInstructions
  · subst e; exact ⟨.inr ⟨fun c => h1 c.1, fun c => absurd c h2⟩, fun c => absurd c apart⟩
  · unfold look
    rw [o.keys]
    cases hi : t.keys.findIdx? (· = k) with
    | none => exact (Between.refl I (B k)).aside fun _ h => h
    | some i =>
      dsimp only
      obtain ⟨b, e1, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
      have hk : t.keys[i]? = some k := by rw [Array.getElem?_eq_getElem b, of_decide_eq_true e1]
      by_cases there : i < t.accounts.size
      · have ha := Array.getElem?_eq_getElem there
        have ha' := Array.getElem?_eq_getElem (show i < u.accounts.size by rw [o.size]; exact there)
        rw [ha, ha']
        exact (o.each i _ _ ha ha' (by rw [hk]; intro c; cases c; exact e rfl)).aside fun h1 h2 => q i k _ _ hk h1 ha ha' h2
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by rw [o.size]; omega)]
        exact (Between.refl I (B k)).aside fun _ h => h

theorem look_same {t u : Svm.TxnCtx} {B : Svm.Pubkey → Svm.Account} (ha : u.accounts = t.accounts) (hk : u.keys = t.keys) : look u B = look t B := by funext k; unfold look; rw [ha, hk]

theorem story_mem {I : Svm.Pubkey} {Ours : Svm.Pubkey → Prop} {T u : Svm.TxnCtx} {l : List Course}
    (h : Story I Ours T l u) :
    ∀ c ∈ l, c.table.programKey? c.instr = some I ∧ c.Set ∧ c.done.result = .ok () := by
  induction h with
  | still => intro _ hm; cases hm
  | others _ _ _ ih => exact ih
  | ran _ c _ _ own set ok ih =>
    intro c' hc'
    rcases List.mem_append.1 hc' with hc1 | hc2
    · exact ih c' hc1
    · obtain rfl := List.mem_singleton.1 hc2
      exact ⟨own, set, ok⟩

/-- **The runs of one transaction.** -/
theorem story_life_v3 (v3 : out.prog.version = .v3) {B : Svm.Pubkey → Svm.Account} (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) (fitB : Fit B) {T t : Svm.TxnCtx} {l : List Course} (h : Story I (Ours Q I Vs) T l t) :
    (∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩ ∧ c.clock.slot = now) → Life anyDay keccak Q (dgK I) Vs out rs now W → ShowsW W (look T B) → (look T B Svm.Pubkey.sysvarInstructions).owner ≠ I →
      ∃ u W', Life anyDay keccak Q (dgK I) Vs out (l.reverse.map (fun c => Event.past ⟨B, c⟩) ++ rs) now W' ∧ ShowsW W' (look u B) ∧ (look u B Svm.Pubkey.sysvarInstructions).owner ≠ I ∧ Others I u t ∧ Quiet (Ours Q I Vs) u t := by
  induction h with
  | still => exact fun _ was sh told => ⟨T, W, was, sh, told, .refl I T, .refl _ T⟩
  | others _ o q ih =>
    intro fair was sh told
    obtain ⟨u, W1, l1, s1, t1, o1, q1⟩ := ih fair was sh told
    exact ⟨u, W1, l1, s1, t1, o1.trans o, q1.trans o1.keys o1.size q⟩
  | @ran l t _ c ha hk own set ok ih =>
    intro fair was sh told
    obtain ⟨u, W1, l1, s1, t1, o1, q1⟩ := ih (fun c' h' => fair c' (List.mem_append_left _ h')) was sh told
    obtain ⟨fc, hs⟩ := fair c (List.mem_append_right _ (List.mem_singleton_self c))
    have same : look c.table B = look t B := look_same ha hk
    -- The table when the run began.
    have fit : Fit (look c.table B) := fun k => by
      unfold look
      cases c.table.keys.findIdx? (· = k) with
      | none => exact fitB k
      | some i =>
        dsimp only
        cases hx : c.table.accounts[i]? with
        | none => exact fitB k
        | some a => exact fc.clean.fits i a hx
    have told0 : (look c.table B Svm.Pubkey.sysvarInstructions).owner ≠ I := fun e => by
      unfold look at e
      obtain ⟨k0, hk0, -, kp⟩ := fc.clean.program
      have kI : k0 = I := Option.some.inj (hk0.symm.trans own)
      cases hi : c.table.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) with
      | none =>
        rw [hi] at e
        refine t1 ?_
        unfold look
        rw [← o1.keys, ← hk, hi]; exact e
      | some i =>
        rw [hi] at e; dsimp only at e
        cases hx : c.table.accounts[i]? with
        | none =>
          have b := (Array.findIdx?_eq_some_iff_getElem.1 hi).1
          rw [fc.clean.full] at b
          rw [Array.getElem?_eq_getElem b] at hx; cases hx
        | some a =>
          rw [hx] at e
          exact kp (kI ▸ e ▸ (fc.clean.sane.told i a hi hx).1)
    have l2 := other_step l1 (Nat.le_refl _) s1 (worldOf_shows fit) fun k => by
      have := look_aside (B := B) apart o1 q1 t1 (by rw [← same]; exact told0) k
      rwa [← same] at this
    obtain ⟨l3, s3⟩ := course_life_v3 ⟨B, c⟩ v3 fitB fc set own ok l2 (Nat.le_of_eq hs.symm)
    rw [show Course.clock (Event.course ⟨B, c⟩) = c.clock from rfl, hs] at l3
    refine ⟨c.done.txn, _, by rw [List.reverse_append]; exact l3, s3, fun e => ?_, .refl I _, .refl _ _⟩
    unfold look at e
    have ks : c.done.txn.keys = c.table.keys := done_keys (x := ⟨B, c⟩) v3 fc set ok
    cases hi : c.done.txn.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) with
    | none => rw [hi] at e; refine told0 ?_; unfold look; rw [← ks, hi]; exact e
    | some i =>
      rw [hi] at e; dsimp only at e
      obtain ⟨b, e1, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
      have hki : c.table.keys[i]? = some Svm.Pubkey.sysvarInstructions := by rw [← ks, Array.getElem?_eq_getElem b, of_decide_eq_true e1]
      cases hx : c.done.txn.accounts[i]? with
      | none =>
        have : i < c.done.txn.accounts.size := by rw [done_size (x := ⟨B, c⟩) v3 fc set ok, ← fc.clean.full]; exact (Array.getElem?_eq_some_iff.1 hki).1
        rw [Array.getElem?_eq_getElem this] at hx; cases hx
      | some a => rw [hx] at e; exact fc.told i a hki hx e

theorem story_life (built : build = .ok out) {B : Svm.Pubkey → Svm.Account} (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) (fitB : Fit B) {T t : Svm.TxnCtx} {l : List Course} (h : Story I (Ours Q I Vs) T l t) :
    (∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩ ∧ c.clock.slot = now) → Life anyDay keccak Q (dgK I) Vs out rs now W → ShowsW W (look T B) → (look T B Svm.Pubkey.sysvarInstructions).owner ≠ I →
      ∃ u W', Life anyDay keccak Q (dgK I) Vs out (l.reverse.map (fun c => Event.past ⟨B, c⟩) ++ rs) now W' ∧ ShowsW W' (look u B) ∧ (look u B Svm.Pubkey.sysvarInstructions).owner ≠ I ∧ Others I u t ∧ Quiet (Ours Q I Vs) u t :=
  story_life_v3 (built_v3 built) apart fitB h

/-- **What happened on Solana is a life of the program**, as the vault's proofs have it: with the runs that there were, now, and all accounts that there are. -/
theorem life_of_history_v3 (v3 : out.prog.version = .v3) (own : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) {xs : List Event} {B : Svm.Pubkey → Svm.Account} (h : History out Q I Vs xs now B) :
    Life anyDay keccak Q (dgK I) Vs out (xs.map Event.past) now (worldOf B) ∧ Fit B ∧ (B Svm.Pubkey.sysvarInstructions).owner ≠ I := by
  induction h with
  | @deployed B now fit none_ free =>
    have sh := worldOf_shows fit
    refine ⟨.deployed now sh.sound (fun d o => ?_) (fun V hV t n d a => ?_), fit, none_ _⟩
    · rw [← dgK_keyOf d] at o; exact none_ _ (((sh.shows_ _).own_iff I).1 o)
    · rw [← dgK_keyOf d] at a ⊢; exact (sh.shows_ _).nobodys_iff.2 (free V hV t n _ a)
  | @transaction xs clock B was env tx writable t cu fuel now l on slot listed native loader went log fair fit told ih =>
    obtain ⟨l0, fitB, told0⟩ := ih
    have same : look t B = B := by
      funext k; unfold look
      cases hi : t.keys.findIdx? (· = k) with
      | none => rfl
      | some i =>
        obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
        dsimp only
        rw [listed i k (by rw [Array.getElem?_eq_getElem b, of_decide_eq_true e])]; rfl
    have l1 := other_step l0 on (worldOf_shows fitB) (worldOf_shows fitB) fun k => (Between.refl I (B k)).aside fun _ h => h
    obtain ⟨u, W1, l2, s2, t2, o2, q2⟩ := story_life_v3 v3 apart fitB (told_all loader own apart tx writable fuel 0 t cu l ⟨rfl, native⟩ log went).1 (fun c hc => ⟨fair c hc, slot c hc⟩) l1 (by rw [same]; exact worldOf_shows fitB) (by rw [same]; exact told0)
    refine ⟨?_, fit, told⟩
    rw [List.map_append, List.map_map]
    exact other_step l2 (Nat.le_refl _) s2 (worldOf_shows fit) (look_aside apart o2 q2 t2 told)
  | between was on fit aside told ih => exact ⟨other_step ih.1 on (worldOf_shows ih.2.1) (worldOf_shows fit) aside, fit, told⟩

theorem life_of_history (built : build = .ok out) (own : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) {xs : List Event} {B : Svm.Pubkey → Svm.Account} (h : History out Q I Vs xs now B) :
    Life anyDay keccak Q (dgK I) Vs out (xs.map Event.past) now (worldOf B) ∧ Fit B ∧ (B Svm.Pubkey.sysvarInstructions).owner ≠ I :=
  life_of_history_v3 (built_v3 built) own apart h
end

#assert_std_axioms life_of_history_v3 life_of_history
end SolanaLift.Ran
