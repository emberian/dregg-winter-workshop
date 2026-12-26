-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Statement
import Dsig.Tooth

/-!
# Each field of `Assumes` can hold, and can fail

A statement whose premises nothing meets says nothing. Here is, for the premises that are open, a thing that each holds of and one that it fails of, by the same definitions.

* The ledger that a vault is opened over (`nobody_is_genesis`), and one with a lamport that nobody brought (`tooth_a_lamport_from_nowhere`).
* A batch that was proved and changes the root: the slot's tick, from any ledger (`a_tick_is_checked`). A step that hands an entry back to the queue is proved by nothing (`tooth_the_inbox_never_falls`),
  and no check is shown for it.
* The stakers' rules: `Samasika.Finality`'s own examples, and what breaks each.
* A life never goes back in time (`tooth_no_run_in_the_past`), so what is said of a run at slot `t` is false of a slot before the last run.

What is not here is a last proof that L1 took (`Shown.taken`): its table is too large for the kernel.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life
open PanZk.Zkvm.SolanaSquared (Backend Config L2State native net AllHomed)
open PanZk.Zkvm.SolanaSquared.Book (Asked Comp Dg Word Left Cx Native Vault Permutation Good StateIn RootIn rootOf Backed Crossing BookStep Discharge zeroAc chain ChainIn depth treeRoot accLeaf setLeaf vaultW w64 nar_wide
  accBlocks topBlocks lim Port EvItem wide)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Net Votes Statement SignsAhead Table)
open Dsig.Piop

set_option autoImplicit false

/-! ## The ledger that a vault is opened over -/

/-- Nobody has anything. -/
def nobody : L2State := ⟨[], [], [(native, 0)], 0, 0, [], 0, 0⟩

section
variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {π : Permutation}

/-- **It is one**, where the blocks of its own commitment were hashed. -/
theorem nobody_is_genesis (w : StateIn H Q nobody) (r : RootIn H Q nobody) : Genesis H Q cfg be nobody where
  good := ⟨⟨by simp [nobody], by simp [nobody], List.Pairwise.nil⟩, ⟨by simp [nobody], List.Pairwise.nil⟩, ⟨by simp [nobody], List.Pairwise.nil⟩, ⟨0, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩
  within := w
  asked := r
  first := rfl
  backed := by unfold Backed; decide
  empty := by decide
  homed k v h := by cases h

/-- **A ledger with a lamport of fees that nobody brought is none.** -/
#tooth tooth_a_lamport_from_nowhere : ∀ {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}, ¬ Genesis H Q cfg be { nobody with fees := 1 } := by
  intro H Q P cfg be g
  exact absurd (show PanZk.Zkvm.SolanaSquared.supply { nobody with fees := 1 } native = net nobody.vault native from g.backed) (by decide)

/-! ## A batch that was proved -/

/-- The book's registers for the state `s`. -/
def registers (H : Comp) (inst : Dg) (s : L2State) : Cx :=
  ⟨treeRoot H depth (accLeaf H s.accounts), treeRoot H depth (setLeaf s.done), treeRoot H depth (setLeaf s.registry), inst, Dg.zero, Dg.zero, Dg.zero, Dg.zero, vaultW s.vault, w64 s.fees, w64 s.inbox, w64 s.slot, w64 s.bondPool,
    0#64, 0#64, 0#64, 0#64, 0#64⟩

theorem registers_in {inst : Dg} {s : L2State} (r : RootIn H Q s) :
    ChainIn H Q Dg.zero (accBlocks (registers H inst s)) ∧ ChainIn H Q Dg.zero (topBlocks H (registers H inst s)) ∧ chain H (topBlocks H (registers H inst s)) = rootOf H s := by
  obtain ⟨a, b⟩ := r
  simp only [PanZk.Zkvm.SolanaSquared.header, PanZk.Zkvm.SolanaSquared.Book.commit, nar_wide] at b
  refine ⟨a, b, ?_⟩
  simp only [rootOf, PanZk.Zkvm.SolanaSquared.Book.headerRoot, PanZk.Zkvm.SolanaSquared.header, PanZk.Zkvm.SolanaSquared.Book.commit, nar_wide]
  rfl

/-- **The slot's tick is a batch that is checked**, from any ledger to the same one a slot later: one action, nothing taken in, nothing paid, nothing left to show. -/
theorem a_tick_is_checked {inst : Dg} {s : L2State} (small : s.slot + 1 < 2 ^ 64) (r : RootIn H Q s) (r' : RootIn H Q { s with slot := s.slot + 1 }) :
    Checked H Q π be inst (rootOf H s) (rootOf H { s with slot := s.slot + 1 }) [] [] := by
  obtain ⟨a, b, e⟩ := registers_in (inst := inst) r
  obtain ⟨a', b', e'⟩ := registers_in (inst := inst) r'
  have next : registers H inst { s with slot := s.slot + 1 } = { registers H inst s with slot := (registers H inst s).slot + 1#64 } := by
    have : w64 (s.slot + 1) = w64 s.slot + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [w64, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    simp only [registers, this]
  have room : (registers H inst s).slot + 1#64 ≠ 0#64 := fun z => by
    have := congrArg BitVec.toNat z
    simp only [registers, w64, BitVec.toNat_ofNat, BitVec.toNat_add] at this
    omega
  refine .mk (n := w64 1) (bundle := []) (x := { acts := 1 }) ⟨4, registers H inst s, rfl, rfl, a, b, e, ?_⟩ ⟨trivial, trivial, trivial⟩ rfl (by simp) trivial trivial trivial ?_
  · rw [← e', next]
    exact .more (y := {}) (.tick _ rfl room) (.halt _ rfl (by rw [← next]; exact a') (by rw [← next]; exact b'))
  · simp [PanZk.Zkvm.SolanaSquared.Book.Ac.after, PanZk.Zkvm.SolanaSquared.Book.Ac.words, zeroAc, PanZk.Zkvm.SolanaSquared.Book.inBlocks, PanZk.Zkvm.SolanaSquared.Book.outBlocks, chain, PanZk.Zkvm.SolanaSquared.Book.chainFrom]

/-- **So a settlement that ticks is proved**, and it does move the vault, when the two roots differ. -/
theorem a_tick_is_proved {inst : Dg} {s : L2State} (small : s.slot + 1 < 2 ^ 64) (r : RootIn H Q s) (r' : RootIn H Q { s with slot := s.slot + 1 }) (v : Vault) (at_ : v.root = rootOf H s) :
    Proved H Q π cfg be inst v { v with root := rootOf H { s with slot := s.slot + 1 } } :=
  ⟨[], [], by rw [at_]; exact a_tick_is_checked small r r', fun i h => absurd h (Nat.not_lt_zero i), rfl, rfl, (List.append_nil _).symm⟩

/-- **No proof hands an entry back to the queue**: a step after which the vault has taken in less is proved by nothing. -/
#tooth tooth_the_inbox_never_falls : ∀ {H : Comp} {Q : Asked} {P : Type} {π : Permutation} {cfg : Config} {be : Backend P} {inst : Dg} {v v' : Vault}, v'.inbox < v.inbox → ¬ Proved H Q π cfg be inst v v' := by
  rintro H Q P π cfg be inst v v' lt ⟨ds, es, -, -, i, -, -⟩
  omega

/-- And no check is shown for such a step, whatever the proof was. -/
#tooth tooth_no_check_for_it : ∀ {E : Type} [LawfulIntegralDomain E] [DecidableEq E] {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {inst : Dg} {R : Room E} {c : Check E P} {v v' : Vault},
    v'.inbox < v.inbox → ¬ Shown H Q cfg be inst R c v v' := by
  intro E _ _ H Q P cfg be inst R c v v' lt s
  have := s.inbox
  omega

end

/-! ## The stakers' rules -/

section
open PanZk.Zkvm.Samasika.Finality (toyTable toyOff toyVotes toyVotes_follow)

/-- One of four stakers is no more than a third of the stake, and the others keep the rules. -/
example : toyTable.Third toyOff ∧ PanZk.Zkvm.Samasika.Finality.Follows toyTable toyOff toyVotes := ⟨by decide, toyVotes_follow⟩
/-- All of them are more. -/
example : ¬ toyTable.Third fun _ => true := by decide

/-- **Who votes for two blocks in one round is off the rules.** -/
#tooth tooth_two_votes : ¬ PanZk.Zkvm.Samasika.Finality.Follows toyTable toyOff (⟨fun _ _ _ => true, fun _ _ _ => false⟩ : Votes Nat Nat) := by
  intro f
  exact absurd (f.prevote_once 0 0 0 1 rfl rfl rfl) (by decide)

/-- **A staker on the rules that signs a block which nothing locked breaks `SignsAhead`.** -/
#tooth tooth_signed_without_a_lock : ¬ SignsAhead (⟨fun _ => toyTable, fun _ s => s = [[7]]⟩ : Net Nat Nat) toyOff fun _ => ⟨fun _ _ _ => false, fun _ _ _ => false⟩ := by
  intro h
  obtain ⟨p, l, sp⟩ := h 0 [[7]] rfl rfl
  have none_ : ∀ q, PanZk.Zkvm.Samasika.Finality.LockedTo (⟨fun _ => toyTable, fun _ s => s = [[7]]⟩ : Net Nat Nat) (fun _ => ⟨fun _ _ _ => false, fun _ _ _ => false⟩) [] q → q = [] := fun q l => by
    cases l with
    | refl => rfl
    | step _ n => obtain ⟨w, r, -, lock, -⟩ := n; exact absurd (show toyTable.Quorum fun _ => false from lock) (by decide)
  rw [none_ p l] at sp
  exact absurd (List.eq_nil_of_suffix_nil sp) (by decide)
end

/-! ## What L1 carries out itself -/

/-- **A message that writes an account which no address of Solana has is no transaction.** -/
#tooth tooth_a_write_of_nobody : ∀ {M : Type} {r : Reading} {N : Native M} {m : M} {tx : Dg} {fee : Word} {k : Dg} {new : PanZk.Zkvm.SolanaSquared.Account}, N.carries m = some (tx, fee, [.write k none new]) → wide k ≠ 0#400 →
    ¬ RunsAsSolana r (fun _ => 0#400) N := by
  intro M r N m tx fee k new c ne h
  obtain ⟨_, _, _, _, _, _, _, each⟩ := h m _ _ _ c
  obtain ⟨_, e, -⟩ := each k none new (List.mem_singleton.2 rfl)
  exact ne e.symm

/-- L1 that carries nothing out meets it, as a vault does that takes batches of the closed book alone. -/
theorem RunsAsSolana.of_no_carries {M : Type} {r : Reading} {name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key} {N : Native M} (none_ : ∀ m, N.carries m = none) : RunsAsSolana r name N := fun m _ _ _ c => by
  rw [none_ m] at c; cases c

/-- Under a closed book, a transaction presented as a native carry cannot
produce even one ledger write. This uses the ledger's admission rule at the
actual pre-state, independently of how account names are interpreted. -/
theorem no_carried_writes {M : Type} {N : Native M} (none_ : ∀ m, N.carries m = none)
    {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config} {inst : Dg}
    {s s' : L2State} {e : PanZk.Zkvm.SolanaSquared.Exec (Evident M)} {m : M}
    (ev : e.evidence = .bytecode (.inl (.tx m)))
    (applied : PanZk.Zkvm.SolanaSquared.apply cfg (everything H Q π N inst) s (.exec e) = some s') :
    e.writes = [] := by
  classical
  rcases (PanZk.Zkvm.SolanaSquared.clear_some
    (PanZk.Zkvm.SolanaSquared.exec_clears applied).2).2.1 with empty | accepted
  · exact empty
  · rw [ev] at accepted
    obtain ⟨tx, fee, items, slot, carried, _⟩ := of_decide_eq_true accepted
    rw [none_ m] at carried
    cases carried

#assert_std_axioms RunsAsSolana.of_no_carries no_carried_writes

/-! ## The program and its life -/

/-- **A file with one byte more is not the one that Lean writes.** -/
#tooth tooth_another_file : ∀ {out : Assembled}, build = .ok out → build ≠ .ok { out with elf := out.elf.push 0 } := by
  intro out h h'
  have e := congrArg (fun x : Assembled => x.elf.size) (Except.ok.inj (h.symm.trans h'))
  simp only [ByteArray.size_push] at e
  omega

section
variable {E ι M : Type} [LawfulIntegralDomain E]

theorem last_run {S₀ : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {out : Assembled} {rs : List Past_} {c : Nat} {W : World} (l : Life S₀ K Q I Vs out rs c W) :
    (∀ r rest, rs = r :: rest → r.slot ≤ c) ∧ ∀ r r₀ rest, rs = r :: r₀ :: rest → r₀.slot ≤ c := by
  induction l with
  | deployed => exact ⟨fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  | ran _ on _ _ _ _ _ _ ih => exact ⟨fun r rest e => (by cases e; exact Nat.le_refl _), fun r r₀ rest e => (by cases e; exact Nat.le_trans (ih.1 _ _ rfl) on)⟩
  | other _ on _ _ _ _ ih => exact ⟨fun r rest e => Nat.le_trans (ih.1 r rest e) on, fun r r₀ rest e => Nat.le_trans (ih.2 r r₀ rest e) on⟩

/-- **No run is made before the last one**: that a transaction is taken at a slot is false of a slot that is over. -/
#tooth tooth_no_run_in_the_past : ∀ {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M} {r₀ : Past_} {rest : List Past_} {t : Nat} {ns : List Passed} {data : List UInt8} {after : World → Prop},
    s.runs = r₀ :: rest → t < r₀.slot → ¬ s.Does t ns data after := by
  rintro E ι M _ _ s r₀ rest t ns data after e lt ⟨W, life, -⟩
  rw [e] at life
  have := (last_run life).2 _ _ _ rfl
  omega

end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.nobody_is_genesis SolanaLift.SolanaSquared.Whole.a_tick_is_checked SolanaLift.SolanaSquared.Whole.a_tick_is_proved
