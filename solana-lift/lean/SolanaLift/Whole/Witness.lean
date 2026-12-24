-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Fields
import SolanaLift.Vault.Witness
import Dsig.LastProof.Ext

/-!
# A world that meets all premises of the one statement

A statement whose premises nothing meets says nothing. `a_world`: on one chain, from accounts that are written down, a vault was opened over the root of a ledger in which nobody has anything, took an entry of five
lamports, and ended, by three runs of the file that Lean writes. Every field of `Assumes` holds of it, and `solana_squared_holds` then says of that world that the five go back, by one transaction.

`asked` is what the statement asks for and no more: the blocks of the first ledger's commitment, and what the inputs of these runs open. With every block there is in it the statement would be true for a boring reason,
since some two have one digest.

What this world does not have is a settled batch, so of `shown`, `certified` and `carried` it says that nothing was settled and nothing carried out. A batch would need a last proof that L1 took, whose table is too large
for the kernel. The producers are a network in which nobody has made a block yet. One thing is left to whoever uses it: that a machine has units enough (`Enough`). The room of last proofs may be any: `emptyRoom` is one, which
checks nothing, and the emitter's passes the same tests when it is written.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared (L2State AllHomed)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg Native Vault Moves Port Acts Since Permutation Broken rootOf StateIn RootIn TreeIn ChainIn depth accLeaf setLeaf treeRoot w64 vaultW nar slotOf)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block ssqParams)
open PanZk.Zkvm.Samasika.Finality (toyTable toyOff)
open Dsig.Piop

set_option autoImplicit false

/-! ## What was hashed -/

/-- What the ledger's hash may be asked of in a run on the input `g0`. -/
def hashedIn (S : Runtime) (g0 : GuestMem) : Asked := fun a b =>
  ∃ m o p y, Walks S g0 m ∧ input ≤ o ∧ o < 2 ^ 41 ∧ input ≤ p ∧ wd m p = some y ∧ (a, b) ∈ openBlocks m o (slotOf (blockAt m o 0)) y.toNat

theorem heard_of {S : Runtime} {g0 : GuestMem} {Q : Asked} (h : ∀ a b, hashedIn S g0 a b → Q a b) : Heard S Q g0 := fun m w o p y o1 o2 p1 hy b hb => h _ _ ⟨m, o, p, y, w, o1, o2, p1, hy, hb⟩

/-- **A life is one for any list of hashed blocks that has what its runs opened.** -/
theorem life_asked {S₀ : Runtime} {K : List UInt8 → Nat → UInt64} {Q Q' : Asked} {I : Dg} {Vs : Dg → Prop} {out : Assembled} {rs : List Past_} {c : Nat} {W : World} (l : Life S₀ K Q I Vs out rs c W) :
    (∀ r ∈ rs, Heard r.runtime Q' r.input) → Life S₀ K Q' I Vs out rs c W := by
  induction l with
  | deployed now sound none_ free => exact fun _ => .deployed now sound none_ free
  | ran _ on host V F run turn begun ih =>
    refine fun h => .ran (ih fun r hr => h r (List.mem_cons_of_mem _ hr)) on host V F run (fun wk B => ?_) begun
    have t := turn wk B
    exact ⟨t.prog, t.whole, t.keys, t.given_, t.past, t.made, t.signs, h _ List.mem_cons_self _ wk, t.after, t.rest, t.sound, t.certified⟩
  | other _ on sound owned made quiet ih => exact fun h => .other (ih h) on sound owned made quiet

/-- The blocks of the first ledger's commitment. -/
def nobodysBlocks : List (Dg × Dg) :=
  treeBlocks turbo depth (accLeaf turbo nobody.accounts) ++ (treeBlocks turbo depth (setLeaf nobody.done) ++ (treeBlocks turbo depth (setLeaf nobody.registry) ++
    (chained turbo Dg.zero [treeRoot turbo depth (accLeaf turbo nobody.accounts), treeRoot turbo depth (setLeaf nobody.done), ⟨w64 nobody.fees, w64 nobody.inbox, 0#64, 0#64⟩] ++
      chained turbo Dg.zero [nar (PanZk.Zkvm.SolanaSquared.header (PanZk.Zkvm.SolanaSquared.Book.commit turbo) nobody).accountTreeRoot, treeRoot turbo depth (setLeaf nobody.registry), ⟨vaultW nobody.vault, w64 nobody.slot, w64 nobody.bondPool, 0#64⟩])))

theorem nobodys_in {Q : Asked} (h : ∀ b ∈ nobodysBlocks, Q b.1 b.2) : StateIn turbo Q nobody ∧ RootIn turbo Q nobody := by
  simp only [nobodysBlocks, List.mem_append] at h
  exact ⟨⟨⟨tree_in _ _ fun b hb => h b (.inl hb), fun _ q => by cases q⟩, tree_in _ _ fun b hb => h b (.inr (.inl hb)), tree_in _ _ fun b hb => h b (.inr (.inr (.inl hb))), fun _ q => by cases q⟩,
    chained_in fun b hb => h b (.inr (.inr (.inr (.inl hb)))), chained_in fun b hb => h b (.inr (.inr (.inr (.inr hb))))⟩

/-! ## What an account's bytes say of its port -/

section
variable {P P' : Port} {rent rent' : Nat} {g : GuestMem} {a : Nat}

theorem word_one {o m n : Nat} (h : ∃ x, dw g a o = some x ∧ x.toNat = m) (h' : ∃ x, dw g a o = some x ∧ x.toNat = n) : m = n := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨y, h3, h4⟩ := h'
  cases h1.symm.trans h3; exact h2.symm.trans h4

theorem held_root (h : Held P rent g a) (h' : Held P' rent' g a) : P.v.root = P'.v.root := by
  obtain ⟨x, h1, h2⟩ := h.root
  obtain ⟨y, h3, h4⟩ := h'.root
  exact h2.symm.trans ((dg4_congr fun i hi => Option.some.inj ((h1 i hi).symm.trans (h3 i hi))).trans h4)

theorem held_frozen (h : Held P rent g a) (h' : Held P' rent' g a) : P.v.frozen = P'.v.frozen := by
  have e := Option.some.inj (h.frozen.symm.trans h'.frozen)
  revert e
  cases P.v.frozen <;> cases P'.v.frozen <;> decide
end

/-- **An instruction that did not settle in this slot moves neither the root, nor the inbox, nor the exits.** -/
theorem idle {M : Type} {H : PanZk.Zkvm.SolanaSquared.Book.Comp} {Q : Asked} {N : Native M} {vault : Dg} {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') (ne : p'.v.settledAt ≠ now) : ¬ Moved p.v p'.v := by
  refine fun m => m ?_
  cases h with
  | send => exact ⟨rfl, rfl, rfl⟩
  | settle => exact absurd rfl ne
  | rest _ v' mv => cases mv <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd rfl ne

/-! ## Producers who have made nothing yet -/

/-- The certified block is the first one, and one slot is over, in which nobody had a block to make. -/
def nobodyYet : Producers where
  name := fun _ => Dg.zero
  seed := Dg.zero
  stakes := Dg.zero
  wins := ⟨fun _ => false, fun _ => false, fun _ => false, fun _ h => h⟩
  upto := 1
  forks := fun _ _ _ => ⟨Dg.zero, [], [], []⟩
  Q := fun _ _ => False
  run :=
    { chain := fun l => l = [], ruled := fun _ => false, shown := fun _ => False, delay_pos := by decide
      tail := fun h => by cases h
      later := fun h => by cases h
      ruled_chain := fun h => by cases h
      ruled_nil := rfl
      ruled_before := fun h => by cases h
      on_rules := fun h => by cases h
      off_rules := fun h => by cases h
      one := fun h => by cases h
      made := fun _ _ _ h => by cases h
      cert := [], from_ := 1, cert_chain := rfl, cert_before := by decide
      built := fun h => by cases h }
  drawn :=
    { linked := fun {c} h => by
        have : c = [] := h.elim (fun h => by simpa [PanZk.Zkvm.Samasika.Finality.CertifiedRun.after] using h) False.elim
        subst this; exact trivial
      sorted := fun {c} h => by
        have : c = [] := h.elim (fun h => by simpa [PanZk.Zkvm.Samasika.Finality.CertifiedRun.after] using h) False.elim
        subst this; exact trivial
      names := fun _ h => h.elim
      seeded := fun _ _ _ _ _ _ _ h => h.elim }
  records :=
    { sound := fun h => by rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
      follows := fun {c} h => by
        have : c = [] := h.elim (fun h => by simpa [PanZk.Zkvm.Samasika.Finality.CertifiedRun.after] using h) False.elim
        subst this
        exact ⟨rfl, trivial, by decide, trivial, fun _ h => by cases h⟩
      hashed := fun _ _ _ => ⟨trivial, trivial, fun _ h => by cases h⟩ }
  start := 0
  late := by decide
  soon := by decide
  pivots := fun u _ h => by omega
  floor := fun j _ h => by
    have : 0 < ssqParams.subWindowSlots := ssqParams.subWindowSlots_pos
    have e : (j + ssqParams.forkSubWindows + 1) * ssqParams.subWindowSlots ≤ 1 := h
    have : 2 ≤ ssqParams.subWindowSlots := by decide
    have := Nat.le_mul_of_pos_left ssqParams.subWindowSlots (show 0 < j + ssqParams.forkSubWindows + 1 by omega)
    omega

/-- L1 has carried out nothing. -/
def silent (M : Type) : Native M where
  signs := fun _ _ => false
  vk := fun _ => Dg.zero
  made := fun _ => false
  runs := fun _ _ => none
  satisfied := fun _ _ _ _ => false
  admitted := fun _ _ => false
  cell := fun _ => Dg.zero
  consentTo := fun _ => 0#400
  stuck := fun _ _ _ _ _ _ => false
  proves := fun _ _ => false
  carries := fun _ => none
  ordered := fun _ => none

/-! ## A room of last proofs -/

/-- **A room without programs**, over the field that the last proof is over. -/
def emptyRoom : Room Dsig.LastProof.Ext.Ext where
  progs := []
  circuit := { rows := #[PanZk.Zkvm.LastProofSteps.rowZero], k := 10, words := #[], base := 32, consts := [], hints := [], stmt := [], stmtRow := 0, header := 0, wiring := [], wiringRow := 0 }
  hashing := {}
  closed := true
  checked := by kernel_decide
  hashed := by kernel_decide
  placed := by kernel_decide
  size := 82
  large := by decide
  distinct := fun a b ha hb => Dsig.LastProof.Ext.natToRing_inj a b (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide))

/-! ## The world -/

section
variable {E M : Type} [LawfulIntegralDomain E]

/-- The chain of `Vault/Witness` in the slot `t`. -/
noncomputable def runtimeAt (K : List UInt8 → Nat → UInt64) (t : Nat) : Runtime := (chainAt K (.ofNat t)).run progK

/-- **What was hashed**: the first ledger's commitment, what the runs opened, and what one more transaction opens, by which the entry goes back. -/
def onlyThese (K : List UInt8 → Nat → UInt64) (rs : List Past_) (W : World) : Asked := fun a b =>
  (a, b) ∈ nobodysBlocks ∨ (∃ r ∈ rs, hashedIn r.runtime r.input a b) ∨ hashedIn (runtimeAt K 5) (inputOf W progK (reclaimSlots vaultK entryK backK senderK) reclaimData) a b

/-- The deployment: the program at its address, one vault, the runs `rs` up to the accounts `W`; four stakers of whom one is off the rules, who have certified nothing. -/
noncomputable def there (out : Assembled) (K : List UInt8 → Nat → UInt64) (cost : UInt32 → VmState → Int64) (room : Room E) (reading : Reading) (rs : List Past_) (W : World) : Setup E Nat M where
  file := out
  program := progK
  day := runtimeAt K 1
  vaults := (· = vaultK)
  vault := vaultK
  runs := rs
  now := 4
  world := W
  later := runtimeAt K
  machine t := handlerOf (runtimeAt K t) cost
  rate := 3480
  years := 0x4000000000000000
  keccak := K
  asked := onlyThese K rs W
  instance_ := Dg.zero
  queue := []
  reads := silent M
  name := fun _ => 0#400
  reading := reading
  native := silent Unit
  perm := id
  room := room
  checks := []
  net := ⟨fun _ => toyTable, fun _ _ => False⟩
  off := toyOff
  votes := fun _ => ⟨fun _ _ _ => false, fun _ _ _ => false⟩
  stateOf := fun _ => Dg.zero
  producers := nobodyYet

/-- Nobody's account is no port: a vault's bytes are not there. -/
theorem no_port {P : Port} {rent : Nat} : ¬ Held P rent (firstDay vaultK).g (firstDay vaultK).a := fun h => by
  have a := h.frozen
  rw [show (firstDay vaultK).g.load .b1 (.ofNat ((firstDay vaultK).a + (aData + vFrozen))) = none by decide +kernel] at a
  cases a

variable [DecidableEq E]

/-- **There is a world that meets every premise of the one statement**, with a vault in it that ended and an entry of five lamports that no batch took. In it `solana_squared_holds` says that the five go back by one transaction
in the next slot; or two inputs among `onlyThese`, or of a claim, have one digest. No proof was taken, so none was lucky. -/
theorem a_world {out : Assembled} (b : build = .ok out) (K : List UInt8 → Nat → UInt64) (cost : UInt32 → VmState → Int64) (enough : Enough out fun t => handlerOf ((chainAt K t).run progK) cost) (room : Room E) (reading : Reading) :
    ∃ s : Setup E Nat M, Assumes s ∧ s.file = out ∧ s.runs.length = 3 ∧ s.checks = [] ∧ IsVault (s.world s.vault) s.program ∧
      (Broken turbo s.asked ∨ Met s.day s.keccak s.asked s.program s.runs ∨ s.Does 5 (reclaimSlots s.vault entryK backK senderK) reclaimData (s.Gets backK 5 0)) := by
  obtain ⟨W1, W2, W, P, Bs, rent, more, slot, D⟩ := a_vault_ends b K (silent Unit) cost enough (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (rootOf turbo nobody)
  obtain ⟨rs, ers⟩ : ∃ rs : List Past_, rs = [⟨W2, W, 4, (chainAt K 4).run progK, inputOf W2 progK (freezeSlots vaultK) freezeData⟩,
    ⟨W1, W2, 2, (chainAt K 2).run progK, inputOf W1 progK (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)⟩,
    ⟨firstDay, W1, 1, (chainAt K 1).run progK, inputOf firstDay progK (openSlots openerK vaultK bondK) (openTerms (rootOf turbo nobody))⟩] := ⟨_, rfl⟩
  have life := D.life
  rw [← ers] at life
  have three : ∀ r ∈ rs, r = ⟨W2, W, 4, (chainAt K 4).run progK, inputOf W2 progK (freezeSlots vaultK) freezeData⟩ ∨
      r = ⟨W1, W2, 2, (chainAt K 2).run progK, inputOf W1 progK (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)⟩ ∨
      r = ⟨firstDay, W1, 1, (chainAt K 1).run progK, inputOf firstDay progK (openSlots openerK vaultK bondK) (openTerms (rootOf turbo nobody))⟩ := fun r hr => by
    rw [ers] at hr
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr
  obtain ⟨iv1, window, gap, rent1, more1, bk1⟩ := D.opened
  obtain ⟨iv2, P2, Bs2, rent2, more2, bk2, at2⟩ := D.sent
  let s : Setup E Nat M := there out K cost room reading rs W
  -- No run settled anything.
  have rests : ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → ¬ Moved P.v P'.v := fun r hr Pa Pb ⟨Ba, Bb, ra, rb, mo, ps, ba, bb, act⟩ => by
    refine fun mv => idle act (fun e => ?_) mv
    rcases three r hr with rfl | rfl | rfl
    · have := word_one bb.held.settled D.books.held.settled
      have e : Pb.v.settledAt = 4 := e
      rw [e, D.frozen.2] at this; exact absurd this (by decide)
    · have := word_one bb.held.settled bk2.held.settled
      have e : Pb.v.settledAt = 2 := e
      rw [e, at2] at this; exact absurd this (by decide)
    · exact no_port ba.held
  have first := nobodys_in (Q := s.asked) fun b hb => .inl hb
  have a : Assumes s :=
    { emitted := b
      program_ := (names_hold K 1).prog
      one := fun _ h => (names_hold K 1).one h
      system := nowhere K 1 (by decide)
      life := life_asked life fun r hr => heard_of fun x y h => .inr (.inl ⟨r, hr, h⟩)
      few := by show rs.length < _; rw [ers]; show 3 < _; decide
      soon := by show 4 < _; decide
      accounts := D.all
      up := fun t _ small => by
        have e : (UInt64.ofNat t).toNat = t := by rw [UInt64.toNat_ofNat']; omega
        refine ⟨?_, run_serves, run_pays, run_rents⟩
        have h := host_at K cost (.ofNat t)
        rwa [e] at h
      genesis := fun r hr was is => by
        rcases three r hr with rfl | rfl | rfl
        · exact absurd iv2 was
        · exact absurd iv1 was
        · exact ⟨nobody, nobody_is_genesis first.1 first.2, fun P' _ _ _ bk => held_root bk.held bk1.held⟩
      shown := fun r hr P P' t m => absurd m (rests r hr P P' t)
      certified := fun r hr P P' t m => absurd m (rests r hr P P' t)
      carried := fun _ _ _ _ c => by cases c
      third := fun _ => by show toyTable.Third toyOff; decide
      votes := fun _ => ⟨fun _ _ _ _ _ h _ => absurd h Bool.false_ne_true, fun _ _ _ _ h => absurd h Bool.false_ne_true, fun _ _ _ _ _ _ _ h _ _ => absurd h Bool.false_ne_true⟩
      signs := fun _ _ _ h => h.elim }
  refine ⟨s, a, rfl, by show rs.length = 3; rw [ers]; rfl, rfl, D.ended, ?_⟩
  rcases solana_squared_holds a with (h | h | ⟨c, hc, -⟩ | ⟨_, _, _, _, _, _, _, v, v', p, q, no⟩) | h
  · exact .inl h
  · exact .inr (.inl h)
  · cases hc
  · exact absurd ((names_hold K 1).two v v' p q) no
  -- The port that the statement gives has what the record says.
  obtain ⟨P', Bs', rent', more', first_, g, l, acts, bk, -, -, -, gets⟩ := h D.ended
  have o := gets 5 (by show 4 ≤ 5; decide) (by decide)
  obtain ⟨own, kind, paid⟩ := D.record
  obtain ⟨-, r1⟩ := (D.books.recs entryK).says (entryK_at K 1) own
  obtain ⟨-, r2⟩ := (bk.recs entryK).says (entryK_at K 1) own
  obtain ⟨y1, n1, i1, w1, z1, v1, e1⟩ := EntryRec.back r1
  obtain ⟨y2, n2, i2, w2, z2, v2, e2⟩ := EntryRec.back r2
  have same : P'.v.deposits[0]? = some (backK, 5) := by
    rw [i2, ← D.untaken.2.1, i1, dg4_congr fun j hj => Option.some.inj ((w2 j hj).symm.trans (w1 j hj)), ← e2, ← e1]
    cases v1.symm.trans v2; rfl
  refine .inr (.inr (o.entry ((held_frozen bk.held D.books.held).trans D.frozen.1) 0 backK 5 entryK senderK ?_ same (EntryRec.fresh r2) (entryK_at K 1) (by show (W entryK).w dKind ≠ _; rw [kind]; decide) paid
    (nowhere K 1 (by decide)) (nowhere K 1 (by decide)) ⟨?_, heard_of fun x y h => .inr (.inr h)⟩))
  · rw [word_one bk.held.inbox D.books.held.inbox, D.untaken.1]; exact Nat.le_refl _
  · exact enough 5 W (reclaimSlots vaultK entryK backK senderK) reclaimData Life.opReclaim (reclaim_allowed fun k => (D.all k).1) (by rw [reclaim_slots]; decide) (by decide) (by decide) rfl
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.a_world
