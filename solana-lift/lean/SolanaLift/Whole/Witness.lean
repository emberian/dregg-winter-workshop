-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Fields
import SolanaLift.Vault.Enough
import Dsig.LastProof.Ext

/-!
# A world that meets all premises of the one statement

A statement whose premises nothing meets says nothing. `a_world`: on one chain, from accounts that are written down, a vault was opened over the root of a ledger in which nobody has anything, took an entry of five
lamports, and ended, by three runs of the file that Lean writes. Every field of `Supposed` holds of it. The concrete fourth run pays back the five lamports, independently of the exceptions in `holds_of_life`.

`asked` is what the statement asks for and no more: the blocks of the first ledger's commitment, and what the inputs of these runs open. With every block there is in it the statement would be true for a boring reason,
since some two have one digest.

What this world does not have is a settled batch, so of `shown`, `certified` and `carried` it says that nothing was settled and nothing carried out. A batch would need a last proof that L1 took, whose table is too large
for the kernel. The producers are a network in which nobody has made a block yet. One thing is left to whoever uses it: that the calls of the runtime cost no more than `Meter.tariff` (`Meter.Rates`). The room of last proofs may be any: `emptyRoom` is one, which
checks nothing, and the emitter's passes the same tests when it is written.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared (L2State AllHomed)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg Native Vault Moves Port Acts Since Permutation Broken rootOf StateIn RootIn ChainIn WholeIn accLeaf setLeaf mapRoot cell cell_none only only_ne w64 vaultW nar)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block ssqParams)
open PanZk.Zkvm.Samasika.Finality (toyTable toyOff)
open Dsig.Piop

set_option autoImplicit false

/-! ## What was hashed -/

/-- What the ledger's hash may be asked of in a run on the input `g0`. -/
def hashedIn (S : Runtime) (g0 : GuestMem) : Asked := fun a b =>
  ∃ m o p y, Walks S g0 m ∧ input ≤ o ∧ o < 2 ^ 41 ∧ input ≤ p ∧ wd m p = some y ∧ (a, b) ∈ openBlocks m o y.toNat

theorem heard_of {S : Runtime} {g0 : GuestMem} {Q : Asked} (h : ∀ a b, hashedIn S g0 a b → Q a b) : Heard S Q g0 := fun m w o p y o1 o2 p1 hy b hb => h _ _ ⟨m, o, p, y, w, o1, o2, p1, hy, hb⟩

/-- With fewer blocks there are fewer records that are spoken of. -/
theorem At.fewer {S : Runtime} {Q Q' : Asked} {I V x : Dg} {t : Kind} {n : Nat} (sub : ∀ a b, Q' a b → Q a b) (h : At S Q' I V t n x) : At S Q I V t n x :=
  ⟨by have := h.1; cases t <;> first | exact this | exact ⟨this.1, sub _ _ this.2⟩, h.2⟩
theorem Nowhere.fewer {S : Runtime} {Q Q' : Asked} {I k : Dg} {Vs : Dg → Prop} (sub : ∀ a b, Q' a b → Q a b) (h : Nowhere S Q I Vs k) : Nowhere S Q' I Vs k := fun V hV => ⟨(h V hV).1, fun t n a => (h V hV).2 t n (At.fewer sub a)⟩

/-- **A life is one for any fewer hashed blocks that have what its runs opened.** -/
theorem life_asked {S₀ : Runtime} {K : List UInt8 → Nat → UInt64} {Q Q' : Asked} {I : Dg} {Vs : Dg → Prop} {out : Assembled} {rs : List Past_} {c : Nat} {W : World} (sub : ∀ a b, Q' a b → Q a b) (l : Life S₀ K Q I Vs out rs c W) :
    (∀ r ∈ rs, Heard r.runtime Q' r.input) → Life S₀ K Q' I Vs out rs c W := by
  induction l with
  | deployed now sound none_ free => exact fun _ => .deployed now sound none_ fun V hV t n k a => free V hV t n k (At.fewer sub a)
  | ran _ on host V F run turn begun ih =>
    refine fun h => .ran (ih fun r hr => h r (List.mem_cons_of_mem _ hr)) on host V F run (fun wk B => ?_) begun
    have t := turn wk B
    exact ⟨t.prog, t.whole, t.keys, t.given_, t.past, fun u lv i hi no own V hV _ _ a => t.made u lv i hi no own V hV (At.fewer sub a), fun i hi s h1 h2 => Nowhere.fewer sub (t.signs i hi s h1 h2), h _ List.mem_cons_self _ wk, t.after, t.rest, t.sound⟩
  | other _ on sound owned made quiet ih => exact fun h => .other (ih h) on sound owned made fun k no => quiet k fun w => no (Nowhere.fewer sub w)

/-- The blocks of the first ledger's commitment: of a tree with nothing in it, and of the two chains over three such. -/
noncomputable def nobodysBlocks : List (Dg × Dg) :=
  treeBlocks turbo 32 (fun _ => Dg.zero) ++
    (chained turbo Dg.zero [mapRoot turbo (accLeaf turbo nobody.accounts), mapRoot turbo (setLeaf turbo nobody.done), ⟨w64 nobody.fees, w64 nobody.inbox, 0#64, 0#64⟩] ++
      chained turbo Dg.zero [nar (PanZk.Zkvm.SolanaSquared.header (PanZk.Zkvm.SolanaSquared.Book.commit turbo) nobody).accountTreeRoot, mapRoot turbo (setLeaf turbo nobody.registry), ⟨vaultW nobody.vault, w64 nobody.slot, w64 nobody.bondPool, 0#64⟩])

/-- A map with nothing in it is a tree with nothing in it. -/
theorem empty_in {Q : Asked} {f : Nat → Dg} (z : ∀ i, f i = Dg.zero) (h : ∀ b ∈ treeBlocks turbo 32 (fun _ => Dg.zero), Q b.1 b.2) : WholeIn turbo Q f := by
  have none_ : ∀ d i, only turbo 0 d f i = Dg.zero := fun d i => Classical.byContradiction fun ne => (only_ne ne).2 (z i)
  refine ⟨fun i ne => absurd (z i) ne, ?_, fun d => .of_not_two fun ⟨i, _, _, a, _⟩ => a (none_ d i)⟩
  rw [show (fun d => cell turbo 7 1 (only turbo 0 d f)) = fun _ => Dg.zero from funext fun d => cell_none (none_ d)]
  exact tree_in _ _ h

theorem nobodys_in {Q : Asked} (h : ∀ b ∈ nobodysBlocks, Q b.1 b.2) : StateIn turbo Q nobody ∧ RootIn turbo Q nobody := by
  simp only [nobodysBlocks, List.mem_append] at h
  have t := fun b hb => h b (.inl hb)
  exact ⟨⟨⟨empty_in (fun _ => rfl) t, fun _ q => by cases q⟩, ⟨empty_in (fun _ => rfl) t, fun _ q => by cases q⟩, ⟨empty_in (fun _ => rfl) t, fun _ q => by cases q⟩, fun _ q => by cases q⟩,
    chained_in fun b hb => h b (.inr (.inl hb)), chained_in fun b hb => h b (.inr (.inr hb))⟩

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
  producers := fun _ => nobodyYet

/-- In the concrete deployment every vault record has third limb seven.
This excludes all other addresses, in particular the system program, for
the requests made by the supplied history and its reclaim transaction. -/
theorem there_apart (out : Assembled) (K : List UInt8 → Nat → UInt64)
    (cost : UInt32 → VmState → Int64) (room : Room E) (reading : Reading)
    (rs : List Past_) (W : World) {k : Dg} (other : k.c ≠ 7) :
    (there (M := M) out K cost room reading rs W).Apart k :=
  nowhere K 1 other

/-- Nobody's account is no port: a vault's bytes are not there. -/
theorem no_port {P : Port} {rent : Nat} : ¬ Held P rent (firstDay vaultK).g (firstDay vaultK).a := fun h => by
  have a := h.frozen
  rw [show (firstDay vaultK).g.load .b1 (.ofNat ((firstDay vaultK).a + (aData + vFrozen))) = none by decide +kernel] at a
  cases a

variable [DecidableEq E]

/-- **There is a world that meets every premise of the one statement**, with a vault in it that ended and an entry of five lamports that no batch took. Its books and the refund in the next slot
hold even in the exceptional cases of `holds_of_life`. -/
theorem a_world {out : Assembled} (b : build = .ok out) (K : List UInt8 → Nat → UInt64) (cost : UInt32 → VmState → Int64) (rate : Meter.Rates Meter.tariff cost) (room : Room E) (reading : Reading) :
    ∃ W1 W2 W : World,
      let s : Setup E Nat M := there out K cost room reading (endingRuns K (rootOf turbo nobody) W1 W2 W) W
      Supposed s ∧ s.runs.length = 3 ∧ s.now = 4 ∧ s.checks = [] ∧ IsVault (s.world s.vault) s.program ∧
      (∃ P Bs rent more, s.Books s.world P Bs rent more ∧ P.v.frozen = true ∧
        P.v.inbox = 0 ∧ P.v.deposits[0]? = some (backK, 5) ∧ P.v.reclaimed = []) ∧
      At s.day s.asked s.program s.vault .entry 0 entryK ∧ (s.world entryK).own s.program ∧
      s.PaidBy entryK dPayer senderK ∧
      s.Does 5 (reclaimSlots s.vault entryK backK senderK) reclaimData (s.Gets backK 5 0) := by
  obtain ⟨W1, W2, W, P, Bs, rent, more, slot, D⟩ := a_vault_ends b K (silent Unit) cost (enough b K rate) (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (rootOf turbo nobody)
  let rs := endingRuns K (rootOf turbo nobody) W1 W2 W
  have three : ∀ r ∈ rs, r = ⟨W2, W, 4, (chainAt K 4).run progK, inputOf W2 progK (freezeSlots vaultK) freezeData⟩ ∨
      r = ⟨W1, W2, 2, (chainAt K 2).run progK, inputOf W1 progK (depositSlots senderK vaultK entryK) (depositData 5 Dg.zero backK)⟩ ∨
      r = ⟨firstDay, W1, 1, (chainAt K 1).run progK, inputOf firstDay progK (openSlots openerK vaultK bondK) (openTerms (rootOf turbo nobody))⟩ := fun r hr => by
    simpa only [rs, endingRuns, List.mem_cons, List.not_mem_nil, or_false] using hr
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
  have a : Supposed s :=
    { emitted := b
      program_ := (names_hold (Q := s.asked) K 1).prog
      one := fun _ h => (names_hold K 1).one h
      system := there_apart (M := M) out K cost room reading rs W (k := Dg.zero) (by decide)
      life := life_asked (fun _ _ _ => trivial) D.life fun r hr => heard_of fun x y h => .inr (.inl ⟨r, hr, h⟩)
      few := by show 3 < _; decide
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
      indexed := fun r hr P P' t m => absurd m (rests r hr P P' t)
      carried := fun _ _ _ _ c => by cases c
      third := fun _ => by show toyTable.Third toyOff; decide
      votes := fun _ => ⟨fun _ _ _ _ _ h _ => absurd h Bool.false_ne_true, fun _ _ _ _ h => absurd h Bool.false_ne_true, fun _ _ _ _ _ _ _ h _ _ => absurd h Bool.false_ne_true⟩
      signs := fun _ _ _ h => h.elim }
  obtain ⟨W4, life4, -, y, y', -, hy, hy', paid⟩ := D.reclaim b cost (enough b K rate)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨W1, W2, W, a, rfl, rfl, rfl, D.ended,
    ⟨P, Bs, rent, more, D.booksFor s.asked, D.frozen.1, D.untaken⟩, entryK_at K 1,
    D.record.1, D.record.2.2, W4, life_asked (fun _ _ _ => trivial) life4 ?_, y, y', hy, hy', paid⟩
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact heard_of fun _ _ q => .inr (.inr q)
  · exact heard_of fun _ _ q => .inr (.inl ⟨r, hr, q⟩)

end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.there_apart SolanaLift.SolanaSquared.Whole.a_world
