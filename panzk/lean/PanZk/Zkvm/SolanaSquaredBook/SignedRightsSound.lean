-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsOwner
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsCell

/-!
# What a run of the rights' book says
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-! ## The book -/

theorem rightsBook_anchors_ok : checkBookAnchors rightsBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem rightsBook_regions (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    ∀ src ∈ rightsBook.srcs, RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) src := by
  intro src m
  simp only [rightsBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rightsEntry_region hs
  · exact step_region_of_rights (.inl (by decide +kernel)) (by decide +kernel) (climb_region hs)
  · exact step_region_of_rights (.inr (by decide +kernel)) (by decide +kernel) (sig_region hs)
  · exact owner_region hs
  · exact rightsEnd_region hs
  · exact vector_region hs
  · exact cell_region hs hp

/-- The account of the owner with the number `i`, of the owners `os`. -/
def ownerOf (os : List RightOwner) (i : Word) : Dg := (os[i.toNat]?.map RightOwner.key).getD Dg.zero

def rowClaims (H : Comp) (P : Permutation) (tx inst : Dg) (slot : Word) (os : List RightOwner) (rs : List Row) : List Dg :=
  rs.map fun r => chain H (r.leg H P tx inst slot (ownerOf os r.who))

/-- **The rights that move in the transaction `tx`.** Its salt is their record, and its accounts are the owners `os`, the cells `rs` and the last account, and no others; the owners are the programs and then those who sign,
each group in rising order, so each is there once; an owner signed its leg, or is a program that knows of rights; each cell is good, and one of the owners has it, whose digest in the record has its change; and the changes of
each right of each home sum to zero (`runs_zero`). -/
structure Rights (H : Comp) (Q : Asked) (P : Permutation) (tx inst : Dg) (slot : Word) (os : List RightOwner) (rs : List Row) : Prop where
  opened : ∃ number up, tx = chain H (H (chain H (saltBlocks H number os rs)) up :: (os.map RightOwner.key ++ rs.map (fun r => r.key H P (ownerOf os r.who)) ++ [rightsHome H])) ∧
    Q (chain H (saltBlocks H number os rs)) up ∧ ChainIn H Q Dg.zero (saltBlocks H number os rs) ∧
    ChainIn H Q Dg.zero (H (chain H (saltBlocks H number os rs)) up :: (os.map RightOwner.key ++ rs.map (fun r => r.key H P (ownerOf os r.who)) ++ [rightsHome H]))
  owners : OwnsGood H Q tx inst slot rs 0#64 os
  few : os.length < 2 ^ 64
  rising : Rising false 0#64 os
  cells : ∀ r ∈ rs, r.who.toNat < os.length ∧ r.Good H Q P tx inst slot (ownerOf os r.who)
  sums : RightSums Dg.zero 0#64 0 rs
  some_ : rs ≠ []

def signersOf (os : List RightOwner) : List RightOwner := os.filter RightOwner.signs

/-- **What a statement of the book says.** Rights moved in the transaction `tx` (`Rights`). The claims before the chain `pre` end with the legs of the owners that are programs; from `pre` to `post` go the claims of the legs of
those that signed, of the cells, and of the last account. -/
def RightsSaid (H : Comp) (Q : Asked) (P : Permutation) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (tx prior : Dg) (slot count : Word) (os : List RightOwner) (rs : List Row), Rights H Q P tx inst slot os rs ∧
    ChainIn H Q prior (ownClaims H tx inst slot (programsOf os)) ∧ pre = chainFrom H prior (ownClaims H tx inst slot (programsOf os)) ∧
    ChainIn H Q pre (ownClaims H tx inst slot (signersOf os) ++ rowClaims H P tx inst slot os rs ++ [chain H (lastLeg H tx inst count slot)]) ∧
    post = chainFrom H pre (ownClaims H tx inst slot (signersOf os) ++ rowClaims H P tx inst slot os rs ++ [chain H (lastLeg H tx inst count slot)]) ∧
    ChainIn H Q Dg.zero (lastLeg H tx inst count slot) ∧ outs = 0#64 :: tx.words

/-- Each of the owners is good, with the changes under its number. -/
theorem OwnsGood.of_mem {tx inst : Dg} {slot : Word} {rs : List Row} {o : RightOwner} : ∀ {os : List RightOwner} {i : Word}, OwnsGood H Q tx inst slot rs i os → o ∈ os → ∃ j, o.Good H Q tx inst slot rs j
  | _ :: _, _, h, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, h.1⟩
    · exact h.2.of_mem m

/-- The programs come first. -/
theorem programs_then : ∀ {os : List RightOwner} {b : Bool} {w : Word}, Rising b w os → os = programsOf os ++ signersOf os
  | [], _, _, _ => rfl
  | o :: l, _, _, h => by
    have ih := programs_then h.2.2
    cases s : o.signs
    · rw [show programsOf (o :: l) = o :: programsOf l by simp [programsOf, s], show signersOf (o :: l) = signersOf l by simp [signersOf, s], List.cons_append, ← ih]
    · have none_ : programsOf l = [] := by
        have r := h.2.2
        rw [s] at r
        exact no_programs _ _ r
      rw [show programsOf (o :: l) = programsOf l by simp [programsOf, s], show signersOf (o :: l) = o :: signersOf l by simp [signersOf, s], none_, List.nil_append]
      rw [none_, List.nil_append] at ih
      rw [← ih]

theorem shl_four (i : Word) : i <<< 4 = BitVec.ofNat 64 (16 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem ownsAt_length (mem : Heap) : ∀ (n : Nat) (p : Word), (ownsAt mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => by simp [ownsAt, ownsAt_length mem n]

theorem rowsAt_length (mem : Heap) : ∀ (n : Nat) (p : Word), (rowsAt mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => by simp [rowsAt, rowsAt_length mem n]

theorem ownsAt_get (mem : Heap) : ∀ (n j : Nat) (p : Word), j < n → (ownsAt mem p n)[j]? = some (ownAt mem (p + BitVec.ofNat 64 (16 * j)))
  | n + 1, 0, p, _ => by simp [ownsAt]
  | n + 1, j + 1, p, h => by
    rw [ownsAt, List.getElem?_cons_succ, ownsAt_get mem n j _ (by omega), BitVec.add_assoc]
    congr 3
    rw [show 16 * (j + 1) = 16 + 16 * j by omega, BitVec.ofNat_add]

/-- **An accepted run of the book's semantics** from region `0` with status `0`: its public words say so. -/
theorem rightsBook_semantics (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (mem : Heap) (rec : SRec) (sem : BookSem rightsBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    RightsSaid H Q P (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 5).map (spineWord mem (mem rec.ret).2)) := by
  obtain ⟨some_, _, headed, salted, started, own⟩ :=
    (prove_sembook_sound rightsBook 0 rightsBook_anchors_ok sponge (rightsContracts H Q P) (rightsBook_regions hs hp) mem rec sem entry ok).2
  generalize eo : ownsAt mem (rOwnersAt mem).1 (rOwnersAt mem).2.toNat = os at own
  have len : os.length = (rOwnersAt mem).2.toNat := by rw [← eo, ownsAt_length]
  have keys : ∀ r ∈ allRows mem, ownerKey mem r.who = ownerOf os r.who := by
    intro r hr
    rw [ownerOf, ← eo, ownsAt_get mem _ _ _ (own.cells.owned r hr)]
    show recAt mem _ = recAt mem _
    rw [shl_four]
  have same : cellClaims H P mem (dgAt rec.carry 4) (allRows mem) = rowClaims H P (rTxAt mem) (dgAt rec.carry 4) (rSlotAt mem) os (allRows mem) :=
    List.map_congr_left fun r hr => by rw [keys r hr]
  have same' : cellNames H P mem (allRows mem) = (allRows mem).map fun r => r.key H P (ownerOf os r.who) :=
    List.map_congr_left fun r hr => by rw [keys r hr]
  have ends := own.cells.ends
  have cc := own.cells.claims
  have cn := own.cells.named
  rw [same, same'] at ends
  rw [same] at cc
  rw [same'] at cn
  have salt_ : rSaltAt mem = chain H (saltBlocks H (rNumberAt mem) os (allRows mem)) := own.salted.symm
  rw [salt_] at salted started
  have named := own.named
  rw [salt_] at named cn ends
  have parts := programs_then own.rising
  have claims := own.claims
  have split_ : ownClaims H (rTxAt mem) (dgAt rec.carry 4) (rSlotAt mem) os = ownClaims H (rTxAt mem) (dgAt rec.carry 4) (rSlotAt mem) (programsOf os) ++
      ownClaims H (rTxAt mem) (dgAt rec.carry 4) (rSlotAt mem) (signersOf os) := by
    conv => lhs; rw [parts]
    simp only [ownClaims, List.map_append]
  have before := own.before rfl
  rw [split_] at claims cc ends
  rw [chainFrom_append, before] at cc ends
  obtain ⟨c₁, c₂⟩ := ChainIn.append.1 claims
  rw [before] at c₂
  refine ⟨rTxAt mem, rPriorAt mem, rSlotAt mem, rCountAt mem, os, allRows mem,
    ⟨⟨rNumberAt mem, rUpAt mem, ?_, salted, ⟨headed, own.record⟩, ⟨started, ?_⟩⟩, own.good, by rw [len]; exact (rOwnersAt mem).2.isLt, own.rising,
      fun r hr => ⟨by rw [len]; exact own.cells.owned r hr, by rw [← keys r hr]; exact own.cells.good r hr⟩, own.cells.sums, ?_⟩,
    c₁, before.symm, ?_, ?_, ends.leg, ends.outs⟩
  · show _ = chainFrom H (txStart H (chain H (saltBlocks H (rNumberAt mem) os (allRows mem))) (rUpAt mem)) _
    rw [← ends.tx, chainFrom_append, chainFrom_append]; rfl
  · exact ChainIn.append.2 ⟨ChainIn.append.2 ⟨named, cn⟩, by rw [chainFrom_append]; exact ⟨ends.named, trivial⟩⟩
  · intro e
    have : (allRows mem).length = (rRowsAt mem).2.toNat := rowsAt_length mem _ _
    rw [e] at this
    exact some_ (BitVec.eq_of_toNat_eq this.symm)
  · exact ChainIn.append.2 ⟨ChainIn.append.2 ⟨c₂, cc⟩, by rw [chainFrom_append]; exact ⟨ends.asked, trivial⟩⟩
  · rw [chainFrom_append, chainFrom_append]; exact ends.root

/-- **The claim of a cell is the one of `StepRightsBook`**: at the address of its cell, the difference of its two words, and no flow. -/
theorem Row.is_movement (tx inst : Dg) (slot : Word) (o : Dg) (r : Row) :
    r.leg H P tx inst slot o = legOf tx (nar ((r.movement P o).cell.key H)) (cellCom o (r.movement P o).after) 0#64 0#64 0#64 (cellCom o (r.movement P o).before)
      (r.movement P o).cell.vk inst (r.movement P o).nonce slot := by
  unfold Row.leg Row.key Row.movement StepRightsBook.Cell.key
  dsimp only
  rw [nar_wide]
  rfl

/-- An accepted run of `rightsBook` directly establishes `OwnsGood`, `RightSums`, and `Side` bounds
on every moved cell before and after the transaction. -/
theorem rightsBook_owners_sums_sides (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem rightsBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ∃ (tx : Dg) (slot : Word) (os : List RightOwner) (rs : List Row),
      OwnsGood H Q tx (dgAt rec.carry 4) slot rs 0#64 os ∧
      RightSums Dg.zero 0#64 0 rs ∧
      ∀ r ∈ rs, Side (decide (ownerOf os r.who = r.home)) r.before ∧
        Side (decide (ownerOf os r.who = r.home)) r.after := by
  obtain ⟨tx, _, slot, _, os, rs, rights, _⟩ := rightsBook_semantics hs hp mem rec sem entry ok
  exact ⟨tx, slot, os, rs, rights.owners, rights.sums,
    fun r hr => ⟨(rights.cells r hr).2.before, (rights.cells r hr).2.after⟩⟩

#assert_std_axioms OwnsGood.of_mem programs_then rightsBook_regions rightsBook_semantics rightsBook_owners_sums_sides Row.is_movement


/-- Sum the signed changes in the actual cell claims of a single issuer
and kind. The pool's cell already counts its notes. The home column is
the liability, and all other columns together are outstanding rights. -/
def rightColumn (os : List RightOwner) (home : Dg) (kind : Word) (issuer : Bool) (rs : List Row) : Int :=
  (rs.map fun r => if r.home = home ∧ r.kind = kind ∧ decide (ownerOf os r.who = home) = issuer
    then r.after.toInt - r.before.toInt else 0).sum

theorem rightColumns (os : List RightOwner) (home : Dg) (kind : Word) (rs : List Row) :
    rightColumn os home kind true rs + rightColumn os home kind false rs = sumOf home kind rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rightColumn, sumOf, List.map_cons, List.sum_cons] at ih ⊢
    by_cases a : r.home = home <;> by_cases b : r.kind = kind <;>
      by_cases c : ownerOf os r.who = home <;> simp [a, b, c] at ih ⊢ <;> omega

/-- Nonempty example using the LP kind for epoch zero. The first owner
is the issuer and the second is the bearer. Both start at zero. -/
theorem owingPort_example :
    ∃ (os : List RightOwner) (rs : List Row) (h : Dg),
      RightSums Dg.zero 0#64 0 rs ∧ rightColumn os h (2^62) true rs = -7 ∧
      rightColumn os h (2^62) false rs = 7 := by
  let issuer : Dg := ⟨1, 0, 0, 0⟩
  let holder : Dg := ⟨2, 0, 0, 0⟩
  let owner := fun key how => RightOwner.mk key Dg.zero Dg.zero Dg.zero 0 0 0 0 how Dg.zero Dg.zero
  refine ⟨[owner issuer 0, owner holder 1],
    [⟨issuer, 2^62, 0, 7, 0, 1⟩, ⟨issuer, 2^62, 0, -7, 0, 0⟩], issuer, ?_⟩
  simp [RightSums, rightColumn, ownerOf, issuer, holder, owner] <;> decide

#assert_std_axioms rightColumns owingPort_example

/-- The issuer and holder changes come from the very record whose
terminal claim finishes the accepted run, including its chain prefix.
No state coverage invariant is needed to obtain the changes. -/
theorem rightsBook_owingPort (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (mem : Heap) (rec : SRec) (sem : BookSem rightsBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ∃ (tx : Dg) (slot count : Word) (os : List RightOwner) (rs : List Row),
      let inst := dgAt rec.carry 4
      Rights H Q P tx inst slot os rs ∧
      recAt mem (mem rec.ret).1 = chainFrom H (dgAt rec.carry 0)
        (ownClaims H tx inst slot (signersOf os) ++ rowClaims H P tx inst slot os rs ++
          [chain H (lastLeg H tx inst count slot)]) ∧
      (∀ h k, rightColumn os h k true rs = -rightColumn os h k false rs) ∧
      (∀ r ∈ rs, ownerOf os r.who = r.home →
        ∃ issued : Nat, issued < lim ∧ r.after.toInt = -(issued : Int)) := by
  obtain ⟨tx, _, slot, count, os, rs, good, _, _, _, post, _⟩ :=
    rightsBook_semantics hs hp mem rec sem entry ok
  refine ⟨tx, slot, count, os, rs, good, post, ?_, ?_⟩
  · intro h k
    have z := rightColumns os h k rs
    rw [runs_zero good.sums] at z
    omega
  intro r row home
  have side := (good.cells r row).2.after
  simp only [Side, home, decide_true, ite_true] at side
  refine ⟨_, side, ?_⟩
  have := r.after.isLt
  simp only [lim, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at side
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split <;> omega

#assert_std_axioms rightsBook_owingPort

end PanZk.Zkvm.SolanaSquared.Book
