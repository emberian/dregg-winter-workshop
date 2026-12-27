-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims
import SolanaLift.SolanaSquared.MainnetEvalCreditNative
import SolanaLift.SolanaSquared.MainnetEvalCreditCall
import SolanaLift.SolanaSquared.MainnetEvalCreditAccount

/-!
# Recipient credit for a claimed settlement exit

The claim names a token authority. The account at slot 2 holds the tokens
and need not have that address. For direct positive classic token exits,
the claim selects a successful TransferChecked with the leaf's exact
amount and decimals. OwnerCalls supplies input certificates for the
ordinary deployed owner path. Room in the destination turns its 64-bit
addition into a natural-number equality.

PaidAt.credit consumes the PaidAt of settled_claim. The path collision
alternative concerns identification of the exit. It does not weaken the
statement of what the invocation paid. PaidAt.native_credit needs no SPL
evidence. Both results exclude the settler sentinel and call exits.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Vault SolanaLift.Vault.Clean
open SolanaLift.Vault.Clean.Credit SolanaLift.Vault.Clean.ClaimPath
open SolanaLift.Ran.Credit (OwnerCalls Reached)
open PanZk.Zkvm.SolanaSquared (Action)
open PanZk.Zkvm.SolanaSquared.Book
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- The three restrictions on the kind of exit, and the amount for which
the vault actually invokes the token program. -/
structure DirectToken (x : ExitV3) : Prop where
  direct : x.recipient ≠ settlerSentinel
  value : x.callHash = Dg.zero
  token : x.mint ≠ Dg.zero
  positive : x.amount.toNat ≠ 0

variable {c : Ran.Course} {n D l : Nat} {A L : Nat → Nat} {g₀ g m : GuestMem}

/-- Without any owner-path, balance or postcondition premise, the actual
dispatch reaches a successful classic tag-12 call on the stated bytes. -/
theorem claim_reached (T : AccountScan.Calls c.runtime) (B : Began g₀ g n A L D l)
    (r : Dispatched c.runtime g m opClaimExit) (classic : Classic g A)
    (kind : DirectToken (shown g D)) (o : c.Older) (cl : c.Clean) (care : c.Careful) :
    n = 8 ∧ Destination g A (shown g D) ∧ Reached c (shown g D) := by
  obtain ⟨count,_,_,h⟩ := claim_site T B (r.claim_vault T.tidy.tidy B) r classic
    kind.direct kind.value kind.token kind.positive
  exact ⟨count,h.destination,h.site.reached o cl care⟩

/-- From the same dispatch and the deployed callee's input certificate to
the balance in the handler's final memory, after any outbox closure. -/
theorem claim_credit (T : AccountScan.Calls c.runtime) (B : Began g₀ g n A L D l)
    (r : Dispatched c.runtime g m opClaimExit) (classic : Classic g A)
    (kind : DirectToken (shown g D)) (o : c.Older) (cl : c.Clean) (care : c.Careful)
    (owner : OwnerCalls c) (room : tokensOf g (A 2) + (shown g D).amount.toNat < 2^64) :
    n = 8 ∧ Reached c (shown g D) ∧ Credited g m A (shown g D) := by
  obtain ⟨count,a,b,h⟩ := claim_site T B (r.claim_vault T.tidy.tidy B) r classic
    kind.direct kind.value kind.token kind.positive
  obtain ⟨x,y,hx,hy,sum,frame⟩ := h.site.credit o cl care owner
  have old : wd g (A 2 + (aData + tkAmount)) = some x :=
    (h.before _ (by decide)).symm.trans hx
  have new : wd m (A 2 + (aData + tkAmount)) = some y :=
    (h.after _ (by decide)).trans hy
  have still (i : Nat) (hi : i < 8) :
      wd m (A 2 + (aData + 8*i)) = wd g (A 2 + (aData + 8*i)) := by
    have mem : aData + 8*i ∈ fields := List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    exact (h.after _ mem).trans ((frame _ hi).trans (h.before _ mem))
  have key (off : Nat) (ho : off = tkMint ∨ off = tkOwner) :
      dgOf m (.ofNat (A 2 + (aData + off))) = dgOf g (.ofNat (A 2 + (aData + off))) := by
    apply Life.dg4_congr
    intro i hi
    have top := B.walked.walk.top 2 (by omega)
    have lo := B.walked.walk.low 2 (by omega)
    have := B.walked.high
    have slice : ∃ j, j < 8 ∧ off + 8*i = 8*j := by
      rcases ho with rfl | rfl
      · exact ⟨i,by omega,Nat.zero_add _⟩
      · exact ⟨4+i,by omega,by unfold tkOwner; omega⟩
    obtain ⟨j,hj,idx⟩ := slice
    obtain ⟨w,hw⟩ := there_before (p := A 2 + (aData + 8*j)) B.flat old
      (by unfold aData tkAmount; omega) (by omega) (by unfold tkAmount; omega)
    rw [ofNat_add, Nat.add_assoc, Nat.add_assoc aData, idx, wAt_load B.flat hw,
      wAt_load h.flat ((still j hj).trans hw)]
  refine ⟨count,h.site.reached o cl care,h.destination,
    (key _ (.inl rfl)).trans h.destination.mint,
    (key _ (.inr rfl)).trans h.destination.recipient,?_⟩
  unfold tokensOf at room ⊢
  rw [AccountScan.num_of old] at room
  rw [AccountScan.num_of old, AccountScan.num_of new, sum, Nat.mod_eq_of_lt room]

section
variable {H : Comp} {v : Dg} {es : List Crossing} {acts : List (Action Seal)}

/-- On a nonzero mint the crossing is a token crossing. Its kind word
is recoverable from the decimals and the tag. -/
private theorem token_leaf (y : Crossing) (h : (exitLeaf y).mint ≠ Dg.zero) :
    y.token = true ∧ (exitLeaf y).recipient = y.to ∧ (exitLeaf y).mint = y.data ∧
    (exitLeaf y).amount = y.n ∧ tokenKind (exitLeaf y).decimals = y.kind := by
  have tk : y.token = true := by
    apply Classical.byContradiction
    intro no
    apply h
    rw [exitLeaf,ite_eq_right no]
    split <;> rfl
  rw [exitLeaf,ite_eq_left tk]
  refine ⟨tk,rfl,rfl,rfl,?_⟩
  change tokenKind (y.kind >>> 8) = y.kind
  have low : y.kind &&& 0xff#64 = kToken := Crossing.token_iff.mp tk
  rw [tokenKind,← low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases lt : i < 8
  · have mask : (0xff#64).getLsbD i = true :=
      (by decide : ∀ j, j < 8 → (0xff#64).getLsbD j = true) i lt
    simp [lt,mask]
  · simp [lt, hi, show 8 + (i - 8) = i by omega]
    exact fun bit _ => bit

/-- Agreement with the crossing at the receipt's index, including the
kernel asset derived from its mint and decimals. -/
def TokenAt (H : Comp) (g m : GuestMem) (A : Nat → Nat) (D : Nat) (v : Dg)
    (es : List Crossing) (acts : List (Action Seal)) : Prop :=
  let i := index g D
  let x := shown g D
  (∃ y, es[i]? = some y ∧ exitLeaf y = x ∧ y.token = true ∧
    (acts.flatMap exitsOf)[i]? = some (mintAsset H (tokenKind x.decimals) x.mint, x.amount.toNat) ∧
    authorityOf m (A 2) = y.to ∧ mintOf m (A 2) = y.data ∧
    tokensOf m (A 2) = tokensOf g (A 2) + y.n.toNat) ∨
  ExitPath.Collision keccakF24 v (es.map exitLeaf) i x (sibling g D)

private theorem identify_token (paid : PaidAt H g D v es acts) (kind : DirectToken (shown g D))
    (credit : Credited g m A (shown g D)) : TokenAt H g m A D v es acts := by
  rcases paid with ⟨y,hy,e,movement⟩ | hit
  · obtain ⟨tk,to,mint,amt,dec⟩ := token_leaf y (by rw [e]; exact kind.token)
    rw [e] at to mint amt dec
    refine .inl ⟨y,hy,e,tk,?_,credit.finalOwner.trans to,credit.finalMint.trans mint,?_⟩
    · rw [movement, Crossing.pays, ite_eq_left tk, dec, mint, amt]
    · rw [credit.balance, amt]
  · exact .inr hit

theorem PaidAt.credit (paid : PaidAt H g D v es acts)
    (T : AccountScan.Calls c.runtime) (B : Began g₀ g n A L D l)
    (r : Dispatched c.runtime g m opClaimExit) (classic : Classic g A)
    (kind : DirectToken (shown g D)) (o : c.Older) (cl : c.Clean) (care : c.Careful)
    (owner : OwnerCalls c) (room : tokensOf g (A 2) + (shown g D).amount.toNat < 2^64) :
    Reached c (shown g D) ∧ Credited g m A (shown g D) ∧ TokenAt H g m A D v es acts := by
  obtain ⟨_,reached,credit⟩ := claim_credit T B r classic kind o cl care owner room
  exact ⟨reached,credit,identify_token paid kind credit⟩

theorem PaidAt.native_credit {S : Runtime} (paid : PaidAt H g D v es acts)
    (T : AccountScan.Calls S) (B : Began g₀ g n A L D l)
    (r : Dispatched S g m opClaimExit) (direct : (shown g D).recipient ≠ settlerSentinel)
    (value : (shown g D).callHash = Dg.zero) (sol : (shown g D).mint = Dg.zero) :
    NativeCredit g m A (shown g D) ∧
    ((∃ y, es[index g D]? = some y ∧ exitLeaf y = shown g D ∧
      (acts.flatMap exitsOf)[index g D]? = some (y.pays H) ∧ NativeCredit g m A (exitLeaf y)) ∨
    ExitPath.Collision keccakF24 v (es.map exitLeaf) (index g D) (shown g D) (sibling g D)) := by
  have credit := claim_native T B (r.claim_vault T.tidy.tidy B) r direct value sol
  refine ⟨credit,?_⟩
  rcases paid with ⟨y,hy,e,pay⟩ | hit
  · exact .inl ⟨y,hy,e,pay,by rw [e]; exact credit⟩
  · exact .inr hit
end

/-- Read an OP_CLAIM_EXIT event in a custody history. The witness includes
the dispatched handler and its turn, so the very same parameters can be
used for SameOutbox and settled_claim. A token exit gives the addressed
before/after accounts and the indexed result for each such PaidAt. -/
theorem CleanAssumes.claim_credit {ι M : Type} {d : Deployment Ext ι M}
    {x : Ran.Event} (a : CleanAssumes d) (hx : x ∈ d.history)
    (op : WalkedOpcode x.past opClaimExit) :
    ∃ g m n A L D l, Began x.past.input g n A L D l ∧
      Turn d.setup.day x.course.runtime d.setup.keccak d.setup.program d.setup.vaults
        d.setup.asked x.past.before x.past.after g m n A D l ∧
      Dispatched x.course.runtime g m opClaimExit ∧
      (Classic g A → DirectToken (shown g D) →
        n = 8 ∧ Destination g A (shown g D) ∧ Reached x.course (shown g D) ∧
          (OwnerCalls x.course → tokensOf g (A 2) + (shown g D).amount.toNat < 2^64 →
            let k := Ran.keyOfDg (keyOf_ g A 2)
            TokenCredit (Ran.look x.course.table x.bank k) (Ran.look x.course.done.txn x.bank k)
              (shown g D) ∧
            ∀ {H v es acts}, PaidAt H g D v es acts → TokenAt H g m A D v es acts)) ∧
      ((shown g D).recipient ≠ settlerSentinel → (shown g D).callHash = Dg.zero →
        (shown g D).mint = Dg.zero → NativeCredit g m A (shown g D)) := by
  have hr : x.past ∈ d.setup.runs := List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨g,m,n,A,L,D,l,_,B,turn,r⟩ := a.handler_of_opcode hr (op := opClaimExit) (by decide) op
  have T : AccountScan.Calls x.course.runtime := a.calls hr
  have v := r.claim_vault T.tidy.tidy B
  refine ⟨g,m,n,A,L,D,l,B,turn,r,?_,claim_native T B v r⟩
  intro classic kind
  obtain ⟨fc,tk,ok⟩ := a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) x hx
  have careful := Ran.clean_careful fc tk ok
  obtain ⟨count,dst,reach⟩ := claim_reached T B r classic kind fc.older fc.clean careful
  refine ⟨count,dst,reach,?_⟩
  intro owner room
  subst n
  obtain ⟨_,_,paid⟩ := Whole.claim_credit T B r classic kind fc.older fc.clean careful owner room
  have sizes := claim_length T B v r kind.direct kind.value kind.token
  exact ⟨token_table a hx turn (by decide) B.flat sizes kind.positive paid,
    fun agree => identify_token agree kind paid⟩

#assert_std_axioms claim_reached claim_credit PaidAt.credit PaidAt.native_credit CleanAssumes.claim_credit
end SolanaLift.SolanaSquared.Whole
