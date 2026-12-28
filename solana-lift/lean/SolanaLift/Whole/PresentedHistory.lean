-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CheckHistory
import SolanaLift.Whole.CommitteeMovement

/-!
# Presenting a check from the settlement history

The verifier archive supplies a receipt and identifies its check with the
statement and crossings in the account history. The handler supplies the
root reads, the two chain digests and a commitment to the instance and
key list. The archive must also describe the claims and ledger effects.
For deposits only amounts are compared. Refund and destination keys can
be different. The amounts in this comparison are native amounts.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle SolanaLift.Vault.Kit
open Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Port Dg Discharge NextDeposits chain inBlocks outBlocks ChainIn amt)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
variable {ι M : Type} {s : Setup Ext ι M}

/-- The remaining ledger side of a verifier receipt for two ports. -/
structure Setup.LedgerEffects (s : Setup Ext ι M) (c : Check Ext (Evident M)) (u v : Port) : Prop where
  claims : dgIn c.stmt atClaims = chain turbo (c.shows_.map (Discharge.claim turbo s.instance_))
  none_ : s.room.closed = true → c.shows_ = []
  good : c.shows_.all (Discharge.ok (H := turbo) s.be) = true
  hashed : ∀ d ∈ c.shows_, d.Hashed turbo s.asked s.instance_
  chained : ChainIn turbo s.asked Dg.zero (c.shows_.map (Discharge.claim turbo s.instance_))
  insIn : ChainIn turbo s.asked Dg.zero (inBlocks c.ins)
  outsIn : ChainIn turbo s.asked Dg.zero (outBlocks c.outs)
  next : NextDeposits turbo s.asked s.cfg u.v.inbox c.ins
  old : u.v.inbox ≤ u.v.deposits.length
  new_ : v.v.inbox ≤ v.v.deposits.length
  amounts : (v.v.deposits.take v.v.inbox).map Prod.snd =
    (u.v.deposits.take u.v.inbox).map Prod.snd ++ (flows_ c.ins).map Prod.snd
  exits : v.v.exits = u.v.exits ++ flows_ c.outs

/-- The key list is pinned by the execution account used at CHECKSETTLE.
A conflicting preimage is local to this list and the observer's instance. -/
theorem instance_of_checked {K : List UInt8 → Nat → UInt64} {g : GuestMem} {A : Nat → Nat}
    {D : Nat} {rs : List Past_} {src : Acc} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (checked : CheckedFlows K (TakeSource src) (StartedAt K rs) (ExecutionAt K rs) g A D stmt ds es)
    {inst : Dg} {keys : List Dg}
    (pin : ∀ d, ExecutionAt K rs (dgOf g (.ofNat (D + hInstance))) d →
      d = K4 K (keysBytes inst keys)) :
    dgIn stmt atInstance = inst ∨
      ∃ ks : List Dg, 0 < ks.length ∧ ks.length ≤ 16 ∧
        KeccakCollides K (keysBytes (dgIn stmt atInstance) ks) (keysBytes inst keys) := by
  obtain ⟨_,_,ks,_,exec,lo,hi,_⟩ := checked.key
  exact (keys_eq_or_collide K (pin _ exec)).imp And.left (fun clash => ⟨ks,lo,hi,clash⟩)

/-- The archive covers the recovered check of this settlement. The
history is of earlier calls, never a check created after settlement.
The archive need not include a receipt for arbitrary words. -/
def Setup.ArchivedCall (s : Setup Ext ι M) (r : Past_) (u v : Port) : Prop :=
  ∃ rs g g' A L D l n Vs keys,
    (r :: rs).IsSuffix s.runs ∧
    Tidy' r.runtime ∧ SystemDoes r.runtime ∧ Hashes r.runtime s.keccak ∧
    Walks r.runtime r.input g ∧ Began r.input g 8 A L D l ∧
    (at_ tagAt).val g = some (.ofNat opSettle) ∧
    settle.eval r.runtime statements (n + 1) 1 g = .ok g' ∧
    Turn s.day r.runtime s.keccak s.program Vs s.asked r.before r.after g g' 8 A D l ∧
    keyOf_ g A 1 = s.vault ∧ IsVault (r.before s.vault) s.program ∧
    CheckHistory s.keccak rs ⟨g,A 7⟩ ∧
    (∀ d, ExecutionAt s.keccak rs s.vault d → d = K4 s.keccak (keysBytes s.instance_ keys)) ∧
    ∀ src stmt ds es, FromTake s.keccak rs src → FlowTranscript s.keccak rs ds es →
      CheckInfo s.keccak (TakeSource src) (StartedAt s.keccak rs) (ExecutionAt s.keccak rs)
        g (A 7) stmt ds es →
      ∃ c ∈ s.checks, MultiReceipt s.room c ∧ c.stmt = stmt ∧ c.ins = ds ∧
        c.outs = es.map exitToCrossing ∧ s.LedgerEffects c u v

/-- A key commitment read by a prior CHECKSETTLE call has two
different encodings. One instance comes from a listed verifier proof. -/
def Setup.KeyConflict (s : Setup Ext ι M) : Prop :=
  ∃ r rs, (r :: rs).IsSuffix s.runs ∧ ∃ c ∈ s.checks,
    ∃ keys, ∃ ks : List Dg, 0 < ks.length ∧ ks.length ≤ 16 ∧
      ExecutionAt s.keccak rs s.vault (K4 s.keccak (keysBytes s.instance_ keys)) ∧
      KeccakCollides s.keccak (keysBytes (dgIn c.stmt atInstance) ks) (keysBytes s.instance_ keys)

theorem Setup.ArchivedCall.presented {r : Past_} {u v : Port}
    (call : s.ArchivedCall r u v) (took : s.Took r u v) :
    s.KeyConflict ∨ ∃ c ∈ s.checks, MultiReceipt s.room c ∧
      Presented turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v := by
  obtain ⟨rs,g,g',A,L,D,l,n,Vs,keys,suffix,T,Y,H,_,B,_,run,turn,key,vault,hist,pin,archive⟩ := call
  obtain ⟨_,len,inst,p,_⟩ := settle_extract (Q := s.asked) T Y H B turn.whole run
  obtain ⟨src,origin,stmt,ds,es,tr,info,checked⟩ := hist.checked B.flat p
  obtain ⟨c,hc,multi,statement,ins,outs,effects⟩ := archive src stmt ds es origin tr info
  rcases instance_of_checked (inst := s.instance_) (keys := keys) checked
      (by rw [inst,key]; exact pin) with instance_ | ⟨ks,lo,hi,clash⟩
  case inr =>
    obtain ⟨_,_,_,_,exec,_⟩ := checked.key
    rw [inst,key] at exec
    have registered := pin _ exec
    rw [registered] at exec
    exact .inl ⟨r,rs,suffix,c,hc,keys,ks,lo,hi,exec,by rw [statement]; exact clash⟩
  right
  obtain ⟨_,_,_,_,_,_,before,after,_⟩ := took
  have like := (turn.given_ 1 (by decide)).1
  rw [key] at like
  have pre : dgOf g (.ofNat (A 1 + (aData + vState))) = u.v.root := by
    obtain ⟨x,read,hx⟩ := before.held.root
    rw [← hx]
    apply dgOf_load B.flat
    intro i hi
    rw [ofNat_add, Nat.add_assoc, Nat.add_assoc]
    exact (like.data (vState + 8*i)
      (by rw [vault.len]; exact (by decide : ∀ j, j < 4 → vState + 8*j + 8 ≤ vaultLen) i hi)).trans (read i hi)
  have held := after.held
  have written := turn.after 1 (by decide)
  rw [key] at written
  rw [written] at held
  have post := root_written_by_settle T Y B turn.whole len run held
  refine ⟨c,hc,multi,?_,?_,?_,effects.claims,?_,?_,effects.none_,effects.good,effects.hashed,
    effects.chained,effects.insIn,effects.outsIn,effects.next,?_,?_,effects.exits⟩
  · rw [statement, checked.pre, pre]
  · rw [statement, checked.post, post]
  · rwa [statement]
  · rw [statement, ins, checked.ins]
  · rw [statement, outs, checked.outs]
  · simpa only [List.length_map, List.length_take, List.length_append, Nat.min_eq_left effects.old,
      Nat.min_eq_left effects.new_, flows_] using congrArg List.length effects.amounts
  · change amt (v.v.deposits.take v.v.inbox) = amt (u.v.deposits.take u.v.inbox) + amt (flows_ c.ins)
    unfold amt
    rw [effects.amounts, List.sum_append]

/-- Supply the shown field of Grants from archive coverage and the
existing verifier opening condition. -/
theorem Setup.shown_of_archived_calls
    (coverage : ∀ r ∈ s.runs, ∀ u v, s.Took r u v → Moved u.v v.v → Broke s ∨ s.ArchivedCall r u v)
    (keys : ¬ s.KeyConflict) (ok : ¬ s.OpeningBroke) :
    s.Accounted (Shown turbo s.asked s.cfg s.be s.instance_ s.room) := by
  have receipts : s.WithReceipts := by
    intro r hr u v took move
    exact (coverage r hr u v took move).imp_right fun call => (call.presented took).resolve_left keys
  exact receipts.shown ok

#assert_std_axioms instance_of_checked Setup.ArchivedCall.presented Setup.shown_of_archived_calls
end SolanaLift.SolanaSquared.Whole
