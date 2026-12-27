-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCreditSPL
import SolanaLift.Ran.History
import SolanaLift.SolanaSquared.MainnetEvalCreditSite

/-!
# A TransferChecked site of the claim, from the caller's memory back to it

Use the actual arguments and return of sysInvoke. Ready identifies the
transaction slots. Its given_ and back transfer the destination bytes, in
both directions, at the header named by meta 2.
-/

namespace SolanaLift.Ran.Credit
open Trjitt SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Clean Svm Svm.Sys
open SolanaLift.Refine (idxOf)
open PanZk.Zkvm.SolanaSquared.Book (ExitV3)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {c : Course} {g g' : Sbpf.GuestMem} {A : Nat → Nat} {x : ExitV3}
  {ci : CpiInstr} {ix : InstrInfo} {t v : TxnCtx} {I : Nat → Nat} {m m' : Memory}

private abbrev At (c : Course) (g g' : Sbpf.GuestMem) (A : Nat → Nat) :=
  Ready c g g' ixAt infosAt 4 (fun i => A (position i)) writable

private theorem decoded (site : Site c.runtime g g' A x) (r : At c g g' A ci ix t v I m m') :
    t.programKey? ix = some Pubkey.tokenProgram ∧ ix.data.size = 10 ∧
      ix.data.get! 0 = 12 ∧ loadLE ix.data 1 8 = x.amount.toNat ∧
      (ix.data.get! 9).toUInt64 = ⟨x.decimals⟩ := by
  obtain ⟨⟨p,hp,ptr⟩, ⟨d,hd,dat⟩, len, small, -⟩ := r.words
  have k := Has.at hp (site.program _ ptr)
  have h := Has.at hd (site.data _ dat)
  have sz : ci.data.size = 10 := of_word (site.len _ len) small
  have pk : ci.programId = Pubkey.tokenProgram := by
    apply Ran.pubkey_of_words
    intro i hi
    have key := site.key i hi _ (by rw [r.before]; exact k.word r.one (k := 8*i) (by rw [Pubkey.size_eq]; omega))
    exact key.trans ((by decide +kernel : ∀ j, j < 4 →
      Life.tokenKey.getD j 0 = wordAt Pubkey.tokenProgram.bytes j) i hi)
  refine ⟨r.prog.trans (congrArg some pk), by rw [r.data, sz], ?_,
    data_word r h site.amount (by omega), ?_⟩
  · have eq := site.tag _ (by rw [r.before]; exact h.one r.one (k := 0) (by omega))
    rw [r.data]
    apply UInt8.toNat_inj.mp
    simpa using congrArg UInt64.toNat eq
  · rw [r.data]
    exact site.decimals _ (by rw [r.before]; exact h.one r.one (k := 9) (by omega))

/-- Keep just the fact that the destination is shown after the call.
Here the ranges supplied to Ready.back cover all returned records. The
separate scan uses its tighter footprint for the rest of the caller. -/
private theorem returned (r : At c g g' A ci ix t v I m m')
    {a b : Account} (ha : t.accounts[I 2]? = some a) (hb : v.accounts[I 2]? = some b) :
    One m' ∧ Shown_ m' (A 2) a.data.size b := by
  let windows := (List.range 4).map fun i =>
    (A (position i), 88 + max (t.accounts.getD (I i) default).data.size
      (v.accounts.getD (I i) default).data.size)
  have back := r.back ((infosAt, 56 * 4) :: windows)
  have hv : v.accounts.size = t.accounts.size := by
    obtain ⟨u,hv,-⟩ := r.out
    rw [hv, as_many]
  suffices (Wr ((infosAt, 56 * 4) :: windows) m m' ∧
      ∀ i, i < 4 → (∃ j, j < 4 ∧ writable j = true ∧ A (position j) = A (position i)) →
      ∀ y z, t.accounts[I i]? = some y → v.accounts[I i]? = some z →
        Shown_ m' (A (position i)) y.data.size z) from
    ⟨this.1.one, this.2 2 (by decide) ⟨2,by decide,rfl,rfl⟩ a b ha hb⟩
  apply back
  intro i hi _ y hy _ _
  have bound : I i < v.accounts.size := by rw [hv]; exact (Array.getElem?_eq_some_iff.mp hy).1
  have hz := Array.getElem?_eq_getElem bound
  generalize v.accounts[I i] = z at hz
  have win : (A (position i), 88 + max y.data.size z.data.size) ∈ windows := by
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr hi,?_⟩
    simp only [Array.getD_eq_getD_getElem?, hy, hz, Option.getD_some]
  have cover : ∀ j k, j + k ≤ 88 + max y.data.size z.data.size →
      Cov ((infosAt, 56 * 4) :: windows) (A (position i) + j) k := by
    intro j k hk
    exact cov_in (List.mem_cons_of_mem _ win) (by omega) (by omega)
  exact ⟨z,hz,.inl (cover _ _ (by omega)),.inl (cover _ _ (by omega)),
    .inl (cover _ _ (by omega)),.inr ⟨cov_in List.mem_cons_self (by omega) (by omega),
    cover _ _ (by omega)⟩⟩

/-- A witness to the decoded, reached invocation. -/
def Reached (c : Course) (x : ExitV3) : Prop :=
  ∃ s e ix t cu, c.Comes sysInvoke s e ∧ c.Asks s e ix t cu ∧
    t.programKey? ix = some Pubkey.tokenProgram ∧ ix.data.size = 10 ∧
    ix.data.get! 0 = 12 ∧ loadLE ix.data 1 8 = x.amount.toNat ∧
    (ix.data.get! 9).toUInt64 = ⟨x.decimals⟩ ∧
    (executeInstrN c.n c.env t ix cu).result = .ok ()

theorem Site.ready (site : Site c.runtime g g' A x) (o : c.Older) (cl : c.Clean)
    (care : c.Careful) : ∃ ci ix t v I m m', At c g g' A ci ix t v I m m' := by
  have h := site.ran
  rw [c.runtime_other (by decide), runtime_invoke] at h
  exact Ran.ready o cl care.hashed (care.one h) h site.points (by decide)

theorem Site.reached (site : Site c.runtime g g' A x) (o : c.Older) (cl : c.Clean)
    (care : c.Careful) : Reached c x := by
  obtain ⟨ci,ix,t,v,I,m,m',r⟩ := site.ready o cl care
  obtain ⟨p,sz,tag,amt,dec⟩ := decoded site r
  obtain ⟨cu,_,ok,s,e,comes,asks⟩ := r.out
  exact ⟨s,e,ix,t,cu,comes,asks,p,sz,tag,amt,dec,ok⟩

/-- The callee's destination amount read in the caller, before and after
the actual call. Includes the eight unchanged mint and authority words. -/
theorem Site.credit (site : Site c.runtime g g' A x) (o : c.Older) (cl : c.Clean)
    (care : c.Careful) (owner : OwnerCalls c) :
    ∃ a b, wd g (A 2 + (aData + tkAmount)) = some a ∧
      wd g' (A 2 + (aData + tkAmount)) = some b ∧
      b.toNat = (a.toNat + x.amount.toNat) % 2^64 ∧
      ∀ i, i < 8 → wd g' (A 2 + (aData + 8*i)) = wd g (A 2 + (aData + 8*i)) := by
  obtain ⟨ci,ix,t,v,I,m,m',r⟩ := site.ready o cl care
  obtain ⟨p,sz,tag,amt,_⟩ := decoded site r
  obtain ⟨cu,hv,_,s,e,comes,asks⟩ := r.out
  obtain ⟨_,a,b,ha,hb,sa,sb,same,credit⟩ := executed o p (owner comes asks p sz tag)
  rw [r.is.2.idx 2 (by decide)] at ha hb
  rw [← hv] at hb
  obtain ⟨_,_,_,a',h',ag,_⟩ := r.given_ 2 (by decide) ⟨2,by decide,rfl,rfl⟩
  cases ha.symm.trans h'
  obtain ⟨one,post⟩ := returned r ha hb
  have before := ag.data.1.word r.one (k := 64) (by omega)
  have after := post.data.word one (k := 64) (by omega)
  rw [r.before,r.now]
  refine ⟨.ofNat (loadLE a.data 64 8),.ofNat (loadLE b.data 64 8),?_,?_,?_,?_⟩
  · rw [← Nat.add_assoc]; exact before
  · rw [← Nat.add_assoc]; exact after
  · rw [lit_toNat (loadLE8_lt _ _), lit_toNat (loadLE8_lt _ _), credit, amt]
  · intro i hi
    have l := post.data.word one (k := 8*i) (by omega)
    have r := ag.data.1.word r.one (k := 8*i) (by omega)
    rw [same i hi] at l
    rw [← Nat.add_assoc]
    exact l.trans r.symm

#assert_std_axioms Site.reached Site.credit
end SolanaLift.Ran.Credit
