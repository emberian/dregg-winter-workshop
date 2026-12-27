-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Firm
import SolanaLift.Ran.InvokeLeft
import SolanaLift.Ran.InvokeAt

/-!
# An invocation that came back

`came_back`: one invocation of a run, from the caller's memory before to the caller's memory after. What was asked for and with which accounts (`Asked_`); the accounts that the callee began with, which are as the caller has them; that the callee
went through; and that the caller's memory is changed where an account that the callee could write is another afterwards, and nowhere else.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path
open Cpi (exec Shape)

set_option autoImplicit false
attribute [local irreducible] near

variable {c : Course}

/-- The state at a call, with the count of the accounts' growth as the memory has it. -/
def seen (c : Course) (s : VmState) (e : InvokeCtx) : SysState := { vm := s, ctx := { e with txn := { e.txn with resizeDelta := s.mem.resizeDelta } }, memCfg := c.rp.program.memCfg }

/-- The table when the callee is done. -/
def after (c : Course) (U : TxnCtx) (callee : InstrInfo) (u : Nat) : TxnCtx := (executeInstrN c.n c.env U callee u).txn

/-- The ranges `W` allow what becomes of the account `v` at the header `h`, which had `n` bytes: it is in them, or it is there already. -/
structure Allows (W : List (Nat × Nat)) (m : Memory) (infos cnt h n : Nat) (v : Account) : Prop where
  lam : Cov W (h + 72) 8 ∨ Has m (h + 72) (Bytes.le 8 v.lamports)
  own : Cov W (h + 40) 32 ∨ Has m (h + 40) v.owner.bytes
  data : Cov W (h + 88) (max n v.data.size) ∨ (n = v.data.size ∧ Has m (h + 88) v.data)
  told : n = v.data.size ∨ (Cov W infos (56 * cnt) ∧ Cov W (h + 80) 8)

/-- Everything handed to the executor before the callee runs, and where
the caller's copies are. In particular this has no callee output. -/
structure Request where
  callee : InstrInfo
  copies : Array CallerAccount
  table : TxnCtx
  units : Nat

def request (c : Course) (s : VmState) (e : InvokeCtx) : Option Request :=
  match exec (Layout.asked (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
    (s.getReg 4).toNat (s.getReg 5).toNat) (seen c s e) with
  | (.ok (i, cas), t) =>
    match exec (given cas) t with
    | (.ok _, u) => some ⟨i, cas, traced u.ctx.txn i, u.vm.cu⟩
    | _ => none
  | _ => none

/-- **One invocation of a run that came back.** -/
structure CameBack (c : Course) (s : VmState) (e : InvokeCtx) (s' : VmState) (ci : CpiInstr) (M : Nat) (keys : Array ByteArray) (callee : InstrInfo) (cas : Array CallerAccount) (U : TxnCtx) (u : Nat) (m' : Memory) : Prop where
  request_eq : request c s e = some ⟨callee, cas, U, u⟩
  copied : ∃ fl d t, exec (writes cas fl) (at_ (zeroed (seen c s e)) d (after c U callee u) s.mem) =
    (.ok (), t) ∧ m' = t.vm.mem
  asked : Asked_ c.table c.instr (seen c s e) (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat ci M keys callee cas
  asks : c.Asks s e callee U u
  ok : (executeInstrN c.n c.env U callee u).result = .ok ()
  keys : U.keys = c.table.keys
  native : SystemNative U
  /-- What is executable is given as it is. -/
  firm : Firm e.txn U
  given_ : ∀ ca ∈ cas, ∃ y, U.accounts[idxOf c.instr ca.indexInCaller]? = some y ∧ Agrees s.mem (hd c.table c.instr ca.indexInCaller) (claimed s.mem ca) y
  /-- A header may be read, all of it. -/
  head : ∀ ca ∈ cas, ∀ k, k < 88 → (memOf (guest s.mem)).rd (.ofNat (hd c.table c.instr ca.indexInCaller + k))
  mem : guest s'.mem = guest m'
  back : ∀ W : List (Nat × Nat), (∀ ca ∈ cas, ca.writable = true → ∃ v, (after c U callee u).accounts[idxOf c.instr ca.indexInCaller]? = some v ∧ Allows W s.mem (s.getReg 2).toNat (s.getReg 3).toNat (hd c.table c.instr ca.indexInCaller) (claimed s.mem ca) v) →
    Wr W s.mem m' ∧ ∀ ca ∈ cas, ca.writable = true → ∀ v, (after c U callee u).accounts[idxOf c.instr ca.indexInCaller]? = some v → Shown_ m' (hd c.table c.instr ca.indexInCaller) (claimed s.mem ca) v

theorem placed_ (o : c.Older) (l : c.Clean) {s : VmState} {e : InvokeCtx} (A : At_ c s e) : Placed_ c.table c.instr (seen c s e) := by
  obtain ⟨p1, p2, -⟩ := places o l
  obtain ⟨_, _, he⟩ := A.sees
  refine ⟨?_, ?_, ?_, fun j hj fj => ?_, fun j hj fj => by have := p2 j hj fj; have := o.short; omega, l.named.few⟩
  · show e.instr = _; rw [he]; rfl
  · show e.isDeprecated = _; rw [he]; rfl
  · show e.features.active _ = _; rw [he]; exact o.vas
  · show e.accMetas[j]?.getD {} = _; rw [he]; exact p1 j hj fj

/-- **An invocation that came back**, and the accounts that it left: they are the callee's. -/
theorem came_left (o : c.Older) (l : c.Clean) {s s' : VmState} {e e' : InvokeCtx} (A : At_ c s e) (h : c.handler sysInvoke s e = ⟨.ok (), s', e'⟩) : ∃ ci M keys callee cas U u m', CameBack c s e s' ci M keys callee cas U u m' ∧ e'.txn.accounts = (after c U callee u).accounts := by
  have P := placed_ o l A
  have L : Lower (seen c s e).memCfg := o.lower
  have flat : Cpi.flatRegions e.regions = true := by obtain ⟨_, _, he⟩ := A.sees; rw [he]; exact (places o l).2.2
  have ix : e.instr = c.instr := P.ix
  -- The call.
  have run : ∃ mc, exec (Sys.invokeSigned .c (executeInstrN c.n c.env) (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := c.rp.program.memCfg } = (.ok (), { vm := s', ctx := e', memCfg := mc }) := by
    unfold Course.handler syscallHandler at h
    have k : syscallByKey c.env.features false (UInt32.ofNat sysInvoke.toNat) = some "sol_invoke_signed_c" := Cpi.key_invoke_c _
    rw [k] at h
    dsimp only at h
    rw [show Sys.byName? (executeInstrN c.n c.env) "sol_invoke_signed_c" = some (Sys.invokeSigned .c (executeInstrN c.n c.env)) from rfl] at h
    dsimp only at h
    unfold Sys.invoke at h
    dsimp only at h
    rcases hr : (Sys.invokeSigned .c (executeInstrN c.n c.env) (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat).run.run { vm := s, ctx := e, memCfg := c.rp.program.memCfg } with ⟨x, t⟩
    rw [hr] at h
    cases x with
    | error x => cases h
    | ok x => cases h; exact ⟨t.memCfg, hr⟩
  obtain ⟨mc, run⟩ := run
  rw [Cpi.invokeSigned_run] at run
  dsimp only at run
  have pl : pulled { vm := s, ctx := e, memCfg := c.rp.program.memCfg } = seen c s e := by
    unfold pulled seen; dsimp only; rw [Cpi.pull_flat flat]
  rw [show ({ vm := s, ctx := { e with txn := pullAccounts e.regions e.instr e.txn s.mem }, memCfg := c.rp.program.memCfg } : SysState) = seen c s e from pl] at run
  rcases hx : exec (Sys.invokeSignedCore .c (executeInstrN c.n c.env) (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) (seen c s e) with ⟨rr, x⟩
  rw [hx] at run
  obtain ⟨⟩ | ⟨⟨⟩⟩ := rr
  · rename_i h; cases h <;> cases run
  have run : Cpi.withMemory x (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem) = { vm := s', ctx := e', memCfg := mc } := (Prod.mk.inj run).2
  rw [Layout.core_eq, Layout.asked_leads] at hx
  obtain ⟨⟨callee, cas⟩, t₂, h1, h2⟩ := Cpi.Kept.ok_bind hx
  dsimp only at h2
  rw [second_eq] at h2
  obtain ⟨fl, t₃, h5, h6⟩ := Cpi.Kept.ok_bind h2
  have h1' : exec (Layout.asked (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) (with_ (seen c s e) s.cu) = (.ok (callee, cas), t₂) := h1
  obtain ⟨⟨c₂, e2⟩, ci, M, keys, K⟩ := asked_gives P A.one L (UInt64.toNat_lt _) (UInt64.toNat_lt _) _ _ _ h1'
  dsimp only at K
  -- The accounts are given what the caller has.
  have ne : (cas.toList.map fun ca => idxOf c.instr ca.indexInCaller).Nodup := by
    have nd := K.taken.once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at nd ⊢
    refine nd.imp_of_mem fun {a b} ha hb n e => n ?_
    obtain ⟨_, _, _, a', _, _, ga, -, -, -, ca⟩ := K.taken.each a (by simpa using ha)
    obtain ⟨_, _, _, b', _, _, gb, -, -, -, cb⟩ := K.taken.each b (by simpa using hb)
    obtain ⟨a1, a2, -⟩ := K.allowed.first a' (by simpa using Array.mem_of_getElem? ga)
    obtain ⟨b1, b2, -⟩ := K.allowed.first b' (by simpa using Array.mem_of_getElem? gb)
    rw [ca.index, cb.index] at e ⊢
    exact fresh_one l.named.few a1 b1 a2 b2 e
  have copies : ∀ ca ∈ cas, ca.indexInCaller < c.instr.accounts.size ∧ Layout.Fresh c.instr ca.indexInCaller ∧ (∃ j, j < (s.getReg 3).toNat ∧ Copy_ s.mem (seen c s e).memCfg (s.getReg 2).toNat (hd c.table c.instr ca.indexInCaller) (acctOf c.table c.instr ca.indexInCaller).data.size ca.indexInCaller j ca.writable (claimed s.mem ca) ca) ∧
      ∃ x, e.txn.accounts[idxOf c.instr ca.indexInCaller]? = some x := fun ca m => by
    obtain ⟨_, j, n, a, x, _, ga, hx, -, hj, C⟩ := K.taken.each ca m
    obtain ⟨a1, a2, a3⟩ := K.allowed.first a (by simpa using Array.mem_of_getElem? ga)
    have e1 := C.index; have e2 := C.writable; have e3 : claimed s.mem ca = n := C.says
    rw [e1]
    refine ⟨a1, a2, ⟨j, by rw [← K.count]; exact (Array.getElem?_eq_some_iff.1 hj).1, by rw [e2, e3]; exact C⟩, x, by rw [a3]; exact hx⟩
  rw [e2] at h5
  obtain ⟨c₃, U, rfl, B, ag⟩ := given_goes (s := seen c s e) P.ix P.older A.one L (hd c.table c.instr) (infos := (s.getReg 2).toNat) ne (fun ca m => by
    obtain ⟨a1, -, ⟨j, -, C⟩, x, hx⟩ := copies ca m
    exact ⟨a1, ⟨j, _, _, C⟩, x, hx⟩) _ _ _ h5
  have firm : Firm e.txn (traced U callee) := by
    refine Firm.frame (t := U) ⟨B.size, fun k x y h1 h2 => ?_⟩ rfl
    by_cases h : ∃ ca ∈ cas, k = idxOf c.instr ca.indexInCaller
    · obtain ⟨ca, m, rfl⟩ := h
      obtain ⟨y', hy, -, same⟩ := ag ca m x h1
      cases h2.symm.trans hy
      refine ⟨same, fun ex => ?_⟩
      obtain ⟨_, _, _, a, z, _, ga, hz, nx, -, C⟩ := K.taken.each ca m
      rw [C.index, (K.allowed.first a (by simpa using Array.mem_of_getElem? ga)).2.2] at h1
      cases (show e.txn.accounts[a.indexInTxn]? = some z from hz).symm.trans h1
      rw [nx] at ex; cases ex
    · cases (h1.symm.trans ((B.rest k h).symm.trans h2) : some x = some y)
      exact ⟨rfl, fun _ => rfl⟩
  have keptU : Kept_ c U := by
    have g := (given_keeps (r := e.regions) (kept_inv l fun _ _ _ => True) (kept_running l) cas).keep_of_eq h5 ⟨(kept_inv l fun _ _ _ => True).frame e.txn _ rfl rfl rfl A.kept, rfl, ix⟩
    exact g.1
  -- The callee.
  have w1 : exec (runs (executeInstrN c.n c.env) callee cas fl) (at_ (seen c s e) c₃ U s.mem) = _ := h6
  rw [runs_run] at w1
  have went : (executeInstrN c.n c.env (traced U callee) callee c₃).result = .ok () := by
    cases hr : (executeInstrN c.n c.env (traced U callee) callee c₃).result with
    | ok u => rfl
    | error h => rw [hr] at w1; cases w1
  rw [went] at w1
  dsimp only at w1
  -- What the caller gets.
  have pick : ∀ ca : CallerAccount, ∃ j, ca ∈ cas → j < (s.getReg 3).toNat ∧ Copy_ s.mem (seen c s e).memCfg (s.getReg 2).toNat (hd c.table c.instr ca.indexInCaller) (acctOf c.table c.instr ca.indexInCaller).data.size ca.indexInCaller j ca.writable (claimed s.mem ca) ca := fun ca => by
    by_cases m : ca ∈ cas
    · obtain ⟨j, h⟩ := (copies ca m).2.2.1; exact ⟨j, fun _ => h⟩
    · exact ⟨0, fun h => absurd h m⟩
  obtain ⟨J, hJ⟩ := Classical.axiomOfChoice pick
  have small : ∀ ca ∈ cas, 0x400000000 ≤ hd c.table c.instr ca.indexInCaller ∧ hd c.table c.instr ca.indexInCaller + 88 + (acctOf c.table c.instr ca.indexInCaller).data.size + 10240 < 2 ^ 63 := fun ca m => by
    obtain ⟨a1, a2, -⟩ := copies ca m
    have := P.inside _ a1 a2
    unfold hd; omega
  have away : cas.toList.Pairwise (Away (hd c.table c.instr) (fun ic => (acctOf c.table c.instr ic).data.size) J) := by
    have nd := K.taken.once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at nd
    refine nd.imp_of_mem fun {a b} ha hb n => ?_
    have ha : a ∈ cas := by simpa using ha
    have hb : b ∈ cas := by simpa using hb
    obtain ⟨a1, a2, -⟩ := copies a ha
    obtain ⟨b1, b2, -⟩ := copies b hb
    have ap : hd c.table c.instr a.indexInCaller + 88 + (acctOf c.table c.instr a.indexInCaller).data.size + 10240 ≤ hd c.table c.instr b.indexInCaller ∨ hd c.table c.instr b.indexInCaller + 88 + (acctOf c.table c.instr b.indexInCaller).data.size + 10240 ≤ hd c.table c.instr a.indexInCaller := by
      rcases Nat.lt_or_gt_of_ne n with lt | lt
      · have := near_after lt a1 a2 l.named.there; unfold hd; omega
      · have := near_after lt b1 b2 l.named.there; unfold hd; omega
    refine ⟨ap, fun ej => ?_⟩
    have k1 := (hJ a ha).2.keyAt; have k2 := (hJ b hb).2.keyAt
    rw [ej, k2] at k1
    have s1 := small a ha; have s2 := small b hb
    have := congrArg UInt64.toNat (Option.some.inj k1)
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have back := fun (W : List (Nat × Nat)) due => back_goes (s := zeroed (seen c s e)) (V := (executeInstrN c.n c.env (traced U callee) callee c₃).txn) (H := hd c.table c.instr) (O := fun ic => (acctOf c.table c.instr ic).data.size) (J := J) (infos := (s.getReg 2).toNat) (W := W) (fl := fl) P.ix P.dep P.older L A.one due away _ _ _ w1
  have acc : x.ctx.txn.accounts = (after c (traced U callee) callee c₃).accounts :=
    (writes_accounts (after c (traced U callee) callee c₃).accounts cas fl).keep_of_eq w1 (show _ = _ from rfl)
  have left : e'.txn.accounts = (after c (traced U callee) callee c₃).accounts :=
    (congrArg (fun q : SysState => q.ctx.txn.accounts) run).symm.trans acc
  -- With everything allowed, for the memory that there is.
  have low : (s.getReg 2).toNat + 56 * (s.getReg 3).toNat ≤ 0x400000000 := K.low
  have fixed := (writes_regs (r := e.regions) (i0 := e.instr) cas fl).keep_of_eq w1 ⟨rfl, rfl⟩
  have mem : s'.mem = { x.vm.mem with resizeDelta := x.ctx.txn.resizeDelta } := by
    have := congrArg (fun q : SysState => q.vm.mem) run
    have fr : Cpi.flatRegions x.ctx.regions = true := by rw [show x.ctx.regions = e.regions from fixed.1]; exact flat
    rw [Cpi.push_flat fr] at this
    exact this.symm
  refine ⟨ci, M, keys, callee, cas, traced U callee, c₃, x.vm.mem, ⟨?_, ⟨fl, _, x, w1, rfl⟩, K, ⟨cas, t₂, fl, _, by rw [pl]; exact h1, by rw [e2]; exact h5, rfl, rfl⟩, went, keptU.1.keys, keptU.1.native, firm, fun ca m => ?_, fun ca m k hk => ?_, by rw [mem]; rfl, fun W all => ?_⟩, left⟩
  · unfold request
    rw [h1]
    dsimp only
    rw [e2, h5]
    rfl
  · obtain ⟨-, -, -, z, hz⟩ := copies ca m
    obtain ⟨y, h1, h2, -⟩ := ag ca m z hz
    exact ⟨y, h1, h2⟩
  · obtain ⟨a1, a2, -⟩ := copies ca m
    have b1 := (places o l).2.1 _ a1 a2
    have b2 := A.long; have b3 := o.short
    refine .inr (.inl ?_)
    have e1 : (UInt64.ofNat (hd c.table c.instr ca.indexInCaller + k)).toNat = 0x400000000 + near c.table c.instr ca.indexInCaller + k := by rw [UInt64.toNat_ofNat']; unfold hd; omega
    show 0x400000000 ≤ _ ∧ _ < 0x400000000 + (inputOf_ s.mem).size
    rw [e1]; omega
  · obtain ⟨c', m', e3, X, sw⟩ := back W fun ca m w => by
      obtain ⟨v, hv, al⟩ := all ca m w
      obtain ⟨j1, C⟩ := hJ ca m
      obtain ⟨a1, -, -⟩ := copies ca m
      obtain ⟨s1, s2⟩ := small ca m
      have ev : acctOf (executeInstrN c.n c.env (traced U callee) callee c₃).txn c.instr ca.indexInCaller = v := get_acct hv
      rw [w] at C
      have lt := C.low
      refine ⟨C, a1, by rw [ev]; exact hv, s1, s2, ?_, by rw [ev]; exact al.lam, by rw [ev]; exact al.own, by rw [ev]; exact al.data, by rw [ev]; exact al.told.imp_right fun k => ⟨k.1.less (by omega) (by omega), k.2⟩⟩
      exact has_load A.one L (by omega) C.len
    have em : m' = x.vm.mem := (congrArg (fun q : SysState => q.vm.mem) e3).symm
    rw [← em]
    refine ⟨X, fun ca m w v hv => ?_⟩
    have ev : acctOf (executeInstrN c.n c.env (traced U callee) callee c₃).txn c.instr ca.indexInCaller = v := get_acct hv
    have := sw ca m w
    rw [ev] at this; exact this

theorem came_back (o : c.Older) (l : c.Clean) {s s' : VmState} {e e' : InvokeCtx} (A : At_ c s e) (h : c.handler sysInvoke s e = ⟨.ok (), s', e'⟩) : ∃ ci M keys callee cas U u m', CameBack c s e s' ci M keys callee cas U u m' := by
  obtain ⟨ci, M, keys, callee, cas, U, u, m', B, -⟩ := came_left o l A h
  exact ⟨ci, M, keys, callee, cas, U, u, m', B⟩

#assert_std_axioms came_left came_back
end SolanaLift.Ran
