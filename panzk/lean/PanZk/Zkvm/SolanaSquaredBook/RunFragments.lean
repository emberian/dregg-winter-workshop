-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RunState
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Kernel
import PanZk.Zkvm.SolanaSquaredBook.SettledData

/-! # From an active fragment to a kernel update

Use the evaluator's actual output wires and log. The guards matter here. Inactive
fragments can leave zeros on wires without having checked a single balance.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (accepts tapeOf)
open PanZk.Zkvm.FocilInclusionList (quorumStake totalStake)
set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem port_after_eval {p : DW} {d0 a d1 zero : W .u64} (hp : p.Lt n) (h0 : d0.id < n)
    (ha : a.id < n) (h1 : d1.id < n) (hz : zero.id < n) (z : V zero.id = 0#64)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (V g.id).getLsbD 0 = true) :
    let r := runSem (portM p d0 a d1 zero) g n
    let out := evalSOps r.2.2 es
    Agree V out → out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge CallOk qr) →
    PortAdd (p.v V) (V d0.id) (V a.id) (V d1.id) (r.1.v V) ∧
      ∀ bs, GoodPort bs → portW bs = p.v V →
        let bs' := adjust bs (ofDeltas (deltasOf (V d0.id) (V a.id) (V d1.id)))
        GoodPort bs' ∧ portW bs' = r.1.v V := by
  intro r out agree ok log
  have h := ((portM_bwp (mem := mem) (sponge := sponge) (CallOk := CallOk) (g := g) (es := es) (V := V)
    hp h0 ha h1 hz z).hold len hg on_ agree ok log).2.2
  refine ⟨h, fun bs good e => port_adjust good ?_⟩
  rw [e]
  exact h

theorem flow_after_eval {fa fv a v zero : W .u64} (h0 : fa.id < n) (h1 : fv.id < n)
    (h2 : a.id < n) (h3 : v.id < n) (hz : zero.id < n) (z : V zero.id = 0#64)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (V g.id).getLsbD 0 = true) :
    let r := runSem (flowM fa fv a v zero) g n
    let out := evalSOps r.2.2 es
    Agree V out → out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge CallOk qr) →
    FlowAdd (V fa.id) (V fv.id) (V a.id) (V v.id) (V r.1.1.id) (V r.1.2.id) ∧
      ∀ fn x, FlowIs fn (V fa.id) (V fv.id) x →
        FlowIs fn (V r.1.1.id) (V r.1.2.id) (x ++ if V a.id = 0#64 then [] else [(V a.id, (V v.id).toInt)]) := by
  intro r out agree ok log
  have h := ((flowM_bwp (mem := mem) (sponge := sponge) (CallOk := CallOk) (g := g) (es := es) (V := V)
    h0 h1 h2 h3 hz z).hold len hg on_ agree ok log).2.2
  exact ⟨h, fun _ _ before => before.add h⟩

theorem write_after_eval {m : DW} {zero one two three : W .u64} (hm : m.Lt n)
    (h0 : zero.id < n) (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n)
    (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (V g.id).getLsbD 0 = true) :
    let out := evalSOps (runSem (leaveM m zero one two three) g n).2.2 es
    Agree V out → out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge CallOk qr) →
    WriteOk (m.v V) ∧ ∀ k x, GoodAcc (solAcc x (m.v V)) ∧ enc (wide k) (solAcc x (m.v V)) = solRec k x (m.v V) := by
  intro out agree ok log
  have h := ((leaveM_bwp (mem := mem) (sponge := sponge) (CallOk := CallOk) (g := g) (es := es) (V := V)
    hm h0 h1 h2 h3 v0 v1 v2 v3).hold len hg on_ agree ok log).2.2.1
  exact ⟨h, fun _ _ => solAcc_enc h⟩

/-- Compare the key and port with the program's actual tapes before handing the
leg to the closed backend. -/
theorem leg_of_program {log : Queries} {i : Nat} {p : Prog} {vkw msg : List Dg}
    {asset d0 a d1 nonce slot : Word} {tx key before com vk inst : Dg}
    (program : programs[i]? = some p) (len : vkw.length = p.keyWords)
    (hashed : recordedAll log (chainInputs H (progHead asset i) (vkw ++ List.replicate keyDepth progTail)) = true)
    (matchKey : vk = programKey H i asset vkw) (port : (d1 == 0#64 || a == asset) = true) :
    let D : Asked := fun x y => (x,y) ∈ log
    let y := chain H (legOf tx key com d0 a d1 before vk inst nonce slot)
    accepts (bookInterp H D) p.code (tapeOf (vkw.map Dg.nat)) 0 (tapeOf [before.nat, com.nat, y.nat])
      (tapeOf [(flowIn d0).toNat, (flowIn d1).toNat]) (tapeOf [(flowOut d0).toNat, (flowOut d1).toNat])
      y.nat [msg.map Dg.nat] = true →
    Ran H D before com d0 a d1 vk y ∧
      ∃ proof, (closedBackend H D P inst).leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) proof = true := by
  intro D y ok
  have run : Ran H D before com d0 a d1 vk y :=
    ⟨i, p, asset, vkw, msg, program, len, matchKey, (covers_of_recordedAll hashed).chain, by simpa using port, ok⟩
  exact ⟨run, (closedBackend_keys inst).ran _ _ _ _ _ _ _ _ _ _ run⟩

/-- The opening and step refer to the same root. In particular the number
read by the opening cannot be taken from a different ledger. -/
theorem inbox_after_eval (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) {pre : DW} {zero : W .u64}
    (hp : pre.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (V g.id).getLsbD 0 = true)
    {inst post : Dg} {x : Left} (step : BookStep H Q (pre.v V) inst post x)
    {st : L2State} (kept : Kept H Q st) (root : rootOf H st = pre.v V) :
    let r := runSem (openM pre ⟨zero, zero, zero, zero⟩ zero) g n
    let out := evalSOps r.2.2 es
    Agree V out → out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge CallOk qr) →
    Sv3dOpens H Q (pre.v V) (V r.1.id) ∧ V r.1.id = w64 st.inbox := by
  intro r out agree ok log
  have h := ((sv3d_openM_bwp (mem := mem) (CallOk := CallOk) (g := g) (es := es) (V := V)
    hs hp hz z).hold len hg on_ agree ok log).2.2
  refine ⟨h, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, a, b, e⟩ := h
  obtain ⟨_, c, _, _, hc, ht, ep, _⟩ := step
  have rel := rel_of_root nb kept.good kept.within kept.root hc ht (ep.trans root.symm)
  have t := chain_eq nb b ht (e.trans ep.symm)
  simp only [topBlocks, List.cons.injEq, and_true] at t
  have same := chain_eq nb a hc t.1
  simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at same
  rw [same.2.2.2, rel.inbox, w64_of]

/-- Check the queue at the recovered tape addresses, including the empty tape. -/
theorem entries_after_eval (hs : IsComp H Q sponge) (zero names acts i0 root : W .u64) (pre post took pays vault inst : DW)
    (here : W .u64 × W .u64 × W .u64) (h0 : V zero.id = 0#64) (hw : zero.id < n ∧ names.id < n ∧ acts.id < n ∧ i0.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ took.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ inst.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (V g.id).getLsbD 0 = true) (cfg : Config) :
    let r := runSem (sv3d_B zero names acts i0 root pre post took pays vault inst here) g n
    let out := evalSOps r.2.2 es
    Agree V out → out.status = 0#64 →
    (∀ qr ∈ out.log, EnvLogOk mem sponge (ContractCallOk (custodyContracts H Q P) mem) qr) →
    ∃ (rot com : Dg) (rtape nrec xtape nexit ref : Word) (ds : List Crossing),
      Sv3dEntries H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) rot com (took.v V) (pays.v V)
        rtape nrec xtape nexit (V i0.id) ref (V acts.id) (V root.id) (V r.1.id) ∧
      chain H (inBlocks ds) = took.v V ∧
      let rs := recordsAt mem nrec.toNat rtape
      (∀ rec ∈ rs, rec.Carried Q) ∧
      ((∀ j (hj : j < rs.length), cfg.deposits[(V i0.id).toNat + j]? = some (depositOf H rs[j])) →
        NextDeposits H Q cfg (V i0.id).toNat ds) := by
  intro r out agree ok log
  obtain ⟨rot, com, rt, nr, xt, nx, ref, h⟩ := (sv3d_B_bwp (P := P) (mem := mem) (g := g) (es := es) (V := V) (sv3d_rule hs)
    hs zero names acts i0 root pre post took pays vault inst here h0 hw hd hh).hold len hg on_ agree ok log
  obtain ⟨ds, prev, t, carried, hashed, e, exits⟩ := h
  exact ⟨rot, com, rt, nr, xt, nx, ref, ds, ⟨ds, prev, t, carried, hashed, e, exits⟩, e, carried, t.next _ carried⟩

open Classical in
/-- From a successful custody entry to the signed data. A forced settlement
makes no assertion about signatures. Honest seat behavior stays explicit. -/
theorem held_of_custody {log : Queries} {n : Nat} {B : Type} (c : Committee n) {t : Word}
    (checked : recordedAll log (chainInputs H (quorumHead t) (c.places ++ List.replicate keyDepth tailBlock)) = true)
    (enough : 2 * totalStake c.stake < 3 * t.toNat) {rootOf : B → Dg} {runs : Dg → B → Option Dg}
    {holds : Fin n → B → Prop} {bad : Fin n → Bool} (few : 3 * quorumStake c.stake bad < totalStake c.stake)
    {rec : SRec} (sem : BookSem custodyBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64)
    (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge) :
    let D : Asked := fun a b => (a,b) ∈ log
    IsComp H D sponge → ¬ Broken H D →
    ∃ (s : Settled) (inst : Dg) (here : Word × Word × Word),
      recAt mem (mem rec.ret).1 = s.post ∧ (List.range 20).map (spineWord mem (mem rec.ret).2) = s.outs ∧
      InstOf P (dgAt rec.carry 4) inst here ∧ RunsHere P inst here ∧ QuorumIn H D t c.places ∧
      (s.committee ≠ Dg.zero → Approved H D inst s ∧
        (s.committee = quorumKey H t c.places → (∀ v, bad v = false → Keeps H D c rootOf runs holds inst v) →
          (∃ t' i, OddBlock H D t' i) ∨ ∃ (d : Dg) (k : Word), WordIn H D inst s d k ∧ Says H D s.committee k.toNat (settleWord H inst s d k) ∧
            totalStake c.stake < 3 * quorumStake c.stake fun v => !bad v && decide (∃ b, holds v b ∧ rootOf b = d ∧ runs s.pre b = some s.post))) := by
  intro D hs nb
  have q : QuorumIn H D t c.places := (covers_of_recordedAll checked).chain
  obtain ⟨s, h, post, outs⟩ := (custodyBook_semantics hs hp hk mem rec sem entry ok).settled
  obtain ⟨inst, here, _, _, _, _, _, _, io, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, approved, _⟩ := h
  exact ⟨s, inst, here, post, outs, io, io.runsHere, q, fun named => ⟨approved named,
    fun key keeps => settled_data_is_held nb c enough q few keeps key (approved named)⟩⟩

#assert_std_axioms port_after_eval flow_after_eval write_after_eval leg_of_program
  inbox_after_eval entries_after_eval held_of_custody

end PanZk.Zkvm.SolanaSquared.Book
