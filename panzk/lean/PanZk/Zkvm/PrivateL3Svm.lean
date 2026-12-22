-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.PrivateRunCircuit
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.SemVmHiddenSettlement
import PanZk.Zkvm.SemVmHiddenHvzk
import PanZk.Zkvm.SbpfChipletSound.WholeTrace

/-!
# A private child ledger of sBPF programs, settled in a public one

The child is a step ledger whose batch is one hiding proof of `solanaSquaredStepBook`. Each leg of an account of a private program leaves a
claim. The parent is not shown it: it has the digest of all claims, and for each a hiding proof of the sBPF book (`callBook`) and one of
`linkCircuit`, which says that the next claim is of the leg that this run carries out.

* `private_l3_svm_settles_on_public_l2`: from those proofs, for a pre-state of any size: there are calls of private programs, and actions of the
  child's kernel, under verifiers that accept a private leg for such a call alone, from the state under `pre` to one under `post`, taking in the
  deposits and paying the exits the parent names. And whatever program an account's key is of, the word machine ran it, from the runtime's
  input of the account's data before to its data after (`Carries`). Otherwise: blocks hashed collide, a run's proof is of a trace with a
  collision or a small check, or the batch's verifier accepts on few of its coins.
* `private_l3_cannot_inflate_public_l2`: the parent's kernel accepts the child's leg. Then nothing is made in the parent, the parent's port for the
  child is not below zero, and it covers the child's holdings after as before.
* `three_levels`: `fractal_conservation_all_depths` for L1, a public child and its private child.
* `private_l3_views_simulated`: the messages of all the proofs are simulated from the circuits' shapes. What is public beside them is `Seen`: the
  roots, the flows, the number of actions, digests, and for each run its fuel and where its result is, which tell its length. That the digests
  tell nothing is the hash's: a claim's has the transaction's salt and a run's root a salted commitment.
-/

namespace PanZk.Zkvm.PrivateL3

open PanZk.Zkvm.SolanaSquared (L2State Config Backend Action Exec Leg LegStatement Account Asset native net net_append supply apply applyAll solvent
  ofDeltas amounts adjust net_adjust net_neg net_bump clear_some exec_clears rekey_some refund_some solanaSquared_zero_inflation Deposit neg bump)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.PrivateRun (Call Layout Entry Cell linkCircuit linkCircuit_sound appKey commit cells quads layout layout_shaped)
open PanZk.Zkvm.SemVmLinks HiddenPlacement HiddenBookSound HiddenSponge HiddenRows
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabKeccak (limbOfBytes padBlockByte le8 limbOfBytes_bit blockBit_msg blockBit wordsBit keccakP12 keccakRounds_congr)

set_option autoImplicit false

/-! ## One hash -/

theorem pad_zero : ∀ j < 25, limbOfBytes (padBlockByte ([] ++ (List.replicate 8 0#64).flatMap le8) 0x1f) j =
    if j < 8 then 0#64 else SemVmRegionsEmit.sponge64PadLimb 0x1f j := by decide +kernel

theorem wordsBit_getD : ∀ (vs : List Word) (j i : Nat), i < 64 → wordsBit vs (64 * j + i) = (vs.getD j 0#64).getLsbD i
  | [], j, i, _ => by simp [wordsBit]
  | v :: vs, 0, i, h => by simp [wordsBit, h]
  | v :: vs, j + 1, i, h => by
    simp only [wordsBit, List.getD_cons_succ]
    rw [ite_eq_right (by omega), show 64 * (j + 1) + i - 64 = 64 * j + i by omega, wordsBit_getD vs j i h]

theorem pad_words {ws : List Word} (h : ws.length = 8) {j : Nat} (hj : j < 25) :
    limbOfBytes (padBlockByte ([] ++ ws.flatMap le8) 0x1f) j = SemVmRegionsEmit.sponge64InitState 0x1f (fun i => ws.getD i 0#64) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, blockBit_msg, h, ← limbOfBytes_bit _ _ _ hi, pad_zero j hj]
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero, wordsBit_getD ws j i hi,
    SemVmRegionsEmit.sponge64InitState]
  split
  · simp
  · rename_i hj8
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-- The circuit's hash is the books'. -/
theorem H_words {a b : List Word} (ha : a.length = 4) (hb : b.length = 4) : PrivateRun.H a b = spongeOutOf 12 0x1f (a ++ b) := by
  have hl : (a ++ b).length = 8 := by simp [ha, hb]
  have e : ∀ m, m < 25 → PanZk.Pool.PoolSpend.hashOut [] (a ++ b) m =
      SemVmRegionsEmit.keccakPRounds 12 12 (SemVmRegionsEmit.sponge64InitState 0x1f fun i => (a ++ b).getD i 0#64) m := fun m hm =>
    keccakRounds_congr (fun j hj => pad_words hl hj) 12 m hm
  unfold PrivateRun.H PanZk.Pool.PoolSpend.hash32Lo spongeOutOf
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]; rfl

def ofL (l : List Word) : Dg := dgAt l 0

theorem ofL_words {l : List Word} (h : l.length = 4) : (ofL l).words = l := by
  match l, h with
  | [_, _, _, _], _ => rfl

theorem words_length (x : Dg) : x.words.length = 4 := rfl

theorem H_turbo (a b : Dg) : PrivateRun.H a.words b.words = (turbo a b).words := H_words rfl rfl

theorem chainFrom_turbo : ∀ (l : List Dg) (x : Dg), PrivateRun.chainFrom x.words (l.map Dg.words) = (chainFrom turbo x l).words
  | [], _ => rfl
  | y :: l, x => by
    show PrivateRun.chainFrom (PrivateRun.H x.words y.words) _ = _
    rw [H_turbo, chainFrom_turbo l]; rfl

theorem chain_turbo (l : List Dg) : PrivateRun.chain (l.map Dg.words) = (chain turbo l).words := chainFrom_turbo l Dg.zero

theorem chain_length (l : List (List Word)) : (PrivateRun.chain l).length = 4 := by
  suffices ∀ (l : List (List Word)) (x : List Word), x.length = 4 → (PrivateRun.chainFrom x l).length = 4 from this l _ rfl
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons y l ih => exact fun x _ => ih _ (PrivateRun.H_length _ _)

/-! ## The claim -/

theorem key_length (L : Layout) (p : List Word) : (appKey L p).length = 4 := PrivateRun.H_length _ _

/-- The blocks of a call's claim. -/
def claimBlocks (L : Layout) (c : Call) (inst : Dg) : List Dg :=
  legOf (ofL c.tx) (ofL c.key) (ofL (commit c.after)) c.lam (c.before.getD 2 0#64) c.tok (ofL (commit c.before)) (ofL (appKey L c.prog)) inst c.nonce c.slot

theorem tx_words (c : Call) : (ofL c.tx).words = c.tx := ofL_words (chain_length _)
theorem commit_words (d : List Word) : (ofL (PrivateRun.commit d)).words = PrivateRun.commit d := ofL_words (chain_length _)

theorem claim_turbo {L : Layout} {c : Call} (hk : c.key.length = 4) (inst : Dg) : c.claim L inst.words = (chain turbo (claimBlocks L c inst)).words := by
  rw [← chain_turbo]
  simp only [claimBlocks, legOf, callOf, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Call.claim, ofL_words hk,
    tx_words, commit_words, ofL_words (key_length L c.prog)]
  rfl

/-! ## The run -/

open SbpfChipletSound (Stmt spongeH chainT)
open SbpfWordSem (Dig)
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine

/-- A program: its code, entry and read-only data. -/
structure Prog where
  code : List Word
  entry : Word
  ro : SbpfWordSem.ByteList

/-- **The statement of a call**: the program in sBPF v3 from the runtime's entry registers, with a stack of 64 frames, a heap of 32 KiB and an
input of `inputLen` bytes, no invocation, touching the call's words, to an exit code of zero. -/
def stmtOf (args more : Nat) (p : Prog) (c : Call) : Stmt where
  ver := .v3
  code := p.code
  entry := p.entry
  ro := p.ro
  textVaddr := 0x100000000#64
  roVaddr := 0#64
  gaps := false
  regs := fun i => if i = 1 then PrivateRun.inputBase else if i = 10 then 0x200001000#64 else 0#64
  stackLen := 0x40000#64
  heapLen := 0x8000#64
  inputLen := BitVec.ofNat 64 (96 + 32 * (more + 1) + 10240 + 48 + 8 * args + 32)
  height := 1#64
  dict := c.dict.map fun e => ⟨e.addr, e.before, e.after⟩
  tape := []
  exitCode := 0#64
  cuUsed := c.units
  bus := (c.bus.getD 0 0#64, c.bus.getD 1 0#64, c.bus.getD 2 0#64, c.bus.getD 3 0#64, c.bus.getD 4 0#64, c.bus.getD 5 0#64)

abbrev K : Dig → Dig → Dig := spongeH 12 0x1f

theorem K_words (a b : Dig) : SbpfChipletSound.words (K a b) = PrivateRun.H (SbpfChipletSound.words a) (SbpfChipletSound.words b) := by
  rw [H_words rfl rfl]; rfl

theorem cells_words (tag : Word) : ∀ (l : List (Word × Word)) (i : Nat) (d : Dig),
    SbpfChipletSound.words (chainT K tag i d l) = cells tag i (SbpfChipletSound.words d) l
  | [], _, _ => rfl
  | c :: l, i, d => by
    rw [chainT, cells_words tag l, K_words]; rfl

/-- The digest a program is known by. -/
def Prog.digest (p : Prog) : List Word := SbpfChipletSound.words ((stmtOf 0 0 p ⟨[], [], [], [], 0, 0, 0, [], [], [], [], 0, 0, []⟩).progDigest K)

theorem regs_words (args more : Nat) (p : Prog) (c : Call) : SbpfChipletSound.words ((stmtOf args more p c).regsD K) = (layout args more).regs := by
  unfold Stmt.regsD SbpfChipletSound.regsDigest
  rw [K_words, K_words, K_words]; rfl

theorem calls_words (args more : Nat) (p : Prog) (c : Call) : SbpfChipletSound.words ((stmtOf args more p c).callsDigest K) = (layout args more).calls := by
  show SbpfChipletSound.words (K (K (SbpfWordSem.domCalls, 0#64, 0#64, 0#64) (0#64, 0#64, 0#64, 1#64)) (1#64, SbpfWordSem.domCalls, 0#64, 0#64)) = _
  rw [K_words, K_words]; rfl

theorem take_four {l : List Word} (h : l.length = 6) :
    SbpfChipletSound.words (l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64) = l.take 4 := by
  match l, h with
  | [_, _, _, _, _, _], _ => rfl

theorem root_words {args more : Nat} {p : Prog} {c : Call} (hp : p.digest = c.prog) (hb : c.bus.length = 6) :
    SbpfChipletSound.words ((stmtOf args more p c).root K) = c.root (layout args more) := by
  have hp' : SbpfChipletSound.words ((stmtOf args more p c).progDigest K) = c.prog := hp
  have pre : SbpfChipletSound.words ((stmtOf args more p c).preDigest K) = cells 1#64 0 PrivateRun.zero4 (c.dict.map fun e => (e.addr, e.before)) := by
    unfold Stmt.preDigest Stmt.preCells; rw [cells_words, stmtOf, List.map_map]; rfl
  have post : SbpfChipletSound.words ((stmtOf args more p c).postDigest K) = cells 2#64 0 PrivateRun.zero4 (c.dict.map fun e => (e.addr, e.after)) := by
    unfold Stmt.postDigest Stmt.postCells; rw [cells_words, stmtOf, List.map_map]; rfl
  show SbpfChipletSound.words (K (K (K (K _ _) (K _ _)) (K (_, c.bus.getD 4 0#64, c.bus.getD 5 0#64, 0#64)
    (K (_, _, 0#64, c.units) (c.bus.getD 0 0#64, c.bus.getD 1 0#64, c.bus.getD 2 0#64, c.bus.getD 3 0#64)))) _) = _
  rw [K_words, K_words, K_words, K_words, K_words, K_words, K_words, hp', pre, post, regs_words, calls_words, take_four hb]
  rfl

/-- The word machine ran whatever program the call's digest is of. -/
def Carries (args more : Nat) (c : Call) : Prop :=
  ∀ p : Prog, p.digest = c.prog → (stmtOf args more p c).Sized → (stmtOf args more p c).Proves

/-- **What a proof of the sBPF book gives of its root `r`**, `Bad` aside: every statement with that root holds. -/
def Runs (Bad : Dg → Prop) (r : Dg) : Prop := ∀ st : Stmt, st.Sized → SbpfChipletSound.words (st.root K) = r.words → st.Proves ∨ Bad r

/-- `callBook_trace_sound`, for every statement with the trace's root: a trace whose checks pass is a run, but for a collision in what it hashed or a
small check. -/
theorem trace_runs {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) (T : Trace) (r : Dg)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ SbpfCallRegions.callBook.srcs ∧ (SemVmRegionsEmit.SemReg.compile l.1).circuit.Sat l.2 ∧ (SemVmRegionsEmit.SemReg.compile l.1).FieldSat l.2)
    (hTab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (SemVmRegionsEmit.keccakSponge64Circuit 12 0x1f).Sat v ∧ spongeRec T j = spongeRecOf 12 v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (SemVmRegionsEmit.SemReg.compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (SemVmRegionsEmit.keccakSponge64Circuit 12 0x1f).Sat v ∧ compRec T t.1 p i = spongeRecOf 12 v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (SemVmRegionsEmit.SemReg.compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal 12 (p.vals.map w))
    (hPlain : T.stateAbi = none) (hMode : T.rootMode = .arenaHashPtr) (hEntry : (SemVmRegionsEmit.entryCircuit T.rootMode T.obl).Sat T.entry)
    (hCopy : T.RootCopy SemVmRegionsEmit.entryRecord) (hEn : T.entry SemVmRegionsEmit.entryWEn = BitVec.allOnes 64)
    (hRegion : T.entry SemVmRegionsEmit.entryWRegion = 0#64) (hStatus : T.entry SemVmRegionsEmit.entryWStatus = 0#64)
    (hFuel : (T.entry SemVmRegionsEmit.entryWFuelIn).toNat < 2 ^ 31)
    (hRoot : (List.range 4).map (fun j => T.entry (SemVmRegionsEmit.entryWSettledRoot j)) = r.words) :
    Runs (fun _ => (∃ st : Stmt, SbpfChipletSound.words (st.root K) = r.words ∧ SbpfChipletSound.Broken K T.spongeRel (st.blocks K)) ∨
      ∃ c ∈ T.checks (R := R) SbpfCallRegions.callBook, c.Small S) r := by
  intro st sized e
  have root : (T.entry (SemVmRegionsEmit.entryWSettledRoot 0), T.entry (SemVmRegionsEmit.entryWSettledRoot 1), T.entry (SemVmRegionsEmit.entryWSettledRoot 2),
      T.entry (SemVmRegionsEmit.entryWSettledRoot 3)) = st.root K := by
    have h := hRoot.trans e.symm
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, SbpfChipletSound.words, List.cons.injEq, and_true] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  rcases SbpfChipletSound.callBook_trace_sound S hS T hSat 12 0x1f hTab hComp hPerm hPlain hMode hEntry hCopy hEn hRegion hStatus hFuel st sized root with
    h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨st, e, h⟩)
  · exact .inr (.inr h)

/-! ## The links -/

/-- The claims' chain from `a` to `z`, a link a claim, each with a satisfying trace. `rs` are the runs' roots. -/
inductive Links (L : Layout) (inst : Dg) : Dg → List Dg → Dg → Prop where
  | nil (a : Dg) : Links L inst a [] a
  | cons {a b z r : Dg} {rs : List Dg} (w : Nat → Word) (sat : (linkCircuit L).Sat (inst.words ++ a.words ++ b.words ++ r.words) w)
      (t : Links L inst b rs z) : Links L inst a (r :: rs) z

/-- A call and the run it is of. -/
def Opens (L : Layout) (inst r : Dg) (c : Call) : Prop := ∃ a b : List Word, c.Ok L inst.words a b r.words

theorem links_open {L : Layout} (hL : L.Shaped) {inst : Dg} : ∀ {a z : Dg} {rs : List Dg}, Links L inst a rs z →
    ∃ cs : List Call, PanZk.Pool.SwapClear.Each (Opens L inst) rs cs ∧ z = chainFrom turbo a (cs.map fun c => chain turbo (claimBlocks L c inst))
  | _, _, _, .nil a => ⟨[], .nil, rfl⟩
  | _, _, _, .cons (a := a) (b := b) w sat t => by
    obtain ⟨c, ok⟩ := linkCircuit_sound hL rfl rfl rfl sat
    obtain ⟨cs, h, e⟩ := links_open hL t
    have hb : b = turbo a (chain turbo (claimBlocks L c inst)) := by
      have := ok.claim
      rw [claim_turbo ok.key, H_turbo] at this
      exact dg_of_words this
    exact ⟨c :: cs, .cons ⟨_, _, ok⟩ h, by rw [e, hb]; rfl⟩

/-! ## The child's verifiers -/

variable {P : Type}

open Classical in
/-- `be`, with calls of private programs as proofs of legs: one that opens, whose program ran, for the leg it is of. -/
noncomputable def withApps (args more : Nat) (inst : Dg) (be : Backend P) : Backend (P ⊕ Call) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (be.bytecode st) fun _ => false
  leg vk st p := p.elim (be.leg vk st) fun c => decide ((∃ r, Opens (layout args more) inst r c) ∧ Carries args more c ∧
    vk = wide (ofL (appKey (layout args more) c.prog)) ∧
    st = legSt (ofL c.tx) (ofL c.key) (ofL (commit c.after)) c.lam (c.before.getD 2 0#64) c.tok (ofL (commit c.before)) c.nonce c.slot)
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false

theorem withApps_sigs {H : Comp} {Q : Asked} {args more : Nat} {be : Backend P} {inst j : Dg} (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withApps args more j be) inst := fun tx key com d0 a d1 before vk nonce slot ps path ok =>
  let ⟨p, hp⟩ := h tx key com d0 a d1 before vk nonce slot ps path ok
  ⟨.inl p, hp⟩

def discharge (L : Layout) (c : Call) : Discharge (P ⊕ Call) :=
  .leg (ofL c.tx) (ofL c.key) (ofL (commit c.after)) c.lam (c.before.getD 2 0#64) c.tok (ofL (commit c.before)) (ofL (appKey L c.prog)) c.nonce c.slot (.inr c)

/-- What is hashed for the claims, by whoever opens them. -/
def claimInputs (L : Layout) (inst : Dg) (cs : List Call) : Queries :=
  chainInputs turbo Dg.zero (cs.map fun c => chain turbo (claimBlocks L c inst)) ++ cs.flatMap fun c => chainInputs turbo Dg.zero (claimBlocks L c inst)

/-- The blocks a collision may be of: the batch's trace's, the state's, the two public lists' and the claims'. -/
def allInputs (T : Trace) (s : L2State) (ds es : List (Dg × Word)) (L : Layout) (inst : Dg) (cs : List Call) : Queries :=
  settlementInputs T s ds es ++ claimInputs L inst cs

theorem each_carries {args more : Nat} {inst : Dg} {Bad : Dg → Prop} : ∀ {rs : List Dg} {l : List Call},
    PanZk.Pool.SwapClear.Each (Opens (layout args more) inst) rs l → (∀ r ∈ rs, Runs Bad r) → (¬ ∃ r ∈ rs, Bad r) →
    ∀ c ∈ l, Carries args more c ∧ ∃ r, Opens (layout args more) inst r c
  | _, _, .nil, _, _ => fun c hc => by cases hc
  | r :: rs, c :: l, .cons h t, runs, bad => fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨fun p hp sized => ?_, r, h⟩
      obtain ⟨_, _, ok⟩ := h
      rcases runs r List.mem_cons_self _ sized ((root_words hp ok.bus).trans ok.root.symm) with h | h
      · exact h
      · exact absurd ⟨r, List.mem_cons_self, h⟩ bad
    · exact each_carries t (fun r m => runs r (List.mem_cons_of_mem _ m)) (fun ⟨r, m, b⟩ => bad ⟨r, List.mem_cons_of_mem _ m, b⟩) x hx

theorem claims_of (L : Layout) (inst : Dg) (calls : List Call) : (calls.map (discharge (P := P) L)).map (Discharge.claim turbo inst) =
    calls.map fun c => chain turbo (claimBlocks L c inst) := by
  simp only [List.map_map, Function.comp_def, Discharge.claim, discharge, Discharge.blocks, claimBlocks]

/-- The kernel's half: a batch of the step book whose claims are of opened calls, each carried out. -/
theorem calls_settle {D : Asked} (nb : ¬ Broken turbo D) {inst post claims : Dg} {n : Word} {ds es : List (Dg × Word)} {s : L2State} (good : Good s)
    (deposits : List Deposit) {args more : Nat} {calls : List Call} (within : StateIn turbo D s) (rootin : RootIn turbo D s)
    (ok : ∀ c ∈ calls, Carries args more c ∧ ∃ r, Opens (layout args more) inst r c)
    (root : claims = chain turbo (calls.map fun c => chain turbo (claimBlocks (layout args more) c inst)))
    (hc : Covers D (claimInputs (layout args more) inst calls)) (hd : ChainIn turbo D Dg.zero (inBlocks ds)) (he : ChainIn turbo D Dg.zero (outBlocks es))
    {x : Left} (hx : BookStep turbo D (rootOf turbo s) inst post x) (hin : zeroAc.In turbo D x)
    (outs : (zeroAc.after turbo x).words = n :: (claims.words ++ ((chain turbo (inBlocks ds)).words ++ (chain turbo (outBlocks es)).words)))
    (nd : NextDeposits (bookCfg turbo D deposits) s.inbox ds) :
    ∃ acts t, applyAll (bookCfg turbo D deposits) (withApps args more inst (sigBackend turbo D inst)) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.2.toNat) := by
  obtain ⟨hc, hb⟩ := hc.split
  have hc := hc.chain
  rw [← claims_of (P := List (Dg × Dg) × List Dg)] at root hc
  rw [root] at outs
  have all : (calls.map (discharge (P := List (Dg × Dg) × List Dg) (layout args more))).all
      (Discharge.ok (H := turbo) (withApps args more inst (sigBackend turbo D inst))) = true := by
    refine List.all_eq_true.2 fun d hd => ?_
    obtain ⟨c, mc, rfl⟩ := List.mem_map.1 hd
    classical
    exact decide_eq_true ⟨(ok c mc).2, (ok c mc).1, rfl, rfl⟩
  have hashed : ∀ d ∈ calls.map (discharge (P := List (Dg × Dg) × List Dg) (layout args more)), d.Hashed turbo D inst := by
    intro d hd
    obtain ⟨c, mc, rfl⟩ := List.mem_map.1 hd
    exact ⟨Covers.chain fun a b h => hb a b (List.mem_flatMap.2 ⟨c, mc, h⟩), (fun _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  have r := settles_with_claims (bookCfg_ok nb deposits) (withApps_sigs (sigBackend_ok inst)) hx hin all hashed hc hd he outs good within rootin rfl nd
  obtain ⟨_, acts, t, run, gt, wt, rt, et, len, ex⟩ := r.resolve_left nb
  obtain ⟨_, _, hdg, _⟩ := outs_eq outs
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd hdg)
  exact ⟨acts, t, run, gt, et, by rw [hx.cursor nb good within rootin rfl gt wt rt et, d0], len, ex⟩

/-- **A private child's batch.** `rs` are the roots of the runs, for each of which there is a proof of the sBPF book; the links go from no claim to
all of the batch's. -/
theorem private_l3_svm_settles_on_public_l2 {R : Type} [LawfulField R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Qopen : List R → R → Bool) (hQ : ∀ x e, Qopen x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (rows : Nat) (inst post claims : Dg) (n : Word) (ds es : List (Dg × Word))
    (bank : Nat → R) (A : List R → Adv R) (s : L2State) (good : Good s) (reg : RegisteredMints turbo s) (deposits : List Deposit)
    (args more : Nat) {Bad : Dg → Prop} {rs : List Dg} (links : Links (layout args more) inst Dg.zero rs claims) (runs : ∀ r ∈ rs, Runs Bad r) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    ShapeOk G T → BookRuns cs node G solanaSquaredStepBook T →
    BatchRuns S Qopen cs rows G sh W (rootOf turbo s) inst post n ds es claims →
    (∀ i (h : i < ds.length), deposits[s.inbox + i]? = some ⟨native, (ds[i]).2.toNat, wide (ds[i]).1⟩) →
    ∃ calls : List Call, PanZk.Pool.SwapClear.Each (Opens (layout args more) inst) rs calls ∧
      let D : Asked := fun a b => (a, b) ∈ allInputs T s ds es (layout args more) inst calls
      let cfg := bookCfg turbo D deposits
      ((∀ c ∈ calls, Carries args more c) ∧
        ∃ acts t, applyAll cfg (withApps args more inst (sigBackend turbo D inst)) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
          t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.2.toNat)) ∨
      Broken turbo D ∨ (∃ r ∈ rs, Bad r) ∨ Few S Qopen cs (totalBound R G T rows) bank A := by
  intro G T hsh hruns checks nd
  obtain ⟨calls, opens, root⟩ := links_open (layout_shaped args more) links
  refine ⟨calls, opens, ?_⟩
  intro D cfg
  by_cases few : Few S Qopen cs (totalBound R G T rows) bank A
  · exact .inr (.inr (.inr few))
  by_cases nb : Broken turbo D
  · exact .inr (.inl nb)
  by_cases bad : ∃ r ∈ rs, Bad r
  · exact .inr (.inr (.inl bad))
  -- What was hashed is among the blocks.
  have all : Covers D (allInputs T s ds es (layout args more) inst calls) := fun _ _ h => h
  obtain ⟨hset, hcl⟩ := Covers.split all
  unfold settlementInputs at hset
  obtain ⟨ht, hset⟩ := hset.split
  obtain ⟨hs, hset⟩ := hset.split
  obtain ⟨hd, he⟩ := hset.split
  obtain ⟨w, ri⟩ := hs.state reg
  have ok := each_carries opens runs bad
  obtain ⟨x, hx, hin, outs⟩ := hiding_step S hS h2 G sh W hW hsh (HiddenTiled.step_apart sh logK W).1
    Qopen hQ node h0 h1 hnd cs hruns _ inst post n ds es rows checks bank A few D ht
  exact .inl ⟨fun c m => (ok c m).1, calls_settle nb good deposits w ri ok root hcl hd.chain he.chain hx hin outs nd⟩

/-! ## What the child's vault gains -/

/-- The deposits from the `n`th of the queue to the `m`th. -/
def paidIn (cfg : Config) (n m : Nat) (a : Asset) : Int := net (((cfg.deposits.drop n).take (m - n)).map fun d => (d.asset, (d.amount : Int))) a

theorem paidIn_self (cfg : Config) (n : Nat) (a : Asset) : paidIn cfg n n a = 0 := by simp [paidIn, net]

theorem paidIn_next {cfg : Config} {n m : Nat} {d : Deposit} (h : cfg.deposits[n]? = some d) (le : n + 1 ≤ m) (a : Asset) :
    paidIn cfg n m a = (if d.asset = a then (d.amount : Int) else 0) + paidIn cfg (n + 1) m a := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  unfold paidIn
  rw [List.drop_eq_getElem_cons lt, e, show m - n = (m - (n + 1)) + 1 by omega, List.take_succ_cons, List.map_cons, net]

theorem amounts_append (l m : List (Asset × Nat)) (a : Asset) : net (amounts (l ++ m)) a = net (amounts l) a + net (amounts m) a := by
  simp only [amounts, List.map_append, net_append]

/-- One action: the vault gains the deposit it takes in, less what leaves; and the queue moves by one for a deposit. -/
theorem vault_moves {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') (a : Asset) :
    (s'.inbox = s.inbox ∧ net s'.vault a = net s.vault a - net (amounts (exitsOf act)) a) ∨
      ∃ d, cfg.deposits[s.inbox]? = some d ∧ s'.inbox = s.inbox + 1 ∧
        net s'.vault a = net s.vault a + (if d.asset = a then (d.amount : Int) else 0) - net (amounts (exitsOf act)) a := by
  cases act with
  | exec e =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears h).2
    exact .inl ⟨rfl, by simp only [net_adjust, net_neg, exitsOf]; omega⟩
  | register vk => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩
  | create k vk floor c p =>
    simp only [apply] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩
    · cases h
  | upgrade k vk auth p =>
    simp only [apply] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := rekey_some h; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    obtain rfl := (Option.some.inj h).symm
    exact .inr ⟨d, ed, rfl, by simp only [net_bump, exitsOf, amounts, List.map_nil, net]; omega⟩
  | refund d =>
    obtain ⟨hd, _, rfl⟩ := refund_some h
    exact .inr ⟨d, hd, rfl, by simp only [exitsOf, amounts, List.map_cons, List.map_nil, net]; omega⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩

/-- A batch: the vault gains the deposits it takes in, less what leaves. -/
theorem vault_gains {cfg : Config} {be : Backend P} (a : Asset) : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
    s.inbox ≤ s'.inbox ∧ net s'.vault a = net s.vault a + paidIn cfg s.inbox s'.inbox a - net (amounts (acts.flatMap exitsOf)) a
  | [], s, s', h => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨Nat.le_refl _, by simp [paidIn_self, amounts, net]⟩
  | act :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    obtain ⟨le, ih⟩ := vault_gains a acts h
    rw [List.flatMap_cons, amounts_append]
    rcases vault_moves e a with ⟨i, v⟩ | ⟨d, hd, i, v⟩
    · rw [i] at le ih; exact ⟨le, by omega⟩
    · rw [i] at le ih
      exact ⟨by omega, by rw [paidIn_next hd le]; omega⟩

/-! ## Conservation -/

/-- **A private child cannot inflate its parent.** The parent's kernel, under any verifiers, takes a transaction with one leg of the child's account.
The child's kernel, under any verifiers, took actions from `t` to `t'`, and the leg moves the deposits they take in less what they pay (what the
parent checks of the names in the leg). Then of every asset: the parent holds more by what its own vault gained and no more; its port for the
child is not below zero; and the port less the child's holdings is what it was. Whoever has the child's keys, and whatever its proofs hide. -/
theorem private_l3_cannot_inflate_public_l2 {P₂ P₃ : Type} {cfg : Config} {be : Backend P₂} {s s' : L2State} {e : Exec P₂}
    (parent : apply cfg be s (.exec e) = some s') {g : Leg P₂} {gs hs : List (Leg P₂)} (mine : e.legs = gs ++ g :: hs)
    (once : g.key ∉ gs.map (·.key) ∧ g.key ∉ hs.map (·.key)) (plain : e.writes = []) {v : SolanaSquared.VkAccount}
    (at_ : SolanaSquared.get g.key s.accounts = some (.vk v))
    {cfg' : Config} {be' : Backend P₃} {t t' : L2State} {acts : List (Action P₃)} (child : applyAll cfg' be' t acts = some t')
    (moves : ∀ a, net (ofDeltas g.deltas) a = paidIn cfg' t.inbox t'.inbox a - net (amounts (acts.flatMap exitsOf)) a) :
    (∀ a, supply s' a - supply s a = net s'.vault a - net s.vault a) ∧
    ∃ v', SolanaSquared.get g.key s'.accounts = some (.vk v') ∧ solvent v'.port = true ∧
      ∀ a, net v'.port a - supply t' a = net v.port a - supply t a := by
  refine ⟨fun a => SolanaSquared.apply_conserves parent a, ?_⟩
  obtain ⟨_, _, l, w, l', hw, hl, _, _, rfl⟩ := clear_some (exec_clears parent).2
  rw [plain] at hw
  simp only [SolanaSquared.writeAll, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, _⟩ := hw
  rw [mine] at hl
  have split_ : ∀ (gs : List (Leg P₂)) {a : SolanaSquared.Ledger}, SolanaSquared.legAll be e.tx s.slot a (gs ++ g :: hs) = some l' →
      ∃ b c, SolanaSquared.legAll be e.tx s.slot a gs = some b ∧ SolanaSquared.leg be e.tx s.slot b g = some c ∧
        SolanaSquared.legAll be e.tx s.slot c hs = some l' := by
    intro gs
    induction gs with
    | nil =>
      intro a h
      simp only [List.nil_append, SolanaSquared.legAll] at h
      split at h
      · cases h
      · rename_i c e; exact ⟨a, c, rfl, e, h⟩
    | cons x gs ih =>
      intro a h
      simp only [List.cons_append, SolanaSquared.legAll] at h ⊢
      split at h
      · cases h
      · exact ih h
  obtain ⟨b, c, hb, hc, hr⟩ := split_ gs hl
  obtain ⟨u, gu, _, sol, rfl⟩ := SolanaSquared.leg_some hc
  rw [SolanaSquared.legAll_other gs hb once.1, at_] at gu
  obtain rfl := SolanaSquared.Account.vk.inj (Option.some.inj gu)
  refine ⟨v.after g, ?_, sol, fun a => ?_⟩
  · show SolanaSquared.get g.key l' = _
    rw [SolanaSquared.legAll_other hs hr once.2, SolanaSquared.get_put, ite_eq_left rfl]
  · have h₁ := (vault_gains a acts child).2
    have h₂ := solanaSquared_zero_inflation a acts child
    have h₃ := moves a
    simp only [SolanaSquared.VkAccount.after, net_adjust]
    omega

open PanZk.Zkvm.FractalSolanaSquared (Inst Kids Event) in
/-- **L1, a public child and its private child**: `l1` are what L1's accounts have, `port₂` what it holds for the child, whose accounts have `l2` and
which holds `port₃` for its own child, whose accounts have `l3`. After any events at any level nothing was made, and what the three have is what
there was, if the ports covered the children before. -/
theorem three_levels (l1 port₂ l2 port₃ l3 : FractalSolanaSquared.Amounts) (h₂ : ∀ a, l2 a + port₃ a = port₂ a) (h₃ : ∀ a, l3 a = port₃ a)
    (es : List Event) :
    let t : Inst := .live l1 (.cons port₂ (.live l2 (.cons port₃ (.live l3 .nil) .nil)) .nil)
    (∀ a, (t.run es).total a = l1 a + port₂ a) ∧ (∀ a, (t.run es).liveFree a + (t.run es).foreignEscrow a = l1 a + l2 a + l3 a) ∧
      (t.run es).Backed := by
  intro t
  have b : t.Backed := by
    refine ⟨⟨fun _ a => ?_, ⟨⟨fun _ a => ?_, trivial⟩, trivial⟩⟩, trivial⟩
    · simp only [Inst.total, Kids.ports]; have := h₂ a; omega
    · simp only [Inst.total, Kids.ports]; have := h₃ a; omega
  obtain ⟨h, back, dec, _⟩ := FractalSolanaSquared.fractal_conservation_all_depths t rfl b es
  refine ⟨fun a => (h a).trans (by simp only [t, Inst.total, Kids.ports]; omega), fun a => (dec a).trans ?_, back⟩
  have := h₂ a; have := h₃ a
  simp only [t, Inst.total, Kids.ports]; omega

/-! ## What is seen -/

/-- What the leg of a private child shows beside its proofs' messages. -/
structure Seen where
  pre : Dg
  post : Dg
  deposits : List (Dg × Word)
  exits : List (Dg × Word)
  /-- How many actions the batch has, and the digest of its claims. -/
  acts : Word
  claims : Dg
  /-- For each run: its root, the claims' digest up to it, its fuel before and after, and where its result is. -/
  runs : List (Dg × Dg × Word × Word × Word)

/-- **The messages of the proofs are simulated from their shapes**: of the batch's, and of the `n` runs' and links', whose masks lie one after another.
Whatever the child's accounts, programs and transfers are, a test of all the masked messages accepts as many banks of the provers' as of the
simulator's, which has the shapes. -/
theorem private_l3_views_simulated {R : Type} [LawfulCommRing R] (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S)
    (batch : List HiddenHvzk.Shape) (runs : List (List HiddenHvzk.Shape)) (N : Nat) (hN : HiddenHvzk.next 0 (batch ++ runs.flatten) ≤ N)
    (rs : List (Block × R × Clear R)) (hb : rs.map (·.1) = HiddenHvzk.blocks 0 (batch ++ runs.flatten)) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (rs.map fun r => view r.1 r.2.1 r.2.2 (bankOf l))).length =
      ((tuples S N).filter fun l => D ((HiddenHvzk.blocks 0 (batch ++ runs.flatten)).map fun b => simView b (bankOf l))).length :=
  HiddenHvzk.views_simulated_of_shapes h2 S hS hall 0 _ N hN rs hb D

/-! ## A claim without its call -/

/-- **Without the links a child's owner says what its programs did.** A leg of a private program's account whose call is of another program, or moves
something else, is no leg under these verifiers, whatever program ran. -/
#tooth tooth_leg_of_another_call : ∀ {args more : Nat} {inst : Dg} {be : Backend P} {c : Call} {vk : SolanaSquared.Digest} {st : LegStatement},
    (vk ≠ wide (ofL (appKey (layout args more) c.prog)) ∨ st.after ≠ wide (ofL (commit c.after)) ∨ st.before ≠ wide (ofL (commit c.before))) →
    (withApps args more inst be).leg vk st (.inr c) = false := by
  intro args more inst be c vk st h
  classical
  refine decide_eq_false fun ⟨_, _, e₁, e₂⟩ => ?_
  subst e₂
  rcases h with h | h | h
  · exact h e₁
  · exact h rfl
  · exact h rfl

#assert_std_axioms H_words claim_turbo root_words trace_runs links_open calls_settle private_l3_svm_settles_on_public_l2 vault_gains
  private_l3_cannot_inflate_public_l2 three_levels private_l3_views_simulated tooth_leg_of_another_call

end PanZk.Zkvm.PrivateL3
