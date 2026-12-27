-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PrivateTier
import PanZk.Zkvm.SbpfHostSound
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.SemVmHiddenSettlement
import PanZk.Zkvm.SemVmHiddenHvzk

/-!
# A private child ledger of Solana programs, settled in a public one

The child is a step ledger whose batch is one hiding proof of `solanaSquaredStepBook`. Its accounts are Solana's, with an owner, lamports and data, and its transactions run deployed bytecode whose
programs invoke each other. What a transaction wrote is a claim. The parent is not shown it: it has the digest of all claims, and hiding proofs, each padded to a room (`PrivateTier`), of

* each run of a program, by the sparse sBPF book, of which it sees a root under a salt;
* a run of the *private runtime* (`panzk/crates/private-runtime`), a program of the same book that is given the messages, the accounts and what the runs touched and asked, and publishes the digest of the
  instance, the claims and the runs' roots (`answered`); and that run's answers, by `hostBook`.

* `private_l3_vouched`: from the last two: the word machine ran the runtime to a clean exit, its hashes are the hashes, it published that digest (`Vouched`), and every block that it asked to be
  hashed was hashed in the host's trace.
* `private_l3_svm_settles_on_public_l2`: with a runtime that publishes only claims it has established (`RuntimeSound`), those proofs, for a pre-state of any size, are of a list of transactions, each established, and
  of actions of the child's kernel that take in the deposits and pay the exits that the parent names, from the state under `pre` to one under `post`. Otherwise two blocks collide among those that what the
  theorem is given fixes (`privateAsked`: the batch's trace's, the state's, the public lists', the chain that the runtime published, and every block hashed in its host's trace), a proof is of a trace
  with a small check, or the batch's verifier accepts on few of its coins. The transactions are not the reader's to choose: their blocks are among those the runtime asked.
* `private_l3_cannot_inflate_public_l2`: the parent's kernel accepts the child's leg. Then nothing is made in the parent, the parent's port for the child is not below zero, and it covers the child's holdings
  after as before. This asks nothing of the runtime.
* `three_levels`: `fractal_conservation_all_depths` for L1, a public child and its private child.
* `private_l3_views_simulated`, `private_l3_seen`: the messages of all the proofs are simulated from the circuits' shapes, which are the tier's, and all that is public beside them is a function of the tier and of
  `Seen`: the roots, the flows, and digests under salts. How long a run was is not in it.

`RuntimeSound` is about one program, by its bytecode, and is a hypothesis here. The bytecode is what `cargo build-sbf` makes of `private-runtime`, whose rules are those of `sbpf_zk_exec::cpi`.
-/

namespace PanZk.Zkvm.PrivateL3

open PanZk.Zkvm.SolanaSquared (L2State Config Backend Action Exec Leg LegStatement SvmStatement Evidence Account Asset native net net_append supply apply applyAll solvent
  ofDeltas amounts adjust net_adjust net_neg net_bump clear_some exec_clears rekey_some refund_some create_some solanaSquared_zero_inflation Deposit neg bump)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemVmLinks HiddenPlacement HiddenBookSound HiddenSponge HiddenRows
open PanZk.Zkvm.SbpfWordSem (Dig CallRecord)
open PanZk.Zkvm.SbpfChipletSound (Stmt Clash Queried spongeH eq_of_no_clash)
open PanZk.Zkvm.SbpfSparse (sparseCallBook)
open PanZk.Zkvm.SbpfSparseSound (sparseProgDigest sparseRoot sparseBlocks sparseCallBook_trace_sound sparseCallBook_linksWF sparseCallBook_costs)
open PanZk.Zkvm.SbpfHost (Ask Last hostBook hostRoot hostBlocks hostBook_trace_sound hosted_run_proves ranFrom CleanRun Crash startBlocks chainBlocksD)
open PanZk.Zkvm.PrivateTier (Checked Room Pinned)
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## One hash -/

/-- The compression of the sBPF books. -/
abbrev K : Dig → Dig → Dig := spongeH 12 0x1f

def dig (x : Dg) : Dig := (x.a, x.b, x.c, x.d)

/-- It is the step book's. -/
theorem dig_turbo (a b : Dg) : dig (turbo a b) = K (dig a) (dig b) := rfl

theorem dig_inj {a b : Dg} (h : dig a = dig b) : a = b := by
  cases a; cases b; simp only [dig, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-! ## What the runtime publishes -/

/-- The digest of the instance, the claims' digest and the runs' roots. -/
def answered (inst claims : Dg) (roots : List Dg) : Dg := chain turbo (inst :: claims :: roots)

/-- The blocks that a chain hashes. -/
abbrev chainBlocks (s : Dig) (l : List Dig) : List (Dig × Dig) := chainBlocksD K s l

/-- What the runtime asked to be hashed. -/
def askedBlocks (asks : List Ask) : List (Dig × Dig) := asks.flatMap fun a => chainBlocks a.from_ a.over

/-- **The runtime vouches for the claims and the roots.** The word machine ran the program of `rt` from its entry state, over some memory, to a clean exit; each of its invocations was one of `asks`, answered by the
hash, and the last published `answered inst claims roots`. -/
def Vouched (rt : Stmt) (inst claims : Dg) (roots : List Dg) (asks : List Ask) : Prop :=
  ∃ (last : Last) (rows : List SbpfChipletSound.Touched) (cu : Word),
    let execution := ranFrom rt rows (asks.map (Ask.record K) ++ [last.record (dig (answered inst claims roots))]) cu
    execution.Proves ∧ CleanRun execution

/-- What a check of two traces lets through beside a run that was answered: two blocks that they or a verifier hashed collide, or a check of a trace is small. -/
def Slip {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (rt : Stmt) (says : Dig) (run : Dig) (TH TR : Trace) : Prop :=
  Clash K TH.spongeRel (hostBlocks K (sparseProgDigest rt K) (rt.regsD K) run says) ∨ Crash K TR.spongeRel TH.spongeRel (startBlocks K rt) ∨
    (∃ c ∈ TH.checks (R := R) hostBook, c.Small S) ∨ ∃ c ∈ TR.checks (R := R) sparseCallBook, c.Small S

/-- **What the parent has of the claims.** A proof of the host's book and one of the sparse book, that name one run `run` of the runtime, are of a run that vouches, and every block that
the run asked to be hashed was hashed in the host's trace. -/
theorem private_l3_vouched {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) (rt : Stmt) (code : 0 < rt.code.length ∧ rt.code.length < 2 ^ 64)
    (ro : rt.ro.length < 2 ^ 64) {inst claims : Dg} {roots : List Dg} {run : Dig} {TH TR : Trace}
    (host : Checked hostBook 12 0x1f TH (hostRoot K (sparseProgDigest rt K) (rt.regsD K) run (dig (answered inst claims roots))))
    (ran : Checked sparseCallBook 12 0x1f TR run) :
    (∃ asks, Vouched rt inst claims roots asks ∧ ∀ x ∈ askedBlocks asks, Queried K TH.spongeRel x) ∨ Slip S rt (dig (answered inst claims roots)) run TH TR := by
  rcases hostBook_trace_sound S hS TH host.sat 12 0x1f host.tab host.comp host.perm host.plain host.mode host.entry host.copy host.en host.region host.status host.fuel
    host.root with ⟨dict, cu, count, salt, tape, hosted⟩ | bad | few
  rotate_left
  · exact .inr (.inl bad)
  · exact .inr (.inr (.inr (.inl few)))
  rcases SbpfChipletSound.trace_runs sparseCallBook sparseCallBook_linksWF sparseCallBook_costs S hS TR ran.sat 12 0x1f ran.tab ran.comp ran.perm ran.plain ran.mode ran.entry
    ran.copy ran.en ran.region ran.status with ⟨hrec, hroot, hH⟩ | few
  rotate_left
  · exact .inr (.inr (.inr (.inr few)))
  rcases hosted_run_proves hH ran.fuel hrec rt code ro (hroot.trans ran.root) hosted with ⟨rows, -, ok, clean⟩ | bad
  · obtain ⟨asks, last, e, q⟩ := hosted.answered
    refine .inl ⟨asks, ⟨last, rows, cu, by rw [← e]; exact ⟨ok, clean⟩⟩, fun x hx => ?_⟩
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    exact q a ha x hx
  · exact .inr (.inr (.inl bad))

/-! ## Claims that a judge has established -/

/-- The claim of a transaction, whole, and what established it for the judge. -/
structure Told (E : Type) where
  tx : Dg
  slot : Word
  fee : Word
  items : List EvItem
  by_ : E

/-- The claim is one that the ledger's program makes, signed and not ordered, and the judge took it. -/
def Told.Ok {E : Type} (judge : SvmStatement → E → Bool) (t : Told E) : Prop :=
  ((t.items.filterMap EvItem.write?).map (·.1)).Nodup ∧ t.items.all EvItem.good = true ∧ orderedAs t.items (Evidence.bytecode t.by_) = true ∧
    judge (stOf t.tx t.slot t.fee t.items) t.by_ = true

def Told.claim {E : Type} (t : Told E) : Dg := chain turbo (evBlocks turbo t.tx t.slot t.fee t.items)

/-- `be`, and the judge for what Solana's programs wrote. -/
def withJudge {P E : Type} (judge : SvmStatement → E → Bool) (be : Backend P) : Backend (P ⊕ E) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (be.bytecode st) (judge st)
  ordered st p := p.elim (be.ordered st) fun _ => false
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false

variable {P E : Type}

theorem withJudge_sigs {H : Comp} {Q : Asked} {judge : SvmStatement → E → Bool} {be : Backend P} {inst : Dg} (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withJudge judge be) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still ok :=
    let ⟨p, hp⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
    ⟨.inl p, hp⟩
  change vk key next n ps path few hu ok :=
    let ⟨p, hp⟩ := h.change vk key next n ps path few hu ok
    ⟨.inl p, hp⟩

def Told.discharge (P : Type) (t : Told E) : Discharge (P ⊕ E) := .evidence t.tx t.slot t.fee t.items (.bytecode (.inr t.by_))

theorem told_ok {judge : SvmStatement → E → Bool} {be : Backend P} {t : Told E} (h : t.Ok judge) :
    (t.discharge P).ok (H := turbo) (withJudge judge be) = true := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [Told.discharge, Discharge.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-- What is hashed for an item. -/
def itemInputs (tx : Dg) : EvItem → Queries
  | .write k old new => chainInputs turbo Dg.zero [leafOf turbo k old, leafOf turbo k (some new)] ++ (chainInputs turbo Dg.zero (enc (wide k) new) ++
      old.toList.flatMap fun a => chainInputs turbo Dg.zero (enc (wide k) a))
  | .call key com d0 a d1 => chainInputs turbo Dg.zero (callOf tx key com d0 a d1)
  | .exit _ | .sent _ _ | .posted => []

/-- What is hashed for the claims, by whoever knows them. -/
def toldInputs (told : List (Told E)) : Queries :=
  chainInputs turbo Dg.zero (told.map Told.claim) ++
    told.flatMap fun t => chainInputs turbo Dg.zero (evBlocks turbo t.tx t.slot t.fee t.items) ++ t.items.flatMap (itemInputs t.tx)

theorem told_hashed {D : Asked} {inst : Dg} {told : List (Told E)} (h : Covers D (toldInputs told)) : ∀ t ∈ told, (t.discharge P).Hashed turbo D inst := by
  intro t ht
  have h : Covers D (chainInputs turbo Dg.zero (evBlocks turbo t.tx t.slot t.fee t.items) ++ t.items.flatMap (itemInputs t.tx)) :=
    fun a b m => h.split.2 a b (List.mem_flatMap.2 ⟨t, ht, m⟩)
  refine ⟨h.split.1.chain, (fun _ _ _ _ _ h => nomatch h), fun tx slot fee items e he x hx => ?_⟩
  obtain ⟨rfl, _, _, rfl, _⟩ := Discharge.evidence.inj he
  have hi : Covers D (itemInputs t.tx x) := fun a b m => h.split.2 a b (List.mem_flatMap.2 ⟨x, hx, m⟩)
  cases x with
  | write k old new =>
    obtain ⟨h1, h2⟩ := Covers.split hi
    obtain ⟨h2, h3⟩ := h2.split
    exact ⟨h1.chain, h2.chain, fun a ea => Covers.chain fun x y m => h3 x y (List.mem_flatMap.2 ⟨a, by rw [ea]; exact List.mem_singleton_self a, m⟩)⟩
  | call => exact Covers.chain hi
  | exit | sent | posted => trivial

/-- **The runtime publishes only what it has established.** Whenever it vouches for claims and roots, and what it hashed for the roots are of runs that the word machine made, there are transactions of which
the claims are, each taken by the judge, and the runtime asked for every block of their claims to be hashed (`toldInputs`); or two of the blocks that it asked, or of the chain of what it is said to have
published, have one digest. `known` are the blocks hashed for the programs' own digests.

This is what the program does: it chains each block of a claim through its host (`transaction.rs`, `claim`: the transaction's name, each written account's leaf and the pair of them, each call, the claim
over all), joins the claims, and publishes `chain(0, inst :: claims :: roots)`, all by asks. So for another `claims` or `roots` with the published digest, that chain and the asked ones collide. Of no
list of transactions does it say more than the run asked. -/
def RuntimeSound (judge : SvmStatement → E → Bool) (rt : Stmt) (inst : Dg) (known : List (Dig × Dig)) : Prop :=
  ∀ (claims : Dg) (roots : List Dg) (asks : List Ask), Vouched rt inst claims roots asks →
    (∀ r ∈ roots, ∀ (st : Stmt) (salt : Dig), st.Sized → dig r = sparseRoot st K salt → (∀ x ∈ sparseBlocks st K salt, x ∈ askedBlocks asks ++ known) → st.Proves) →
    (∃ told : List (Told E), claims = chain turbo (told.map Told.claim) ∧ (∀ t ∈ told, t.Ok judge) ∧ ∀ b ∈ toldInputs told, (dig b.1, dig b.2) ∈ askedBlocks asks) ∨
      Broken turbo (fun a b => (dig a, dig b) ∈ askedBlocks asks ∨ (a, b) ∈ chainInputs turbo Dg.zero (inst :: claims :: roots))

/-- **The blocks a collision may be of**, all of them fixed by what the theorem is given: the batch's trace's, the state's and the two public lists' (`settlementInputs`), the chain of what the
runtime published, and every block hashed in the trace of the runtime's host. -/
def privateAsked (T : Trace) (s : L2State) (ds es : List Crossing) (inst claims : Dg) (roots : List Dg) (TH : Trace) : Asked := fun a b =>
  (a, b) ∈ settlementInputs T s ds es ∨ (a, b) ∈ chainInputs turbo Dg.zero (inst :: claims :: roots) ∨ Queried K TH.spongeRel (dig a, dig b)

theorem broken_mono {Q Q' : Asked} (h : ∀ a b, Q a b → Q' a b) : Broken turbo Q → Broken turbo Q'
  | .inl ⟨a, b, c, d, q1, q2, ne, e⟩ => .inl ⟨a, b, c, d, h _ _ q1, h _ _ q2, ne, e⟩
  | .inr ⟨a, b, q, e⟩ => .inr ⟨a, b, h _ _ q, e⟩

/-- The kernel's half: a batch of the step book whose claims the judge took. -/
theorem told_settle {D : Asked} (nb : ¬ Broken turbo D) {inst post claims : Dg} {n : Word} {ds es : List Crossing} {s : L2State} (good : Good s) {judge : SvmStatement → E → Bool}
    (deposits : List Deposit) {told : List (Told E)} (within : StateIn turbo D s) (rootin : RootIn turbo D s) (ok : ∀ t ∈ told, t.Ok judge)
    (root : claims = chain turbo (told.map Told.claim)) (hc : Covers D (toldInputs told)) (hd : ChainIn turbo D Dg.zero (inBlocks ds)) (he : ChainIn turbo D Dg.zero (outBlocks es))
    {x : Left} (hx : BookStep turbo D (rootOf turbo s) inst post x) (hin : zeroAc.In turbo D x)
    (outs : (zeroAc.after turbo x).words = n :: (claims.words ++ ((chain turbo (inBlocks ds)).words ++ (chain turbo (outBlocks es)).words)))
    (nd : NextDeposits turbo D (bookCfg turbo D deposits) s.inbox ds) :
    ∃ acts t, applyAll (bookCfg turbo D deposits) (withJudge judge (sigBackend turbo D inst)) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays turbo := by
  have same : (told.map (Told.discharge (Sig × List Dg))).map (Discharge.claim turbo inst) = told.map Told.claim := by
    simp only [List.map_map]; rfl
  have hc' := hc.split.1.chain
  rw [← same] at root hc'
  rw [root] at outs
  have all : (told.map (Told.discharge (Sig × List Dg))).all (Discharge.ok (H := turbo) (withJudge judge (sigBackend turbo D inst))) = true := by
    refine List.all_eq_true.2 fun d hd => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
    exact told_ok (ok t ht)
  have hashed : ∀ d ∈ told.map (Told.discharge (Sig × List Dg)), d.Hashed turbo D inst := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
    exact told_hashed hc t ht
  have r := settles_with_claims (bookCfg_ok nb deposits) (withJudge_sigs (sigBackend_ok inst)) hx hin all hashed hc' hd he outs good within rootin rfl nd
  obtain ⟨_, acts, t, run, gt, wt, rt, et, len, ex⟩ := r.resolve_left nb
  obtain ⟨_, _, hdg, _⟩ := outs_eq outs
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd hdg)
  exact ⟨acts, t, run, gt, et, by rw [hx.cursor nb good within rootin rfl gt wt rt et, d0], len, ex⟩

/-- The same runtime requests cover every block of the judged claims and
occur in the host trace. This evidence is available even before the parent
checks its deposit queue. -/
theorem private_l3_svm_settles_on_public_l2 {R : Type} [LawfulField R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : HiddenBookSound.Shape) (logK : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Qopen : List R → R → Bool) (hQ : ∀ x e, Qopen x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (rows : Nat) (inst post claims : Dg) (n : Word) (ds es : List Crossing)
    (bank : Nat → R) (A : List R → Adv R) (s : L2State) (good : Good s) (reg : RegisteredMints turbo s) (deposits : List Deposit)
    (judge : SvmStatement → E → Bool) (rt : Stmt) (code : 0 < rt.code.length ∧ rt.code.length < 2 ^ 64) (ro : rt.ro.length < 2 ^ 64) (known : List (Dig × Dig))
    (sound : RuntimeSound judge rt inst known) {roots : List Dg} {run : Dig} {TH TR : Trace} (Ts : List Trace)
    (host : Checked hostBook 12 0x1f TH (hostRoot K (sparseProgDigest rt K) (rt.regsD K) run (dig (answered inst claims roots))))
    (ran : Checked sparseCallBook 12 0x1f TR run) (runs : ∀ r ∈ roots, ∃ T ∈ Ts, Checked sparseCallBook 12 0x1f T (dig r)) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    ShapeOk G T → BookRuns cs node G solanaSquaredStepBook T →
    BatchRuns S Qopen cs rows G sh W (rootOf turbo s) inst post n ds es claims →
    let D := privateAsked T s ds es inst claims roots TH
    let cfg := bookCfg turbo D deposits
    Broken turbo D ∨
    (∃ (told : List (Told E)) (asks : List Ask), claims = chain turbo (told.map Told.claim) ∧ (∀ t ∈ told, t.Ok judge) ∧
      Vouched rt inst claims roots asks ∧ (∀ x ∈ askedBlocks asks, Queried K TH.spongeRel x) ∧
      (∀ b ∈ toldInputs told, (dig b.1, dig b.2) ∈ askedBlocks asks) ∧
      (NextDeposits turbo D cfg s.inbox ds →
        (∃ acts t, applyAll cfg (withJudge judge (sigBackend turbo D inst)) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
            t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays turbo) ∨
        Few S Qopen cs (totalBound R G T rows) bank A)) ∨
    (∃ T ∈ Ts, Crash K T.spongeRel TH.spongeRel known ∨ ∃ c ∈ T.checks (R := R) sparseCallBook, c.Small S) ∨
    Slip S rt (dig (answered inst claims roots)) run TH TR := by
  intro G T hsh hruns checks D cfg
  rcases private_l3_vouched S hS rt code ro host ran with ⟨asks, vouched, qa⟩ | slip
  rotate_left
  · exact .inr (.inr (.inr slip))
  by_cases bad : ∃ T ∈ Ts, Crash K T.spongeRel TH.spongeRel known ∨ ∃ c ∈ T.checks (R := R) sparseCallBook, c.Small S
  · exact .inr (.inr (.inl bad))
  -- Every root that the runtime published is of a run.
  have made : ∀ r ∈ roots, ∀ (st : Stmt) (salt : Dig), st.Sized → dig r = sparseRoot st K salt → (∀ x ∈ sparseBlocks st K salt, x ∈ askedBlocks asks ++ known) → st.Proves := by
    intro r hr st salt sized e asked
    obtain ⟨T, hT, c⟩ := runs r hr
    rcases sparseCallBook_trace_sound S hS T c.sat 12 0x1f c.tab c.comp c.perm c.plain c.mode c.entry c.copy c.en c.region c.status c.fuel st sized salt (c.root.trans e) with
      ok | ⟨x, hx, y, qy, ne, he⟩ | few
    · exact ok
    · refine absurd ⟨T, hT, .inl ⟨x, y, ne, he, qy, ?_⟩⟩ bad
      rcases List.mem_append.1 (asked x hx) with h | h
      · exact .inr (.inl (qa x h))
      · exact .inr (.inr h)
    · exact absurd ⟨T, hT, .inr few⟩ bad
  have within : ∀ a b, ((dig a, dig b) ∈ askedBlocks asks ∨ (a, b) ∈ chainInputs turbo Dg.zero (inst :: claims :: roots)) → D a b := fun a b h =>
    h.elim (fun h => .inr (.inr (qa _ h))) (fun h => .inr (.inl h))
  rcases sound claims roots asks vouched made with ⟨told, root, ok, hin⟩ | br
  rotate_left
  · exact .inl (broken_mono within br)
  by_cases nb : Broken turbo D
  · exact .inl nb
  refine .inr (.inl ⟨told, asks, root, ok, vouched, qa, hin, fun nd => ?_⟩)
  by_cases few : Few S Qopen cs (totalBound R G T rows) bank A
  · exact .inr few
  -- What was hashed is among the blocks: the claims' because the runtime asked for them.
  have hset : Covers D (settlementInputs T s ds es) := fun _ _ h => .inl h
  have hcl : Covers D (toldInputs told) := fun a b h => .inr (.inr (qa _ (hin (a, b) h)))
  unfold settlementInputs at hset
  obtain ⟨ht, hset⟩ := hset.split
  obtain ⟨hs, hset⟩ := hset.split
  obtain ⟨hd, he⟩ := hset.split
  obtain ⟨w, ri⟩ := hs.state reg
  obtain ⟨x, hx, hin, outs⟩ := hiding_step S hS h2 G sh W hW hsh (HiddenTiled.step_apart sh logK W).1
    Qopen hQ node h0 h1 hnd cs hruns _ inst post n ds es rows checks bank A few D ht
  exact .inl (told_settle nb good deposits w ri ok root hcl hd.chain he.chain hx hin outs nd)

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

/-- One action: the vault gains the deposit it takes in, less what leaves, of an asset that it counts; and the queue moves by one for a deposit. -/
theorem vault_moves {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') (a : Asset)
    (k : cfg.counted a = true := by first | exact SolanaSquared.counted_native _ | rfl | assumption) :
    (s'.inbox = s.inbox ∧ net s'.vault a = net s.vault a - net (amounts (exitsOf act)) a) ∨
      ∃ d, cfg.deposits[s.inbox]? = some d ∧ s'.inbox = s.inbox + 1 ∧
        net s'.vault a = net s.vault a + (if d.asset = a then (d.amount : Int) else 0) - net (amounts (exitsOf act)) a := by
  cases act with
  | exec e =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears h).2
    exact .inl ⟨rfl, by simp only [net_adjust, net_neg, SolanaSquared.net_paid k, exitsOf]; omega⟩
  | register vk => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩
  | draw n =>
    obtain ⟨_, _, rfl⟩ := SolanaSquared.draw_some h
    exact .inl ⟨rfl, by simp only [net_bump, exitsOf, amounts, List.map_cons, List.map_nil, net]; split <;> omega⟩
  | create vk floor c n p => obtain ⟨_, _, _, _, rfl⟩ := create_some h; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩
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
    refine .inr ⟨d, ed, rfl, ?_⟩
    by_cases e : d.asset = a
    · subst e; simp only [k, ite_true, net_bump, exitsOf, amounts, List.map_nil, net]; omega
    · split <;> simp only [net_bump, ite_eq_right e, exitsOf, amounts, List.map_nil, net] <;> omega
  | refund d =>
    obtain ⟨hd, _, rfl⟩ := refund_some h
    exact .inr ⟨d, hd, rfl, by simp only [exitsOf, amounts, List.map_cons, List.map_nil, net]; omega⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [exitsOf, amounts, net]⟩

/-- One action, by what the accounts hold: of every asset, whether the vault counts it or not. -/
theorem supply_moves {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') (a : Asset) :
    (s'.inbox = s.inbox ∧ SolanaSquared.supply s' a = SolanaSquared.supply s a - net (amounts (exitsOf act)) a) ∨
      ∃ d, cfg.deposits[s.inbox]? = some d ∧ s'.inbox = s.inbox + 1 ∧
        SolanaSquared.supply s' a = SolanaSquared.supply s a + (if d.asset = a then (d.amount : Int) else 0) - net (amounts (exitsOf act)) a := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, bal, _, rfl⟩ := clear_some (exec_clears h).2
    have b := SolanaSquared.balanced_net bal a
    have w := SolanaSquared.writeAll_held a _ ew
    have g := SolanaSquared.legAllCfg_held a _ el
    refine .inl ⟨rfl, ?_⟩
    simp only [SolanaSquared.flow, net_append, net] at b
    simp only [SolanaSquared.supply, exitsOf]
    split at b <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega
  | register vk => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [SolanaSquared.supply, exitsOf, amounts, net]⟩
  | draw n =>
    obtain ⟨le, _, rfl⟩ := SolanaSquared.draw_some h
    refine .inl ⟨rfl, ?_⟩
    simp only [SolanaSquared.supply, exitsOf, amounts, List.map_cons, List.map_nil, net]
    split <;> omega
  | create vk floor c n p =>
    obtain ⟨port, e, _, _, rfl⟩ := create_some h
    refine .inl ⟨rfl, ?_⟩
    simp only [SolanaSquared.supply, SolanaSquared.held_put, ← SolanaSquared.waiting_holds e a, SolanaSquared.Account.holds, exitsOf, amounts, List.map_nil, net]; omega
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v e
      obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      refine .inl ⟨rfl, ?_⟩
      simp only [SolanaSquared.supply, SolanaSquared.held_put, e, SolanaSquared.heldBy, Option.map_some, Option.getD_some, SolanaSquared.Account.holds, exitsOf, amounts, List.map_nil, net]; omega
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    have cr := SolanaSquared.credited_holds (SolanaSquared.taken_some ev) a
    refine .inr ⟨d, ed, rfl, ?_⟩
    simp only [SolanaSquared.supply, SolanaSquared.held_put, cr, exitsOf, amounts, List.map_nil, net]; omega
  | refund d =>
    obtain ⟨hd, _, rfl⟩ := refund_some h
    exact .inr ⟨d, hd, rfl, by simp only [SolanaSquared.supply, exitsOf, amounts, List.map_cons, List.map_nil, net]; omega⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact .inl ⟨rfl, by simp [SolanaSquared.supply, exitsOf, amounts, net]⟩

/-- **Of every asset, a batch leaves the accounts with what they had, what came down and less what went up**: whoever made it, whatever the vault counts. Where the vault does not count
an asset (`Config.aside`), this is what says that no more of it leaves than came. -/
theorem supply_gains {cfg : Config} {be : Backend P} (a : Asset) : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
    s.inbox ≤ s'.inbox ∧ SolanaSquared.supply s' a = SolanaSquared.supply s a + paidIn cfg s.inbox s'.inbox a - net (amounts (acts.flatMap exitsOf)) a
  | [], s, s', h => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨Nat.le_refl _, by simp [paidIn_self, amounts, net]⟩
  | act :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    obtain ⟨le, ih⟩ := supply_gains a acts h
    rw [List.flatMap_cons, amounts_append]
    rcases supply_moves e a with ⟨i, v⟩ | ⟨d, hd, i, v⟩
    · rw [i] at le ih; exact ⟨le, by omega⟩
    · rw [i] at le ih
      exact ⟨by omega, by rw [paidIn_next hd le]; omega⟩

/-- A batch: the vault gains the deposits it takes in, less what leaves, of an asset that it counts. -/
theorem vault_gains {cfg : Config} {be : Backend P} (a : Asset) (acts : List (Action P)) {s s' : L2State} (h : applyAll cfg be s acts = some s')
    (k : cfg.counted a = true := by first | exact SolanaSquared.counted_native _ | rfl | assumption) :
    s.inbox ≤ s'.inbox ∧ net s'.vault a = net s.vault a + paidIn cfg s.inbox s'.inbox a - net (amounts (acts.flatMap exitsOf)) a := by
  have g := supply_gains a acts h
  have z := solanaSquared_zero_inflation a acts h k
  exact ⟨g.1, by omega⟩

/-! ## Conservation -/

/-- **A private child cannot inflate its parent.** The parent's kernel, under any verifiers, takes a transaction with one leg of the child's account.
The child's kernel, under any verifiers, took actions from `t` to `t'`, and the leg moves the deposits they take in less what they pay (what the
parent checks of the names in the leg). Then of every asset: the parent holds more by what its own vault gained, where that counts it, and no more; its port for the
child is not below zero; and the port less the child's holdings is what it was. Whoever has the child's keys, and whatever its proofs hide. -/
theorem private_l3_cannot_inflate_public_l2 {P₂ P₃ : Type} {cfg : Config} {be : Backend P₂} {s s' : L2State} {e : Exec P₂}
    (parent : apply cfg be s (.exec e) = some s') {g : Leg P₂} {gs hs : List (Leg P₂)} (mine : e.legs = gs ++ g :: hs)
    (once : g.key ∉ gs.map (·.key) ∧ g.key ∉ hs.map (·.key)) (plain : e.writes = []) {v : SolanaSquared.VkAccount}
    (at_ : SolanaSquared.get g.key s.accounts = some (.vk v))
    {cfg' : Config} {be' : Backend P₃} {t t' : L2State} {acts : List (Action P₃)} (child : applyAll cfg' be' t acts = some t')
    (moves : ∀ a, net (ofDeltas g.deltas) a = paidIn cfg' t.inbox t'.inbox a - net (amounts (acts.flatMap exitsOf)) a) :
    (∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a) ∧
    ∃ v', SolanaSquared.get g.key s'.accounts = some (.vk v') ∧ SolanaSquared.portSolvent cfg g.key v'.port = true ∧
      ∀ a, net v'.port a - supply t' a = net v.port a - supply t a := by
  refine ⟨fun a k => SolanaSquared.apply_conserves parent a k, ?_⟩
  obtain ⟨_, _, l, w, l', hw, hl, _, _, rfl⟩ := clear_some (exec_clears parent).2
  rw [plain] at hw
  simp only [SolanaSquared.writeAll, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, _⟩ := hw
  rw [mine] at hl
  have split_ : ∀ (gs : List (Leg P₂)) {a : SolanaSquared.Ledger}, SolanaSquared.legAllCfg cfg be e.tx s.slot a (gs ++ g :: hs) = some l' →
      ∃ b c, SolanaSquared.legAllCfg cfg be e.tx s.slot a gs = some b ∧ SolanaSquared.legCfg cfg be e.tx s.slot b g = some c ∧
        SolanaSquared.legAllCfg cfg be e.tx s.slot c hs = some l' := by
    intro gs
    induction gs with
    | nil =>
      intro a h
      simp only [List.nil_append, SolanaSquared.legAllCfg] at h
      split at h
      · cases h
      · rename_i c e; exact ⟨a, c, rfl, e, h⟩
    | cons x gs ih =>
      intro a h
      simp only [List.cons_append, SolanaSquared.legAllCfg] at h ⊢
      split at h
      · cases h
      · exact ih h
  obtain ⟨b, c, hb, hc, hr⟩ := split_ gs hl
  obtain ⟨u, gu, _, sol, rfl⟩ := SolanaSquared.legCfg_some hc
  rw [SolanaSquared.legAllCfg_other gs hb once.1, at_] at gu
  obtain rfl := SolanaSquared.Account.vk.inj (Option.some.inj gu)
  refine ⟨v.after g, ?_, sol, fun a => ?_⟩
  · show SolanaSquared.get g.key l' = _
    rw [SolanaSquared.legAllCfg_other hs hr once.2, SolanaSquared.get_put, ite_eq_left rfl]
  · have h₁ := (supply_gains a acts child).2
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

/-- What a private child's leg shows beside its proofs' messages and its tier. -/
structure Seen where
  pre : Dg
  post : Dg
  deposits : List Crossing
  exits : List Crossing
  claims : Dg
  /-- The runs' roots, each under a salt of 32 bytes, and the root of the runtime's run. -/
  runs : List Dg
  runtime : Dg

/-- A size of batches: how many actions one has, and the rooms of its runs, of the runtime's and of its host's. -/
structure Tier where
  actions : Word
  run : Room
  runtime : Room
  host : Room

/-- The statements that a parent checks proofs of, beside the batch's: a function of the tier, the runtime's program and what is seen. -/
def Tier.statements (t : Tier) (rt : Stmt) (inst : Dg) (s : Seen) : List (List Word) :=
  s.runs.map (fun r => t.run.statement (dig r)) ++
    [t.runtime.statement (dig s.runtime), t.host.statement (hostRoot K (sparseProgDigest rt K) (rt.regsD K) (dig s.runtime) (dig (answered inst s.claims s.runs)))]

/-- **What a parent sees of the runs is the tier and digests.** Two batches of one tier with as many runs, whatever ran in them, have statements of the same number of words, and a run's differ from another's in the
root's four words alone. -/
theorem private_l3_seen (t : Tier) (rt : Stmt) (inst : Dg) (s s' : Seen) (same : s.runs.length = s'.runs.length) :
    (t.statements rt inst s).map List.length = (t.statements rt inst s').map List.length ∧
      ∀ w ∈ (t.statements rt inst s).take s.runs.length, w.take 8 = (t.run.statement (dig Dg.zero)).take 8 := by
  have len : ∀ (r : Room) (d : Dig), (r.statement d).length = 12 := fun _ _ => rfl
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [Tier.statements, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, len, List.map_const', same]
  · rw [Tier.statements, List.take_left' (by rw [List.length_map])] at hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hw
    rfl

/-- **The messages of the proofs are simulated from their shapes**: of the batch's, and of all the others', whose masks lie one after another. Whatever the child's accounts, programs and transfers are, a test of all the
masked messages accepts as many banks of the provers' as of the simulator's, which has the shapes; and those are a function of the rooms (`PrivateTier.plan_of_room`). -/
theorem private_l3_views_simulated {R : Type} [LawfulCommRing R] (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S)
    (batch : List HiddenHvzk.Shape) (runs : List (List HiddenHvzk.Shape)) (N : Nat) (hN : HiddenHvzk.next 0 (batch ++ runs.flatten) ≤ N)
    (rs : List (Block × R × Clear R)) (hb : rs.map (·.1) = HiddenHvzk.blocks 0 (batch ++ runs.flatten)) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (rs.map fun r => view r.1 r.2.1 r.2.2 (bankOf l))).length =
      ((tuples S N).filter fun l => D ((HiddenHvzk.blocks 0 (batch ++ runs.flatten)).map fun b => simView b (bankOf l))).length :=
  HiddenHvzk.views_simulated_of_shapes h2 S hS hall 0 _ N hN rs hb D

/-! ## Teeth -/

/-- Erasing the requests loses the very first chain block of a nonempty batch. -/
#tooth tooth_empty_requests : ∀ (t : Told E) (ts : List (Told E)),
    ¬ (∀ b ∈ toldInputs (t :: ts), (dig b.1, dig b.2) ∈ askedBlocks []) := by
  intro t ts all
  have h := all (Dg.zero, t.claim) (by simp [toldInputs, chainInputs])
  exact List.not_mem_nil h

/-- **A claim that the judge does not take is no evidence**, whoever vouches for it. -/
#tooth tooth_judge_refuses : ∀ {judge : SvmStatement → E → Bool} {be : Backend P} {t : Told E},
    judge (stOf t.tx t.slot t.fee t.items) t.by_ = false → (t.discharge P).ok (H := turbo) (withJudge judge be) = false := by
  intro judge be t h
  have : SolanaSquared.evidenceOk (withJudge judge be) (stOf t.tx t.slot t.fee t.items) (.bytecode (.inr t.by_)) = false := h
  simp only [Told.discharge, Discharge.ok, this, Bool.and_false]

#assert_std_axioms dig_turbo private_l3_vouched told_ok told_hashed told_settle private_l3_svm_settles_on_public_l2 supply_gains vault_gains
  private_l3_cannot_inflate_public_l2 three_levels private_l3_seen private_l3_views_simulated tooth_judge_refuses tooth_empty_requests

end PanZk.Zkvm.PrivateL3
