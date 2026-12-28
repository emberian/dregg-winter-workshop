-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanRegions
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Entry
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Kernel
import PanZk.Zkvm.SolanaSquaredClosingTree
import Dsig.Tooth

/-!
# Soundness of `custodySpanBook` and kernel settlement of folded & closed spans

* `custodySpanBook_is`: regions `0..8` of `custodySpanBook fixed` are `TransparentMachine.machineBook`.
* `custodySpanBook_run`: an accepted `BookSem (custodySpanBook fixed) mem sponge r` from entry region `9`
  with `status = 0` establishes `SpanRun`:
  - `InstOf P vault inst here` and `Sv3dOpens H Q pre i0`,
  - `chain H (spanKeysList mem) = fixed` (`ChainIn H Q Dg.zero (spanKeysList mem)`),
  - one verified child (`SpanChildChecked`) whose key is in `spanKeysList mem` and neither `ordersKey` nor `rightsKey`,
    whose own keys equal `fixed` when `key < 2` (`FoldBook` or `ClosingBook`), whose `inst = inst`,
    `pre = pre`, `claims = Dg.zero`, `acts < actsBound`, `post = s.post`,
    `deposits = chain H (inBlocks ds)`, `exits = chain H (outBlocks es)`,
  - `SpanTaken H s.ref i0 rs ds` (including native `kind = 1` forced calls with `kCall` + refund scan over
    the exact same exit tape `es` hashed by region 12), `es.length ≤ 2048`, exact Keccak-256 `exits` root,
    `solTotal`, `inbox` chain, `consumedTo`, committee `Approved` (or force-window
    `com = 0 → rot = 0 ∧ rs.length < 2^32 ∧ acts.toNat = owes es i0 ds = rs.length + spanCalls es i0 ds`,
    exact in `Nat` with zero `2^64` wrap),
  - returned root `s.post` and 20 outputs `s.outs` (`s.words = vault ++ pre ++ post ++ outs`).
* `span_kid_proof`: turns `SpanChildChecked` into a `TransparentMachine.IsProof` (or a descriptor collision).
* `custodySpan_entries_alone`: under force window (`s.committee = 0`), collapses the linked multi-batch span
  via `BatchSpan.span_is_one_run` and applies `MempoolBook.entries_alone` + `MempoolBook.solana_settles`
  to show `Ends` (`Mempool.Took`) and `Mempool.replay` of Solana's inbox entries alone (including native
  `kind = 1` forced calls and refunds), with `Honest` automatic because `Closing.insideBackend.stuck = false`.
* `custodySpan_settles`: given `SpanRun` and `Closing.Runs` for the child's statement, settles the kernel
  (retaining `StateIn H Q st'` and `RootIn H Q st'`, and including `Ends` / `Mempool.replay` under force window).
* `custodySpanBook_settles`: ONE single end-to-end theorem from `BookSem (custodySpanBook fixed)` and
  `Closing.Proofs` under `spanKeysList mem` (whose `chain H` is `fixed`) to kernel execution via
  `Closing.tree_runs`, with exact `owes` count, `Ends` / `Mempool.replay` under force window, and exact
  `forcedPlan` when records contain no native `kind = 1` forced calls.
  (Note: exit payment `acts.flatMap exitsOf = run.es.map (·.pays H)` is stated of the `acts` witness from
  `Closing.runs_settle`, whereas `Ends` provides the `Mempool.Took` list `as` under force window.)

## Note on bounced / stuck forced calls (`kind = 1`)
`custodySpanBook` requires `st.claims = 0` on its child proof, and `Closing.insideBackend.stuck` is
identically `false` (no closing lane currently discharges `Claim::Stuck`). Thus while a native `kind = 1`
forced call that runs cleanly or is refunded (`kBack`) can settle under `custodySpanBook`, a bounced/stuck
forced call leaves a `stuckOf` claim that cannot currently satisfy `st.claims = 0`. Public vaults must keep
native `kind = 1` closed at `SolanaLift.Vault.Clean.enqueue` until a `Claim::Stuck` closing lane exists.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine Has has_of machine_sound machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} {cfg : Config}

/-! ## What a run of `spanSettleProg` establishes -/

/-- The checked child proof inside a `custodySpanBook` run, located at `(base, key)` against the pinned
key list `(first, cnt)`. -/
structure SpanChildChecked (CallOk : SRec → Prop) (mem : Heap) (inst fixed : Dg) (first cnt base key : Word) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', CallOk ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  number : key.toNat < cnt.toNat
  span : key.toNat < 6
  name : Fold.dgS (heapStream mem (base + (mem (base + 4#64)).2)) 0 = recAt mem (first + (key + key))
  batch : key ≠ BitVec.ofNat 64 Fold.ordersKey ∧ key ≠ BitVec.ofNat 64 Fold.rightsKey
  same : key.toNat < Fold.ordersKey → Fold.dgS (heapStream mem (base + (mem (base + 4#64)).2)) (Fold.nameWords + Fold.keysAt) = fixed
  inst : Fold.dgS (heapStream mem (base + (mem (base + 4#64)).2)) (Fold.nameWords + Fold.instAt) = inst
  acts_lt : (heapStream mem (base + (mem (base + 4#64)).2 + if key.toNat < Fold.ordersKey then 2#64 else 0#64)
    (Fold.nameWords + Fold.outsAt)).toNat < Fold.actsBound

def SpanChildChecked.stream (mem : Heap) (base : Word) : Nat → Word :=
  heapStream mem (base + (mem (base + 4#64)).2)

def SpanChildChecked.tail (mem : Heap) (base key : Word) : Nat → Word :=
  heapStream mem (base + (mem (base + 4#64)).2 + if key.toNat < Fold.ordersKey then 2#64 else 0#64)

/-- The 13-word outputs read from the checked child's out record. -/
def spanChildOuts (mem : Heap) (base key : Word) : List Word :=
  let T := SpanChildChecked.tail mem base key
  T (Fold.nameWords + Fold.outsAt) ::
    ((Fold.dgS T (Fold.nameWords + (Fold.outsAt + 1))).words ++
     ((Fold.dgS T (Fold.nameWords + (Fold.outsAt + 5))).words ++
      (Fold.dgS T (Fold.nameWords + (Fold.outsAt + 9))).words))

/-- Heap cells of the custody span metadata, read directly from `mem`. -/
def spanNames (mem : Heap) : Word := (mem 9#64).2
def spanKeysList (mem : Heap) : List Dg :=
  Fold.blocksAt mem (mem (spanNames mem + 20#64)).1 (mem (spanNames mem + 20#64)).2.toNat
def spanKidBase (mem : Heap) : Word := (mem (spanNames mem + 19#64)).1
def spanKidKey (mem : Heap) : Word := (mem (spanNames mem + 19#64)).2

/-- **What an accepted run of `custodySpanBook fixed` establishes**, from `pre` for `vault` returning `ret`. -/
structure SpanRun (H : Comp) (Q : Asked) (P : Permutation) (CallOk : SRec → Prop) (mem : Heap) (fixed pre vault : Dg) (ret : Word) : Type where
  inst : Dg
  here : Word × Word × Word
  i0 : Word
  rs : List Record
  ds : List Crossing
  es : List Crossing
  prev : Dg
  s : Settled
  first : Word
  cnt : Word
  base : Word
  key : Word
  acts : Word
  first_eq : first = (mem (spanNames mem + 20#64)).1
  cnt_eq : cnt = (mem (spanNames mem + 20#64)).2
  base_eq : base = spanKidBase mem
  key_eq : key = spanKidKey mem
  instOf : InstOf P vault inst here
  opens : Sv3dOpens H Q pre i0
  named : chain H (Fold.blocksAt mem first cnt.toNat) = fixed ∧ ChainIn H Q Dg.zero (Fold.blocksAt mem first cnt.toNat)
  child : SpanChildChecked CallOk mem inst fixed first cnt base key
  childPre : Fold.dgS (SpanChildChecked.stream mem base) (Fold.nameWords + Fold.preAt) = pre
  childPost : Fold.dgS (SpanChildChecked.stream mem base) (Fold.nameWords + Fold.settledAt) = s.post
  childActs : SpanChildChecked.tail mem base key (Fold.nameWords + Fold.outsAt) = acts
  childClaims : Fold.dgS (SpanChildChecked.tail mem base key) (Fold.nameWords + (Fold.outsAt + 1)) = Dg.zero
  childDeposits : Fold.dgS (SpanChildChecked.tail mem base key) (Fold.nameWords + (Fold.outsAt + 5)) = chain H (inBlocks ds)
  childExits : Fold.dgS (SpanChildChecked.tail mem base key) (Fold.nameWords + (Fold.outsAt + 9)) = chain H (outBlocks es)
  taken : SpanTaken H s.ref i0 rs ds
  carried : ∀ r ∈ rs, r.SpanCarried Q
  hd : ChainIn H Q Dg.zero (inBlocks ds)
  he : ChainIn H Q Dg.zero (outBlocks es)
  exitsFit : es.length ≤ 2048
  svault : s.vault = vault
  spre : s.pre = pre
  sexits : s.exits = exitRoot keccakF24 vault (es.map exitLeaf)
  scount : s.count = w64 es.length
  stotal : s.total.toNat = solTotal (es.map exitLeaf)
  sinbox : s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs)
  sconsumed : s.consumedTo = i0 + w64 rs.length
  sfew : rs.length < 2 ^ 64
  approved : s.committee ≠ Dg.zero → Approved H Q inst s
  forced : s.committee = Dg.zero →
    s.rotation = Dg.zero ∧ rs.length < 2 ^ 32 ∧
    acts = w64 (owes es i0 ds) ∧ acts.toNat = owes es i0 ds ∧
    acts.toNat = rs.length + spanCalls es i0 ds
  retPost : recAt mem (mem ret).1 = s.post
  retOuts : (List.range 20).map (spineWord mem (mem ret).2) = s.outs

theorem SpanChildChecked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {inst fixed : Dg} {first cnt base key : Word}
    (k : SpanChildChecked C mem inst fixed first cnt base key) : SpanChildChecked C' mem inst fixed first cnt base key :=
  { k with call := let ⟨f, f', c⟩ := k.call; ⟨f, f', h _ c⟩ }

def SpanRun.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (r : SpanRun H Q P C mem fixed pre vault ret) : SpanRun H Q P C' mem fixed pre vault ret :=
  { r with child := r.child.mono h }

/-- The 32 words of `s` are `vault ++ pre ++ post ++ outs`. -/
theorem SpanRun.words {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (r : SpanRun H Q P C mem fixed pre vault ret) : r.s.words = vault.words ++ pre.words ++ r.s.post.words ++ r.s.outs := by
  rw [Settled.words_outs, r.svault, r.spre]

/-- The child's 13 output words match `acts :: (0 ++ (chain(inBlocks ds) ++ chain(outBlocks es)))`. -/
theorem SpanRun.childOuts_eq {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (r : SpanRun H Q P C mem fixed pre vault ret) :
    spanChildOuts mem r.base r.key = r.acts :: (Dg.zero.words ++ ((chain H (inBlocks r.ds)).words ++ (chain H (outBlocks r.es)).words)) := by
  unfold spanChildOuts
  dsimp only
  rw [r.childActs, r.childClaims, r.childDeposits, r.childExits]

/-! ## Entry BWP proof -/

section Entry

variable {fixed : Dg} {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private def spanSaysM (ctape nexit total upTo ref zero : W .u64) (pre post rot exits inbox com inst : DW) : SemM (W .u64) := do
  let (nonce, _) ← consReadW ctape.toConsPtr
  let c₁ ← addKW ctape 1#64
  let (t, m) ← consReadW c₁.toConsPtr
  let c₂ ← addKW ctape 2#64
  let data ← readPair c₂
  let q ← addKW ctape 4#64
  let e ← constW 18#64
  let y ← chainM ⟨zero, zero, zero, zero⟩ [pre, post, rot, exits, ⟨nexit, total, upTo, ref⟩, inbox, data, ⟨e, nonce, zero, zero⟩]
  let msg ← sealM ⟨zero, zero, zero, zero⟩ y inst zero
  spanMembersM q m t com msg nonce changeKeys zero

private theorem spanSays_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    {ctape nexit total upTo ref zero : W .u64} {pre post rot exits inbox com inst : DW} (v : Dg)
    (h0 : V zero.id = 0#64) (hz : zero.id < n) (h1 : ctape.id < n) (h2 : nexit.id < n) (h3 : total.id < n) (h4 : upTo.id < n) (h5 : ref.id < n)
    (h6 : pre.Lt n) (h7 : post.Lt n) (h8 : rot.Lt n) (h9 : exits.Lt n) (h10 : inbox.Lt n) (h11 : com.Lt n) (h12 : inst.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (spanSaysM ctape nexit total upTo ref zero pre post rot exits inbox com inst) (fun _ _ _ => gVal = true →
      Approved H Q (inst.v V) ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩) := by
  have lift : ∀ {α : Type} {m : SemM α} {Post : α → Nat → ESt → Prop} {g' : W .mask} {gb : Bool} {n' : Nat} {es' : ESt},
      SemBWP mem sponge (ContractCallOk (spanContracts fixed H Q) mem) V g' gb n' es' m Post →
      SemBWP mem sponge CallOk V g' gb n' es' m Post := fun h =>
    ⟨fun hlen hg hgVal hAg hSt hLog => h.hold hlen hg hgVal hAg hSt fun qr hqr => ⟨(hLog qr hqr).1, fun c hc => hcall c ((hLog qr hqr).2 c hc)⟩⟩
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  unfold spanSaysM
  bstep x e1
  bstep c₁ e2
  bstep w e3
  bstep c₂ e6
  bfrag sv3d_readPair_bwp (by wlt) with data hdata
  bstep q e4
  bstep e e5
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hy
  bfrag sealM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) vz h0 with m hm
  refine (lift (spanMembersM_bwp (fixed := fixed) hs (by decide) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) h0)).weaken ?_
  intro _ _ _ _ ⟨_, says⟩ t
  obtain ⟨few, asks, ks, key, hk, ms⟩ := says t
  have hy := hy t
  have hm := hm t
  simp only [List.map_cons, List.map_nil, vz, dwv, e5, h0] at hy
  let s : Settled := ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩
  have ey : y.v V = chain H (settleOf s (data.v V) (V x.1.id)) := hy.1
  rw [ey] at hm
  rw [hm.1] at ms
  exact ⟨data.v V, V x.1.id, few, hy.2, hm.2, .several (V w.1.id) ks asks key hk ms⟩

private def spanNoneM (nrec calls acts zero : W .u64) (rot : DW) : SemM Unit := do
  sameD rot ⟨zero, zero, zero, zero⟩
  let maxRecords ← constW 0x100000000#64
  requireLtW nrec maxRecords
  let owes ← nrec +w calls
  requireEqW acts owes

private theorem spanNone_bwp {nrec calls acts zero : W .u64} {rot : DW}
    (h1 : nrec.id < n) (h2 : calls.id < n) (h3 : acts.id < n) (hz : zero.id < n) (h4 : rot.Lt n)
    (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (spanNoneM nrec calls acts zero rot)
      (fun _ _ _ => gVal = true →
        rot.v V = Dg.zero ∧ (V nrec.id).toNat < 2 ^ 32 ∧ V acts.id = V nrec.id + V calls.id) := by
  unfold spanNoneM
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep maxR hm
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hlt⟩
  bstep o e1
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩ t
  have hlt' := hlt t
  rw [hm] at hlt'
  exact ⟨(same t).trans (dw0 h0), hlt', (h t).trans e1⟩

/-- What the unified span run ends with: committee approval, or force-window `rot = 0`, `nrec < 2^32`, `acts = nrec + calls`. -/
private def SpanEnded (H : Comp) (Q : Asked) (mem : Heap) (inst : Dg) (s : Settled)
    (nrec acts owes root ret : Word) : Prop :=
  (s.committee ≠ Dg.zero → Approved H Q inst s) ∧
  (s.committee = Dg.zero → s.rotation = Dg.zero ∧ nrec.toNat < 2 ^ 32 ∧ acts = owes) ∧
  (mem ret).1 = root ∧ (List.range 20).map (spineWord mem (mem ret).2) = s.outs

private def SpanExits (H : Comp) (Q : Asked) (mem : Heap) (inst vault pre post rot com inbox pays : Dg)
    (xtape nexit upTo ref nrec acts owes root ret : Word) : Prop :=
  ∃ (exits : Dg) (total : Word),
    ChainIn H Q Dg.zero (outBlocks (crossingsAt mem nexit.toNat xtape)) ∧
    chain H (outBlocks (crossingsAt mem nexit.toNat xtape)) = pays ∧
    (crossingsAt mem nexit.toNat xtape).length ≤ 2048 ∧
    exits = exitRoot keccakF24 vault ((crossingsAt mem nexit.toNat xtape).map exitLeaf) ∧
    total.toNat = solTotal ((crossingsAt mem nexit.toNat xtape).map exitLeaf) ∧
    SpanEnded H Q mem inst ⟨vault, pre, post, rot, exits, nexit, total, com, inbox, upTo, ref⟩
      nrec acts owes root ret

private def SpanEntries (H : Comp) (Q : Asked) (mem : Heap) (inst vault pre post rot com took pays : Dg)
    (rtape nrec xtape nexit i0 ref acts root ret : Word) : Prop :=
  ∃ (ds : List Crossing) (prev : Dg),
    SpanTaken H ref i0 (recordsAt mem nrec.toNat rtape) ds ∧
    (∀ r ∈ recordsAt mem nrec.toNat rtape, r.SpanCarried Q) ∧
    ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = took ∧
    SpanExits H Q mem inst vault pre post rot com
      (if recordsAt mem nrec.toNat rtape = [] then Dg.zero else linked keccakF24 prev (recordsAt mem nrec.toNat rtape))
      pays xtape nexit (i0 + nrec) ref nrec acts
      (nrec + w64 (spanCalls (spanTapeExits mem) i0 ds)) root ret

private def spanE (zero nrec calls acts ctape nexit total upTo ref root : W .u64) (pre post rot exits inbox com inst : DW) : SemM (W .u64) := do
  let hasC ← someD com
  let noC ← ~w hasC
  withGuard noC (spanNoneM nrec calls acts zero rot)
  let _ ← withGuard hasC (spanSaysM ctape nexit total upTo ref zero pre post rot exits inbox com inst)
  sv3d_outsM root ref upTo inbox com total nexit exits rot zero

private theorem spanE_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    (zero nrec calls acts ctape nexit total upTo ref root : W .u64)
    (pre post rot exits inbox com inst : DW) (v : Dg) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ calls.id < n ∧ acts.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ total.id < n ∧ upTo.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ exits.Lt n ∧ inbox.Lt n ∧ com.Lt n ∧ inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (spanE zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst)
      (fun r _ _ => SpanEnded H Q mem (inst.v V) ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩
        (V nrec.id) (V acts.id) (V nrec.id + V calls.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _⟩ := hd
  unfold spanE
  bfrag sv3d_someD_bwp (by dlt) with hasC hc
  bstep noC hn
  rw [hc, maskOf_not_eq] at hn
  refine SemBWP.step (sv3d_guard (by wlt) hn fun _ _ _ _ => spanNone_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) h0) ?_
  intro _ _ _ _ ⟨_, none_⟩
  refine SemBWP.step (sv3d_guard (by wlt) hc fun _ _ _ _ => spanSays_bwp hs hcall v h0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, says⟩
  refine (sv3d_outs_bwp (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨o₁, o₂⟩
  refine ⟨fun ne => says (decide_eq_true ne), fun e => none_ ?_, o₁, o₂⟩
  have e : com.v V = Dg.zero := e
  rw [e]; rfl

private theorem spanExitsBody_bwp
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    {ko kn xtape nexit zero cap : W .u64} {pays vault : DW} (h0 : V zero.id = 0#64) (hko : V ko.id = BitVec.ofNat 64 rSpanOut)
    (hkn : V kn.id = BitVec.ofNat 64 rSpanNode) (hcap : V cap.id = 2048#64) (few : (V nexit.id).toNat ≤ 2048)
    (h1 : ko.id < n) (h2 : kn.id < n) (h3 : xtape.id < n) (h4 : nexit.id < n) (h5 : zero.id < n) (h6 : cap.id < n)
    (h7 : pays.Lt n) (h8 : vault.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let s ← callW ko xtape nexit ((⟨zero, zero, zero, zero⟩ : DW).wires ++ pays.wires ++ [zero, zero])
      let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
      let t ← readD tp
      pure (s, t)) (fun o n' _ => (o.1.id < n' ∧ o.2.Lt n') ∧ (gVal = true → V nexit.id ≠ 0#64 →
        ChainIn H Q Dg.zero (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) ∧
        chain H (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) = pays.v V ∧
        (V o.1.id).toNat = solTotal ((crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf) ∧
        o.2.v V = treeRoot3 keccakF24 11 (leavesAt mem (vault.v V) (V nexit.id).toNat (V xtape.id)))) := by
  obtain ⟨_, _, _, _⟩ := h7
  obtain ⟨_, _, _, _⟩ := h8
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro s _ _ _ ⟨_, _, c1, _⟩
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro tp _ _ _ ⟨_, _, c2, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro t _ _ _ ⟨_, _, ht⟩
  refine .pure fun _ _ _ => ⟨⟨by wlt, by dlt⟩, fun on ne => ?_⟩
  have c1 : outC H Q mem (V xtape.id) (V nexit.id) [V zero.id, V zero.id, V zero.id, V zero.id, V pays.a.id, V pays.b.id, V pays.c.id, V pays.d.id,
      V zero.id, V zero.id] (V s.id) := by
    have h := hcall _ (c1 on) rfl
    dsimp only at h
    rw [hko, show (BitVec.ofNat 64 rSpanOut).toNat = rSpanOut from rfl, spanC_out] at h
    exact h
  have c2 : nodeC mem (V zero.id) (V cap.id) [V xtape.id, V nexit.id, V vault.a.id, V vault.b.id, V vault.c.id, V vault.d.id] (V tp.id) := by
    have h := hcall _ (c2 on) rfl
    dsimp only at h
    rw [hkn, show (BitVec.ofNat 64 rSpanNode).toNat = rSpanNode from rfl, spanC_node] at h
    exact h
  obtain ⟨a1, a2, a3, _⟩ := c1.2 ne (by show (V zero.id).toNat < lim; rw [h0]; decide)
  have a1 : ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) := a1
  have a2 : chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) = pays.v V := a2
  have a3 : (V s.id).toNat = (V zero.id).toNat + solTotal ((crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf) := a3
  have b : recAt mem (V tp.id) = treeRoot3 keccakF24 11 ((leavesAt mem (vault.v V) (V nexit.id).toNat (V xtape.id)).drop (V zero.id).toNat) :=
    c2.2 few 11 (by decide) (by decide) (by rw [hcap]; rfl) (by rw [h0]; decide)
  rw [dw0 h0] at a1 a2
  rw [h0, show (0#64).toNat = 0 from rfl, Nat.zero_add] at a3
  rw [h0] at b
  exact ⟨a1, a2, a3, (ht on).trans b⟩

private def spanD (zero nrec calls acts xtape ctape nexit upTo ref root : W .u64) (pre post rot pays vault inbox com inst : DW) : SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let cap ← constW 2048#64
  requireLeW nexit cap
  let someX ← neZeroW nexit
  let noneX ← ~w someX
  let ko ← constW (BitVec.ofNat 64 rSpanOut)
  let kn ← constW (BitVec.ofNat 64 rSpanNode)
  let (total₀, tree₀) ← withGuard someX (do
    let s ← callW ko xtape nexit (z.wires ++ pays.wires ++ [zero, zero])
    let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
    let t ← readD tp
    pure (s, t))
  withGuard noneX (sameD pays z)
  let total ← muxW someX total₀ zero
  let exits ← muxD someX tree₀ z
  spanE zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst

set_option maxHeartbeats 1000000 in
private theorem spanD_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    (zero nrec calls acts xtape ctape nexit upTo ref root : W .u64)
    (pre post rot pays vault inbox com inst : DW) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ calls.id < n ∧ acts.id < n ∧ xtape.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ upTo.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ inbox.Lt n ∧ com.Lt n ∧ inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (spanD zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst)
      (fun r _ _ => SpanExits H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) (rot.v V) (com.v V) (inbox.v V) (pays.v V) (V xtape.id) (V nexit.id)
        (V upTo.id) (V ref.id) (V nrec.id) (V acts.id) (V nrec.id + V calls.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hd
  unfold spanD
  dsimp only
  bstep cap hcap
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, few⟩
  have few : (V nexit.id).toNat ≤ 2048 := by
    have few := few rfl
    rw [hcap] at few; exact few
  bstep someX hx
  bstep noneX hn
  rw [hx, maskOf_not_eq] at hn
  bstep ko hko
  bstep kn hkn
  refine SemBWP.step (sv3d_guard (by wlt) hx fun _ _ _ _ => spanExitsBody_bwp hcall h0 hko hkn hcap few (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, some_⟩
  refine SemBWP.step (sv3d_guard (Post := fun _ _ => (!decide (V nexit.id ≠ 0#64)) = true → pays.v V = DW.v V ⟨zero, zero, zero, zero⟩) (by wlt) hn
    fun _ _ _ _ => (sameD_bwp (by dlt) (by dlt)).weaken fun _ _ _ _ h => h.2) ?_
  intro _ _ _ _ ⟨_, none_⟩
  bstep total ht
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with exits he
  refine (spanE_bwp hs hcall zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst (vault.v V) h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩).weaken ?_
  intro r _ _ _ fin
  rw [hx, maskOf_getLsbD_zero] at ht he
  rw [dw0 h0] at he none_
  by_cases z : V nexit.id = 0#64
  · have ce : crossingsAt mem (V nexit.id).toNat (V xtape.id) = [] := by rw [z]; rfl
    have pz := none_ (by simp [z])
    refine ⟨exits.v V, V total.id, ?_, ?_, ?_, ?_, ?_, fin⟩
    · rw [ce]; exact True.intro
    · rw [ce, pz]; rfl
    · rw [ce]; exact Nat.zero_le _
    · rw [ce, he, ite_eq_right (by simp [z])]; exact (ite_eq_left rfl).symm
    · rw [ce, ht, ite_eq_right (by simp [z]), h0]; rfl
  · obtain ⟨a1, a2, a3, a4⟩ := some_ (decide_eq_true z) z
    have ne : (crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf ≠ [] := fun h => by
      have h := congrArg List.length h
      rw [List.length_map, crossingsAt_length] at h
      exact z (BitVec.eq_of_toNat_eq h)
    refine ⟨exits.v V, V total.id, a1, a2, ?_, ?_, ?_, fin⟩
    · rw [crossingsAt_length]; exact few
    · rw [he, ite_eq_left (decide_eq_true z), a4]; exact (ite_eq_right ne).symm
    · rw [ht, ite_eq_left (decide_eq_true z)]; exact a3

private theorem spanEntriesBody_bwp
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    {kr rtape nrec i0 ref zero : W .u64} {took k0 : DW} (h0 : V zero.id = 0#64) (hkr : V kr.id = BitVec.ofNat 64 rSpanRecord)
    (h1 : kr.id < n) (h2 : rtape.id < n) (h3 : nrec.id < n) (h4 : i0.id < n) (h5 : ref.id < n) (h6 : zero.id < n)
    (h7 : took.Lt n) (h8 : k0.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let rr ← callW kr rtape nrec ((⟨zero, zero, zero, zero⟩ : DW).wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
      let (a, t₁) ← consReadW rr.toConsPtr
      let (b, t₂) ← consReadW t₁.toConsPtr
      let (c, t₃) ← consReadW t₂.toConsPtr
      let (d, t₄) ← consReadW t₃.toConsPtr
      let (cl, _) ← consReadW t₄.toConsPtr
      pure ((⟨a, b, c, d⟩ : DW), cl)) (fun o n' _ => (o.1.Lt n' ∧ o.2.id < n') ∧ (gVal = true → V nrec.id ≠ 0#64 →
        ∃ ds : List Crossing, SpanTaken H (V ref.id) (V i0.id) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ds ∧
          (∀ r ∈ recordsAt mem (V nrec.id).toNat (V rtape.id), r.SpanCarried Q) ∧
          ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = took.v V ∧
          o.1.v V = linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ∧
          V o.2.id = w64 (spanCalls (spanTapeExits mem) (V i0.id) ds))) := by
  obtain ⟨_, _, _, _⟩ := h7
  obtain ⟨_, _, _, _⟩ := h8
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro rr _ _ _ ⟨_, _, c1, _⟩
  bstep a e1
  bstep b e2
  bstep c e3
  bstep d e4
  bstep cl e5
  refine .pure fun _ _ _ => ⟨⟨⟨by wlt, by wlt, by wlt, by wlt⟩, by wlt⟩, fun on ne => ?_⟩
  have c1 : spanRecordC H Q mem (V rtape.id) (V nrec.id) [V zero.id, V zero.id, V zero.id, V zero.id, V took.a.id, V took.b.id, V took.c.id, V took.d.id,
      V k0.a.id, V k0.b.id, V k0.c.id, V k0.d.id, V i0.id, V ref.id, V zero.id, V zero.id] (V rr.id) := by
    have h := hcall _ (c1 on) rfl
    dsimp only at h
    rw [hkr, show (BitVec.ofNat 64 rSpanRecord).toNat = rSpanRecord from rfl, spanC_record] at h
    exact h
  obtain ⟨ds, a1, a2, a3, a4, out⟩ := c1.2 ne
  have a3 : ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) (inBlocks ds) := a3
  have a4 : chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) (inBlocks ds) = took.v V := a4
  have out : (List.range 5).map (spineWord mem (V rr.id)) =
      (linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id))).words ++
        [V zero.id + w64 (spanCalls (spanTapeExits mem) (V i0.id) ds)] := out
  rw [dw0 h0] at a3 a4
  have e1 := e1 on
  have e2 := e2 on
  have e3 := e3 on
  have e4 := e4 on
  have e5 := e5 on
  dsimp only [W.toConsPtr] at e1 e2 e3 e4 e5
  refine ⟨ds, a1, a2, a3, a4, ?_⟩
  generalize linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) = l at out ⊢
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at out
  obtain ⟨o₀, o₁, o₂, o₃, o₄⟩ := out
  refine ⟨Dg.ext ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp only [DW.v, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1]
  · exact o₀
  · exact o₁
  · exact o₂
  · exact o₃
  · rw [o₄, h0, BitVec.zero_add]

private def spanC (zero nrec acts rtape xtape ctape nexit i0 ref root : W .u64) (pre post rot k0 took pays vault com inst : DW) : SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let someR ← neZeroW nrec
  let noneR ← ~w someR
  let kr ← constW (BitVec.ofNat 64 rSpanRecord)
  let (kEnd, calls₀) ← withGuard someR (do
    let rr ← callW kr rtape nrec (z.wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
    let (a, t₁) ← consReadW rr.toConsPtr
    let (b, t₂) ← consReadW t₁.toConsPtr
    let (c, t₃) ← consReadW t₂.toConsPtr
    let (d, t₄) ← consReadW t₃.toConsPtr
    let (cl, _) ← consReadW t₄.toConsPtr
    pure ((⟨a, b, c, d⟩ : DW), cl))
  withGuard noneR (sameD took z)
  let inbox ← muxD someR kEnd z
  let calls ← muxW someR calls₀ zero
  let upTo ← i0 +w nrec
  spanD zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst

set_option maxHeartbeats 1000000 in
private theorem spanC_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    (zero nrec acts rtape xtape ctape nexit i0 ref root : W .u64)
    (pre post rot k0 took pays vault com inst : DW) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ acts.id < n ∧ rtape.id < n ∧ xtape.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ i0.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ k0.Lt n ∧ took.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ com.Lt n ∧ inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (spanC zero nrec acts rtape xtape ctape nexit i0 ref root pre post rot k0 took pays vault com inst)
      (fun r _ _ => SpanEntries H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) (rot.v V) (com.v V) (took.v V) (pays.v V) (V rtape.id) (V nrec.id)
        (V xtape.id) (V nexit.id) (V i0.id) (V ref.id) (V acts.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hd
  unfold spanC
  dsimp only
  bstep someR hx
  bstep noneR hn
  rw [hx, maskOf_not_eq] at hn
  bstep kr hkr
  refine SemBWP.step (sv3d_guard (by wlt) hx fun _ _ _ _ => spanEntriesBody_bwp hcall h0 hkr (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, some_⟩
  refine SemBWP.step (sv3d_guard (Post := fun _ _ => (!decide (V nrec.id ≠ 0#64)) = true → took.v V = DW.v V ⟨zero, zero, zero, zero⟩) (by wlt) hn
    fun _ _ _ _ => (sameD_bwp (by dlt) (by dlt)).weaken fun _ _ _ _ h => h.2) ?_
  intro _ _ _ _ ⟨_, none_⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with inbox hi
  bstep calls hc
  bstep upTo hu
  refine (spanD_bwp hs hcall zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩).weaken ?_
  intro r _ _ _ fin
  rw [hx, maskOf_getLsbD_zero] at hi hc
  rw [dw0 h0] at hi none_
  rw [hu] at fin
  by_cases z : V nrec.id = 0#64
  · have ce : recordsAt mem (V nrec.id).toNat (V rtape.id) = [] := by rw [z]; rfl
    have tz := none_ (by simp [z])
    rw [ite_eq_right (by simp [z])] at hi hc
    rw [hi, hc, h0] at fin
    refine ⟨[], Dg.zero, ?_, ?_, True.intro, ?_, ?_⟩
    · rw [ce]; exact .nil _
    · rw [ce]; exact fun _ m => absurd m List.not_mem_nil
    · rw [tz]; rfl
    · rw [ite_eq_left ce]; exact fin
  · obtain ⟨ds, a1, a2, a3, a4, a5, a6⟩ := some_ (decide_eq_true z) z
    have ne : recordsAt mem (V nrec.id).toNat (V rtape.id) ≠ [] := fun h => by
      have h := congrArg List.length h
      rw [recordsAt_length] at h
      exact z (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_left (decide_eq_true z)] at hi hc
    rw [hi, hc, a5, a6] at fin
    exact ⟨ds, k0.v V, a1, a2, a3, a4, by rw [ite_eq_right ne]; exact fin⟩

private def spanB2 (fixed : Dg) (zero nrec nexit ref rtape xtape ctape i0 kidBase kidKey keysFirst keysCount : W .u64)
    (pre k0 com rot vault inst : DW) : SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let fks ← Fold.keysM (some fixed)
  let kch ← constW (BitVec.ofNat 64 rSpanChain)
  let kr0 ← callW kch keysFirst keysCount (z.wires ++ z.wires)
  let ke ← consReadW kr0.toConsPtr
  let kx ← readD ke.1
  sameD kx fks
  let bound ← constW (BitVec.ofNat 64 Fold.actsBound)
  let cp ← Fold.childM kidBase
  let cq ← Fold.keyM cp kidKey keysFirst keysCount fks
  let st ← Fold.statementM cp cq
  sameD st.pre pre
  sameD st.inst inst
  sameD st.claims z
  requireLtW st.acts bound
  let root ← allocD st.post
  spanC zero nrec st.acts rtape xtape ctape nexit i0 ref root.fromHashPtr pre st.post rot k0 st.deposits st.exits vault com inst

private def spanB (fixed : Dg) (zero names i0 : W .u64) (pre vault inst : DW) : SemM (W .u64) := do
  let h ← addKW names 10#64
  let (nrec, nexit) ← consReadW h.toConsPtr
  let h₁ ← addKW names 11#64
  let (ref, rtape) ← consReadW h₁.toConsPtr
  let h₂ ← addKW names 12#64
  let (xtape, ctape) ← consReadW h₂.toConsPtr
  let h₃ ← addKW names 13#64
  let k0 ← readPair h₃
  let h₅ ← addKW names 15#64
  let com ← readPair h₅
  let h₇ ← addKW names 17#64
  let rot ← readPair h₇
  let h₉ ← addKW names 19#64
  let (kidBase, kidKey) ← consReadW h₉.toConsPtr
  let h₁₀ ← addKW names 20#64
  let (keysFirst, keysCount) ← consReadW h₁₀.toConsPtr
  spanB2 fixed zero nrec nexit ref rtape xtape ctape i0 kidBase kidKey keysFirst keysCount pre k0 com rot vault inst

private def spanA (fixed : Dg) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let vault : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let nine ← constW 9#64
  let (_, names) ← consReadW nine.toConsPtr
  let (inst, _) ← instM names vault zero
  let i0 ← openM pre z zero
  spanB fixed zero names i0 pre vault inst

private theorem spanSettle_parts (fixed : Dg) : spanSettleProg fixed = spanA fixed := by
  unfold spanSettleProg spanSettleProgWith spanA spanB spanB2 spanC spanD spanE spanNoneM spanSaysM sv3d_outsM
  simp only [pure_bind]

set_option maxHeartbeats 2000000 in
private theorem spanB2_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    (zero nrec nexit ref rtape xtape ctape i0 kidBase kidKey keysFirst keysCount : W .u64)
    (pre k0 com rot vault inst : DW) (here : Word × Word × Word)
    (hio : InstOf P (vault.v V) (inst.v V) here) (hopens : Sv3dOpens H Q (pre.v V) (V i0.id))
    (hxt_tape : crossingsAt mem (V nexit.id).toNat (V xtape.id) = spanTapeExits mem)
    (hfirst_eq : V keysFirst.id = (mem (spanNames mem + 20#64)).1)
    (hcnt_eq : V keysCount.id = (mem (spanNames mem + 20#64)).2)
    (hbase_eq : V kidBase.id = spanKidBase mem)
    (hkey_eq : V kidKey.id = spanKidKey mem)
    (hn10 : 10 ≤ n) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ nexit.id < n ∧ ref.id < n ∧ rtape.id < n ∧ xtape.id < n ∧
      ctape.id < n ∧ i0.id < n ∧ kidBase.id < n ∧ kidKey.id < n ∧ keysFirst.id < n ∧ keysCount.id < n)
    (hd : pre.Lt n ∧ k0.Lt n ∧ com.Lt n ∧ rot.Lt n ∧ vault.Lt n ∧ inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es
      (spanB2 fixed zero nrec nexit ref rtape xtape ctape i0 kidBase kidKey keysFirst keysCount pre k0 com rot vault inst)
      (fun r _ _ => Nonempty (SpanRun H Q P CallOk mem fixed (pre.v V) (vault.v V) (V r.id))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _⟩ := hd
  unfold spanB2
  dsimp only [W.fromHashPtr]
  refine SemBWP.step (Fold.keysM_bwp (some fixed) (by show 10 ≤ _; omega)) ?_
  intro fks _ _ _ ⟨_, _, hfks⟩
  bstep kch hkch
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro kr0 _ _ _ ⟨_, _, hc0, _⟩
  bstep ke hke
  bfrag readD_bwp (by wlt) with kx hkx
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hsamek⟩
  bstep bound hbound
  refine SemBWP.step (Fold.childM_bwp (by wlt)) ?_
  intro cp _ _ _ ⟨_, _, heven, hlow, hchildCall, hcp⟩
  refine SemBWP.step (Fold.keyM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro cq _ _ _ ⟨_, _, hnum, hspn, hnam, hbat, hown, hcq⟩
  refine SemBWP.step (Fold.statementM_bwp (by wlt) (by wlt)) ?_
  intro st _ _ _ ⟨_, ⟨_, _, _, _, _, _, _⟩, hsat⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hinstEq⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hclEq⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hactsLt⟩
  bfrag allocD_bwp (by dlt) with root hroot
  have hchain : Fold.Chained H Q mem (V keysFirst.id) (V keysCount.id)
      [V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id] (V kr0.id) := by
    have h := hcall _ (hc0 rfl) rfl
    dsimp only at h
    rw [hkch, show (BitVec.ofNat 64 rSpanChain).toNat = rSpanChain from rfl, spanC_chain] at h
    exact h
  have hfks' : fks.v V = fixed := hfks
  have hnamed : chain H (Fold.blocksAt mem (V keysFirst.id) (V keysCount.id).toNat) = fixed ∧
      ChainIn H Q Dg.zero (Fold.blocksAt mem (V keysFirst.id) (V keysCount.id).toNat) := by
    have c1 := hchain.1
    have c3 := hchain.2.2.1
    have vz : dgAt [V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id] 0 = Dg.zero := by
      simp only [dgAt, List.getD_cons_zero, List.getD_cons_succ, h0]; rfl
    rw [vz] at c1 c3
    have ekx : recAt mem (mem (V kr0.id)).1 = fixed := by
      change recAt mem (mem (V kr0.toConsPtr.id)).1 = fixed
      rw [← hke.1, ← hkx, hsamek rfl, hfks']
    exact ⟨c1.symm.trans ekx, c3⟩
  have hS : heapStream mem (V cp.id) = SpanChildChecked.stream mem (V kidBase.id) := by rw [hcp]; rfl
  have hT : heapStream mem (V cq.id) = SpanChildChecked.tail mem (V kidBase.id) (V kidKey.id) := by rw [hcq, hcp]; rfl
  rw [hS, hT] at hsat
  rw [hS] at hnam hown
  rw [hfks'] at hown
  have hactsLt' : (SpanChildChecked.tail mem (V kidBase.id) (V kidKey.id) (Fold.nameWords + Fold.outsAt)).toNat < Fold.actsBound := by
    have := hactsLt rfl
    rw [hbound, hsat.acts] at this
    exact this
  have hchild : SpanChildChecked CallOk mem (inst.v V) fixed (V keysFirst.id) (V keysCount.id) (V kidBase.id) (V kidKey.id) :=
    ⟨heven, hlow, hchildCall, hnum, hspn, hnam, hbat, hown, hsat.inst.symm.trans (hinstEq rfl), hactsLt'⟩
  have hpreEq' : st.pre.v V = pre.v V := hpreEq rfl
  have hclEq' : st.claims.v V = Dg.zero := (hclEq rfl).trans (dw0 h0)
  clear hchain hfks hfks' hc0 hke hkx hsamek hbound heven hlow hchildCall hcp hnum hnam hbat hown hcq hpreEq hinstEq hclEq hactsLt hactsLt' hS hT
  refine (spanC_bwp hs hcall zero nrec st.acts rtape xtape ctape nexit i0 ref root pre st.post rot k0 st.deposits st.exits vault com inst h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩).weaken ?_
  intro r _ _ _ entries
  obtain ⟨ds, prev, taken, carried, hd, ed, ex, tot, he, ee, fits, hexits, htot, appr, forced, hret1, hret2⟩ := entries
  have lr := recordsAt_length mem (V nrec.id).toNat (V rtape.id)
  have lx := crossingsAt_length mem (V nexit.id).toNat (V xtape.id)
  exact ⟨{
    inst := inst.v V
    here := here
    i0 := V i0.id
    rs := recordsAt mem (V nrec.id).toNat (V rtape.id)
    ds := ds
    es := crossingsAt mem (V nexit.id).toNat (V xtape.id)
    prev := prev
    s := ⟨vault.v V, pre.v V, st.post.v V, rot.v V, ex, V nexit.id, tot, com.v V,
      if recordsAt mem (V nrec.id).toNat (V rtape.id) = [] then Dg.zero else linked keccakF24 prev (recordsAt mem (V nrec.id).toNat (V rtape.id)),
      V i0.id + V nrec.id, V ref.id⟩
    first := V keysFirst.id
    cnt := V keysCount.id
    base := V kidBase.id
    key := V kidKey.id
    acts := V st.acts.id
    first_eq := hfirst_eq
    cnt_eq := hcnt_eq
    base_eq := hbase_eq
    key_eq := hkey_eq
    instOf := hio
    opens := hopens
    named := hnamed
    child := hchild
    childPre := hsat.pre.symm.trans hpreEq'
    childPost := hsat.post.symm
    childActs := hsat.acts.symm
    childClaims := hsat.claims.symm.trans hclEq'
    childDeposits := hsat.deposits.symm.trans ed.symm
    childExits := hsat.exits.symm.trans ee.symm
    taken := taken
    carried := carried
    hd := hd
    he := he
    exitsFit := fits
    svault := rfl
    spre := rfl
    sexits := hexits
    scount := by rw [lx, sv3d_w64]
    stotal := htot
    sinbox := rfl
    sconsumed := by rw [lr, sv3d_w64]
    sfew := by rw [lr]; exact (V nrec.id).isLt
    approved := appr
    forced := fun z => by
      obtain ⟨hrot, hlt32, hactsEq⟩ := forced z
      have hlen_ds : ds.length = (V nrec.id).toNat := taken.length.symm.trans lr
      have hcs_le : spanCalls (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds ≤ (V nrec.id).toNat := by
        rw [← hlen_ds]; exact spanCalls_le _ _ _
      have howes_eq : owes (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds =
          (recordsAt mem (V nrec.id).toNat (V rtape.id)).length +
            spanCalls (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds := by
        rw [owes_eq_len_add_spanCalls, ← taken.length]
      have howes_lt : owes (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds < 2 ^ 64 := by
        rw [howes_eq, lr]; omega
      have hacts_w : V st.acts.id = w64 (owes (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds) := by
        rw [hactsEq, ← hxt_tape, howes_eq, lr]
        have hnr : V nrec.id = w64 (V nrec.id).toNat := (sv3d_w64 _).symm
        have hsum : w64 (V nrec.id).toNat + w64 (spanCalls (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds) =
            w64 ((V nrec.id).toNat + spanCalls (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds) :=
          (BitVec.ofNat_add _ _).symm
        exact (congrArg (· + _) hnr).trans hsum
      have hacts_nat : (V st.acts.id).toNat = owes (crossingsAt mem (V nexit.id).toNat (V xtape.id)) (V i0.id) ds := by
        rw [hacts_w]; exact w64_toNat howes_lt
      exact ⟨hrot, by rw [lr]; exact hlt32, hacts_w, hacts_nat, hacts_nat.trans howes_eq⟩
    retPost := by rw [hret1]; exact hroot
    retOuts := hret2
  }⟩

set_option maxHeartbeats 2000000 in
private theorem spanB_bwp (hs : IsComp H Q sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c)
    (zero names i0 : W .u64) (pre vault inst : DW) (here : Word × Word × Word)
    (hio : InstOf P (vault.v V) (inst.v V) here) (hopens : Sv3dOpens H Q (pre.v V) (V i0.id))
    (hnames : V names.id = spanNames mem)
    (hn10 : 10 ≤ n) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ names.id < n ∧ i0.id < n)
    (hd : pre.Lt n ∧ vault.Lt n ∧ inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (spanB fixed zero names i0 pre vault inst)
      (fun r _ _ => Nonempty (SpanRun H Q P CallOk mem fixed (pre.v V) (vault.v V) (V r.id))) := by
  obtain ⟨_, _, _⟩ := hw
  obtain ⟨_, _, _⟩ := hd
  unfold spanB
  dsimp only
  bstep p₀ e0
  bstep rx e1
  bstep p₁ e2
  bstep rr e3
  bstep p₂ e4
  bstep xc e5
  bstep p₃ e6
  bfrag sv3d_readPair_bwp (by wlt) with k0 e7
  bstep p₅ e8
  bfrag sv3d_readPair_bwp (by wlt) with com e9'
  bstep p₇ e10
  bfrag sv3d_readPair_bwp (by wlt) with rot e11
  bstep p₉ e12
  bstep kb e13
  bstep p₁₀ e14
  bstep kl e15
  dsimp only [W.toConsPtr] at e1 e5 e13 e15
  have hxt_tape : crossingsAt mem (V rx.2.id).toNat (V xc.1.id) = spanTapeExits mem := by
    rw [e1.2, e5.1, e0, e4, hnames]; rfl
  have hfirst_eq : V kl.1.id = (mem (spanNames mem + 20#64)).1 := by rw [e15.1, e14, hnames]
  have hcnt_eq : V kl.2.id = (mem (spanNames mem + 20#64)).2 := by rw [e15.2, e14, hnames]
  have hbase_eq : V kb.1.id = spanKidBase mem := by rw [e13.1, e12, hnames]; rfl
  have hkey_eq : V kb.2.id = spanKidKey mem := by rw [e13.2, e12, hnames]; rfl
  exact spanB2_bwp hs hcall zero rx.1 rx.2 rr.1 rr.2 xc.1 xc.2 i0 kb.1 kb.2 kl.1 kl.2 pre k0 com rot vault inst here hio hopens
    hxt_tape hfirst_eq hcnt_eq hbase_eq hkey_eq
    (by omega) h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩

attribute [local irreducible] spanSettleProg in
set_option maxHeartbeats 2000000 in
/-- **What a run of `spanSettleProg fixed` establishes**, given `hcall` for helper regions `10..18`. -/
theorem spanSettleProg_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (hcall : ∀ c, CallOk c → ContractCallOk (spanContracts fixed H Q) mem c) :
    SemBWP mem sponge CallOk V ⟨10⟩ true 11 es (spanSettleProg fixed) (fun r _ _ =>
      Nonempty (SpanRun H Q P CallOk mem fixed ((dwAt 2).v V) ((dwAt 6).v V) (V r.id))) := by
  rw [spanSettle_parts]
  unfold spanA
  dsimp only
  bstep zero h0
  bstep nine h9
  bstep nm e9
  refine SemBWP.step (sv3d_instM_bwp hp (by wlt) (by dlt) (by wlt) h0) ?_
  intro ih _ _ _ ⟨_, ⟨_, _, _, _⟩, io⟩
  try dsimp only
  refine SemBWP.step (sv3d_openM_bwp hs (by dlt) (by wlt) h0) ?_
  intro i0 _ _ _ ⟨_, _, opens⟩
  dsimp only [W.toConsPtr] at e9
  have hnames : V nm.2.id = spanNames mem := by rw [e9.2, h9]; rfl
  exact spanB_bwp hs hcall zero nm.2 i0 (dwAt 2) (dwAt 6) ih.1 (V ih.2.1.id, V ih.2.2.1.id, V ih.2.2.2.id) io opens hnames
    (by omega) h0 ⟨by wlt, by wlt, by wlt⟩ ⟨by dlt, by dlt, by dlt⟩

end Entry

/-! ## Book-level soundness -/

/-- The children's verifier inside `custodySpanBook fixed` is `TransparentMachine.machineBook`. -/
theorem custodySpanBook_is (fixed : Dg) : IsMachine (custodySpanBook fixed) := by
  have key := has_of (custodySpanBook fixed) 19 (by decide) (custodySpanBook_ids fixed)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

attribute [local irreducible] spanSettleProg in
/-- **An accepted run of `custodySpanBook fixed`** from entry region `9` with status `0` is a `SpanRun`
whose child call derives in `BookSem (custodySpanBook fixed)`. -/
theorem custodySpanBook_run (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge) (fixed : Dg)
    (mem : Heap) (r : SRec) (hder : BookSem (custodySpanBook fixed) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 rSpanSettle) (hst : r.status = 0#64) :
    Nonempty (SpanRun H Q P (fun c => BookSem (custodySpanBook fixed) mem sponge c) mem fixed (dgAt r.carry 0) (dgAt r.carry 4) r.ret) := by
  have hid := custodySpanBook_ids fixed
  have key := has_of (custodySpanBook fixed) 19 (by decide) hid
  have hids : ∀ src ∈ (custodySpanBook fixed).srcs, src.regionId < 2 ^ 64 := fun s hm => by
    have := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [hid, List.mem_range] at this
    exact Nat.lt_trans this (by decide)
  have hRegions := custodySpanBook_helper_regions (H := H) (Q := Q) fixed hs hk
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = rSpanSettle := by
      have e := congrArg BitVec.toNat (hid0.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hids src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have he : src = spanSettleSrc fixed := key rSpanSettle _ rfl src hsrc (by rw [hz])
    subst he
    obtain ⟨hsrc0, _, _, _⟩ := semRegionC_no_slots rSpanSettle "ssq_span_settle" 1 8 (spanSettleProg fixed)
    have hnc : (spanSettleSrc fixed).ncarry = 8 := by unfold spanSettleSrc; rw [hsrc0]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (spanSettleSrc fixed) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge
          (fun c => BookSem (custodySpanBook fixed) mem sponge c ∧ ContractCallOk (spanContracts fixed H Q) mem c) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hc => ?_⟩
      have hd : BookSem (custodySpanBook fixed) mem sponge c := hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)
      exact ⟨hd, prove_sembook_all_records (custodySpanBook fixed) hids sponge (spanContracts fixed H Q) hRegions mem c hd⟩
    have res := (SemM.evalSrcC_wp rSpanSettle "ssq_span_settle" 1 8 (spanSettleProg fixed) r.arg0 r.arg1 r.fuelIn r.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge
          (fun c => BookSem (custodySpanBook fixed) mem sponge c ∧ ContractCallOk (spanContracts fixed H Q) mem c) qr) →
        Nonempty (SpanRun H Q P (fun c => BookSem (custodySpanBook fixed) mem sponge c) mem fixed (dgAt r.carry 0) (dgAt r.carry 4) ret))
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hpre : DW.v V (dwAt 2) = dgAt r.carry 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hv : DW.v V (dwAt 6) = dgAt r.carry 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        have h := ((spanSettleProg_bwp (H := H) (Q := Q) (P := P) (fixed := fixed) (es := es₁) hs hp (fun _ hc => hc.2)).weaken
          (Q := fun retW _ _ => Nonempty (SpanRun H Q P (fun c => BookSem (custodySpanBook fixed) mem sponge c) mem fixed (dgAt r.carry 0) (dgAt r.carry 4) (V retW.id)))
          (fun _ _ _ _ ⟨h⟩ => ⟨by
            have h := h.mono (C' := fun c => BookSem (custodySpanBook fixed) mem sponge c) fun _ hc => hc.1
            rwa [hpre, hv] at h⟩)).hold hlen₁ hgLt hgBit hAgF hStF hLogF
        exact h⟩)
      (hstatus.trans hst)).2 hlog
    unfold spanSettleSrc at hret
    rw [hret] at res
    exact res

/-- **The verified child of `custodySpanBook fixed` is a proof of the shape its key names** (`Fold.called_proof`). -/
theorem span_kid_proof (fixed : Dg) {mem : Heap} {dom : UInt8} {inst : Dg} {first cnt base key : Word}
    (h : SpanChildChecked (fun c => BookSem (custodySpanBook fixed) mem (realSponge 12 dom) c) mem inst fixed first cnt base key)
    (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : recAt mem (first + (key + key)) = Fold.dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → SpanChildChecked.stream mem base (Fold.nameWords + j) = S 0 w :=
  Fold.called_proof (custodySpanBook_is fixed) h.even h.low h.call (h.name.trans hname) c hD

/-! ## Kernel settlement for folded & closed spans -/

/-- `Closing.insideBackend` never accepts a stuck-call claim, so `MempoolBook.Honest` holds unconditionally. -/
private theorem insideBackend_honest {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {inst : Dg} (law : Mempool.Law) :
    Honest H Q cfg (Closing.insideBackend H Q ev Says inst) law :=
  fun _ _ _ _ _ _ _ h => Bool.noConfusion h

/-- **Force-window entries-alone theorem (W2)**: for any `SpanRun` with `r.s.committee = Dg.zero` whose
child satisfies `Closing.Runs`, collapsing the linked span via `BatchSpan.span_is_one_run` and applying
`MempoolBook.entries_alone` + `MempoolBook.solana_settles` shows that the whole multi-batch span is
`Ends` (`Mempool.Took`) and `Mempool.replay` of Solana's inbox entries alone (including native `kind = 1`
forced calls and refunds). `Honest` holds automatically because `Closing.insideBackend.stuck = false`. -/
theorem custodySpan_entries_alone {E : Type} [Nonempty E] {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (bc : BookCfg H Q cfg) (r : SpanRun H Q P C mem fixed pre vault ret)
    (hchild : Closing.Runs H Q ev Says r.inst pre r.s.post (spanChildOuts mem r.base r.key))
    (hcom : r.s.committee = Dg.zero)
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[st.inbox + j]? = some (spanDepositOf H r.rs[j])) :
    Broken H Q ∨
      (∀ (law : Mempool.Law), Ends H Q cfg (Closing.insideBackend H Q ev Says r.inst) law st r.rs.length r.s.post) ∧
      (∀ (law : Mempool.Law), Mempool.Faithful cfg (Closing.insideBackend H Q ev Says r.inst) law → Mempool.Keeps law →
        r.s.post = rootOf H (Mempool.replay cfg law st ((cfg.deposits.drop st.inbox).take r.rs.length))) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  have hchild' : Closing.Runs H Q ev Says r.inst pre r.s.post
      (r.acts :: (Dg.zero.words ++ ((chain H (inBlocks r.ds)).words ++ (chain H (outBlocks r.es)).words))) := by
    rwa [r.childOuts_eq] at hchild
  have i0e : r.i0 = w64 st.inbox := by
    obtain ⟨acc, done, reg, held, fees, slot, bond, o₁, o₂, o₃⟩ := r.opens
    obtain ⟨ps, x, l, ⟨ne, lk, _, _, _⟩, _, _, _, _, _⟩ := hchild'.unfold
    cases ps with
    | nil => exact absurd rfl ne
    | cons p ps' =>
      obtain ⟨k, c, op, ci, h₁, h₂, ep, _⟩ := lk.1
      have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
      have t := chain_eq nb o₂ h₂ (o₃.trans ep.symm)
      simp only [topBlocks, List.cons.injEq, and_true] at t
      have a := chain_eq nb o₁ h₁ t.1
      simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at a
      rw [a.2.2.2, rel.inbox, w64_of]
  obtain ⟨ps, along⟩ := hchild'.unfold
  have along' : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst) r.inst pre r.s.post
      (r.acts :: ((chain H ([] : List Dg)).words ++ ((chain H (inBlocks r.ds)).words ++ (chain H (outBlocks r.es)).words))) ps := along
  have hclIn : ChainIn H Q Dg.zero ([] : List Dg) := trivial
  have hclHeld : ∀ y ∈ ([] : List Dg), Held H Q (Closing.insideBackend H Q ev Says r.inst) r.inst y := fun _ m => absurd m List.not_mem_nil
  obtain ⟨ne, lk, last, ed, ee, _, count, _, all⟩ := along'.compared nb (fun _ m => m.held) hclIn hclHeld r.hd r.he
  have oneStep := span_is_one_run nb lk ne
  rw [last] at oneStep
  have nd : NextDeposits H Q cfg st.inbox (total ps).deposits := by
    rw [ed]; exact r.taken.next st.inbox r.carried queue
  obtain ⟨_, _, _, howes, _⟩ := r.forced hcom
  have hcnt : (total ps).acts = owes (total ps).exits (w64 st.inbox) (total ps).deposits := by
    rw [count, howes, i0e, ed, ee]
  have hlen_eq : (total ps).deposits.length = r.rs.length := by rw [ed, ← r.taken.length]
  refine .inr ⟨fun law => ?_, fun law hf hk => ?_⟩
  · rcases entries_alone bc (insideBackend_honest law) (Closing.insideBackend_sigs r.inst) oneStep all g w ri e nd hcnt with b | ends
    · exact absurd b nb
    · rwa [hlen_eq] at ends
  · rcases solana_settles bc (insideBackend_honest law) hf hk (Closing.insideBackend_sigs r.inst) oneStep all g w ri e nd hcnt with b | rep
    · exact absurd b nb
    · rwa [hlen_eq] at rep

/-- **A `SpanRun` whose child satisfies `Closing.Runs` settles a span of the kernel.**
Supports native deposits, native forced public calls (`kind = 1` with refund scan), and bridged tokens.
Retains `StateIn H Q st'` and `RootIn H Q st'`. Under force window (`s.committee = Dg.zero`), proves
exact `acts.length = owes es (w64 st.inbox) ds = rs.length + spanCalls es (w64 st.inbox) ds` (zero `2^64` wrap)
AND embeds `Ends` (`Mempool.Took`) + `Mempool.replay` for the entire multi-batch span via `custodySpan_entries_alone`
(note: exit payment `acts.flatMap exitsOf = r.es.map (·.pays H)` is stated of the `acts` witness from
`Closing.runs_settle`, whereas `Ends` gives the `Mempool.Took` action list `as`), plus the deposit-only
`forcedPlan` specialization when no native `kind = 1` calls are present. -/
theorem custodySpan_settles {E : Type} [Nonempty E] {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (bc : BookCfg H Q cfg) (r : SpanRun H Q P C mem fixed pre vault ret)
    (hchild : Closing.Runs H Q ev Says r.inst pre r.s.post (spanChildOuts mem r.base r.key))
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = pre) :
    Broken H Q ∨
      SpanTaken H r.s.ref (w64 st.inbox) r.rs r.ds ∧
      r.s.consumedTo = w64 st.inbox + w64 r.rs.length ∧
      ((∀ j (hj : j < r.rs.length), cfg.deposits[st.inbox + j]? = some (spanDepositOf H r.rs[j])) →
        ∃ (acts : List (Action E)) (st' : L2State),
          applyAll cfg (Closing.insideBackend H Q ev Says r.inst) st acts = some st' ∧
          Good st' ∧ StateIn H Q st' ∧ RootIn H Q st' ∧ rootOf H st' = r.s.post ∧
          acts.flatMap exitsOf = r.es.map (fun x => x.pays H) ∧
          r.es.length ≤ 2048 ∧ st'.inbox = st.inbox + r.rs.length ∧
          (r.s.committee = Dg.zero →
            acts.length = owes r.es (w64 st.inbox) r.ds ∧
            acts.length = r.rs.length + spanCalls r.es (w64 st.inbox) r.ds ∧
            (∀ (law : Mempool.Law), Ends H Q cfg (Closing.insideBackend H Q ev Says r.inst) law st r.rs.length r.s.post) ∧
            (∀ (law : Mempool.Law), Mempool.Faithful cfg (Closing.insideBackend H Q ev Says r.inst) law → Mempool.Keeps law →
              r.s.post = rootOf H (Mempool.replay cfg law st ((cfg.deposits.drop st.inbox).take r.rs.length)))) ∧
          (r.s.committee = Dg.zero → (∀ rec ∈ r.rs, ¬(rec.mint = Dg.zero ∧ rec.kind = 1#64)) →
            acts.length = r.rs.length ∧ acts = forcedPlan H cfg st r.rs ∧
            st' = Mempool.replay cfg (fun _ _ => none) st (r.rs.map (depositOf H)))) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  have hchild' : Closing.Runs H Q ev Says r.inst pre r.s.post
      (r.acts :: (Dg.zero.words ++ ((chain H (inBlocks r.ds)).words ++ (chain H (outBlocks r.es)).words))) := by
    rwa [r.childOuts_eq] at hchild
  -- The pre-root's opened inbox cursor `r.i0` equals `w64 st.inbox`.
  have i0e : r.i0 = w64 st.inbox := by
    obtain ⟨acc, done, reg, held, fees, slot, bond, o₁, o₂, o₃⟩ := r.opens
    obtain ⟨ps, x, l, ⟨ne, lk, _, _, _⟩, _, _, _, _, _⟩ := hchild'.unfold
    cases ps with
    | nil => exact absurd rfl ne
    | cons p ps' =>
      obtain ⟨k, c, op, ci, h₁, h₂, ep, _⟩ := lk.1
      have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
      have t := chain_eq nb o₂ h₂ (o₃.trans ep.symm)
      simp only [topBlocks, List.cons.injEq, and_true] at t
      have a := chain_eq nb o₁ h₁ t.1
      simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at a
      rw [a.2.2.2, rel.inbox, w64_of]
  refine .inr ⟨i0e ▸ r.taken, i0e ▸ r.sconsumed, fun queue => ?_⟩
  have nd : NextDeposits H Q cfg st.inbox r.ds := r.taken.next st.inbox r.carried queue
  rcases Closing.runs_settle bc r.hd r.he hchild' g w ri e nd with
    b | ⟨acts, st', run, g', w', ri', root, small, lenNat, lenW, pays⟩
  · exact absurd b nb
  -- The final inbox cursor advances by exactly `r.rs.length` across the whole span.
  have cursor : st'.inbox = st.inbox + r.rs.length := by
    obtain ⟨ps, along⟩ := hchild'.unfold
    have along' : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst) r.inst pre r.s.post
        (r.acts :: ((chain H ([] : List Dg)).words ++ ((chain H (inBlocks r.ds)).words ++ (chain H (outBlocks r.es)).words))) ps := along
    have hclIn : ChainIn H Q Dg.zero ([] : List Dg) := trivial
    have hclHeld : ∀ y ∈ ([] : List Dg), Held H Q (Closing.insideBackend H Q ev Says r.inst) r.inst y := fun _ m => absurd m List.not_mem_nil
    obtain ⟨ne, lk, last, ed, _, _, _, _, _⟩ := along'.compared nb (fun _ m => m.held) hclIn hclHeld r.hd r.he
    have oneStep := span_is_one_run nb lk ne
    rw [last] at oneStep
    have hinb := oneStep.inbox nb g w ri e g' w' ri' root
    rw [ed, ← r.taken.length] at hinb
    exact hinb
  refine ⟨acts, st', run, g', w', ri', root, pays, r.exitsFit, cursor, fun z => ?_, fun z noCall => ?_⟩
  · obtain ⟨_, _, _, howes, hcalls⟩ := r.forced z
    rw [i0e] at howes hcalls
    rcases custodySpan_entries_alone bc r hchild z g w ri e queue with b | ⟨hends, hrep⟩
    · exact absurd b nb
    · exact ⟨lenNat.trans howes, lenNat.trans hcalls, hends, hrep⟩
  · obtain ⟨_, _, _, _, hcalls⟩ := r.forced z
    have hzero := (r.taken.taken_of_no_calls noCall).2 r.es
    have hlen : acts.length = r.rs.length := by rw [lenNat, hcalls, hzero, Nat.add_zero]
    have hcount : w64 acts.length = w64 r.rs.length := congrArg w64 hlen
    have queue' : ∀ j (hj : j < r.rs.length), cfg.deposits[st.inbox + j]? = some (depositOf H r.rs[j]) := fun j hj => by
      rw [← spanDepositOf_of_no_call H r.rs[j] (noCall _ (List.getElem_mem hj))]
      exact queue j hj
    exact (forced_custody_actions run queue' cursor r.sfew hcount).resolve_left (Nat.not_le.mpr small)

/-- **One-step end-to-end theorem (C2)**: from an accepted `BookSem (custodySpanBook fixed)` run and a
`Closing.Proofs` tree for its child under `spanKeysList mem` (whose `chain H` equals `fixed`), directly
produces the kernel settlement via `Closing.tree_runs`, with all 32 `Settled.words` bound to `r`'s public
inputs and outputs, retaining `StateIn H Q st'` and `RootIn H Q st'`, and including `Ends` / `Mempool.replay`
under force window.
(Exit payment `acts.flatMap exitsOf = run.es.map (·.pays H)` is stated of the `acts` witness from
`Closing.runs_settle`, whereas `Ends` gives the `Mempool.Took` action list `as` under force window.) -/
theorem custodySpanBook_settles {E : Type} [Nonempty E] {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge)
    (bc : BookCfg H Q cfg) (fixed : Dg) (mem : Heap) (r : SRec)
    (hder : BookSem (custodySpanBook fixed) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 rSpanSettle) (hst : r.status = 0#64)
    (signed : ∀ name, (spanKeysList mem)[Fold.ordersKey]? = some name → ∀ S, Says name S → Closing.OrdersSay H Q S)
    (righted : ∀ name, (spanKeysList mem)[Fold.rightsKey]? = some name → ∀ S, Says name S → Closing.RightsSay H Q S)
    (joined : Closing.Joined H Q ev Says (spanKeysList mem))
    (hproof : Closing.Proofs H Q Says sponge (spanKeysList mem)
      (Fold.dgS (SpanChildChecked.stream mem (spanKidBase mem)) (Fold.nameWords + Fold.instAt))
      (dgAt r.carry 0) (recAt mem (mem r.ret).1) (spanChildOuts mem (spanKidBase mem) (spanKidKey mem)))
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = dgAt r.carry 0) :
    Broken H Q ∨
      ∃ (run : SpanRun H Q P (fun c => BookSem (custodySpanBook fixed) mem sponge c) mem fixed (dgAt r.carry 0) (dgAt r.carry 4) r.ret),
        chain H (spanKeysList mem) = fixed ∧
        run.s.words = (dgAt r.carry 4).words ++ (dgAt r.carry 0).words ++ run.s.post.words ++ run.s.outs ∧
        SpanTaken H run.s.ref (w64 st.inbox) run.rs run.ds ∧
        run.s.consumedTo = w64 st.inbox + w64 run.rs.length ∧
        ((∀ j (hj : j < run.rs.length), cfg.deposits[st.inbox + j]? = some (spanDepositOf H run.rs[j])) →
          ∃ (acts : List (Action E)) (st' : L2State),
            applyAll cfg (Closing.insideBackend H Q ev Says run.inst) st acts = some st' ∧
            Good st' ∧ StateIn H Q st' ∧ RootIn H Q st' ∧ rootOf H st' = run.s.post ∧
            acts.flatMap exitsOf = run.es.map (fun x => x.pays H) ∧
            run.es.length ≤ 2048 ∧ st'.inbox = st.inbox + run.rs.length ∧
            (run.s.committee = Dg.zero →
              acts.length = owes run.es (w64 st.inbox) run.ds ∧
              acts.length = run.rs.length + spanCalls run.es (w64 st.inbox) run.ds ∧
              (∀ (law : Mempool.Law), Ends H Q cfg (Closing.insideBackend H Q ev Says run.inst) law st run.rs.length run.s.post) ∧
              (∀ (law : Mempool.Law), Mempool.Faithful cfg (Closing.insideBackend H Q ev Says run.inst) law → Mempool.Keeps law →
                run.s.post = rootOf H (Mempool.replay cfg law st ((cfg.deposits.drop st.inbox).take run.rs.length)))) ∧
            (run.s.committee = Dg.zero → (∀ rec ∈ run.rs, ¬(rec.mint = Dg.zero ∧ rec.kind = 1#64)) →
              acts.length = run.rs.length ∧ acts = forcedPlan H cfg st run.rs ∧
              st' = Mempool.replay cfg (fun _ _ => none) st (run.rs.map (depositOf H)))) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨run⟩ := custodySpanBook_run hs hp hk fixed mem r hder hreg hst
  have hkeys_eq : Fold.blocksAt mem run.first run.cnt.toNat = spanKeysList mem := by
    rw [run.first_eq, run.cnt_eq]; rfl
  have hnamed_list : chain H (spanKeysList mem) = fixed ∧ ChainIn H Q Dg.zero (spanKeysList mem) := by
    rw [← hkeys_eq]; exact run.named
  have hproof' : Closing.Proofs H Q Says sponge (spanKeysList mem) run.inst (dgAt r.carry 0) run.s.post
      (spanChildOuts mem run.base run.key) := by
    rw [← run.base_eq, ← run.key_eq] at hproof
    unfold SpanChildChecked.stream at hproof
    rw [run.child.inst, run.retPost] at hproof
    exact hproof
  have hchild : Closing.Runs H Q ev Says run.inst (dgAt r.carry 0) run.s.post (spanChildOuts mem run.base run.key) :=
    Closing.tree_runs hs nb hnamed_list.2 signed righted joined hproof'
  rcases custodySpan_settles bc run hchild g w ri e with b | ⟨htak, hcons, hset⟩
  · exact absurd b nb
  exact .inr ⟨run, hnamed_list.1, run.words, htak, hcons, hset⟩

/-! ## Teeth -/

/-- Execution descriptors (slots 6 and 7) are rejected as children of `custodySpanBook`. -/
#tooth tooth_span_exec_slots_rejected :
    ∀ {C : SRec → Prop} {mem : Heap} {inst fixed : Dg} {first cnt base : Word},
      ¬ SpanChildChecked C mem inst fixed first cnt base 6#64 ∧
      ¬ SpanChildChecked C mem inst fixed first cnt base 7#64 := by
  intro _ _ _ _ _ _ _
  exact ⟨fun h => absurd h.span (by decide), fun h => absurd h.span (by decide)⟩

/-- Orders proofs (`key = ordersKey = 2`) are rejected as children of `custodySpanBook`. -/
#tooth tooth_span_orders_key_rejected :
    ∀ {C : SRec → Prop} {mem : Heap} {inst fixed : Dg} {first cnt base : Word},
      ¬ SpanChildChecked C mem inst fixed first cnt base (BitVec.ofNat 64 Fold.ordersKey) := by
  intro _ _ _ _ _ _ _ h
  exact h.batch.1 rfl

/-- A span whose child leaves a nonzero claim digest cannot satisfy `SpanRun`. -/
#tooth tooth_span_claims_must_be_zero :
    ∀ {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word} (r : SpanRun H Q P C mem fixed pre vault ret),
      Fold.dgS (SpanChildChecked.tail mem r.base r.key) (Fold.nameWords + (Fold.outsAt + 1)) ≠ Dg.zero → False := by
  intro _ _ _ _ _ _ r h
  exact h r.childClaims

/-- Two inbox records in the wrong sequence order (`seq = 1` before `seq = 0` from `i0 = 0`) have no `SpanRun`. -/
#tooth tooth_span_out_of_order_records_refused :
    ∀ {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
      (r : SpanRun H Q P C mem fixed pre vault ret) (r0 r1 : Record),
      r.i0 = 0#64 → r.rs = [r0, r1] → r0.seq = 1#64 → r1.seq = 0#64 → False := by
  intro _ _ _ _ _ _ r r0 r1 hi hrs h0 _
  have ht := r.taken
  rw [hi, hrs] at ht
  generalize r.ds = ds at ht
  cases ht with
  | cons hseq _ _ _ => exact absurd (h0.symm.trans hseq) (by decide)

/-- Under force window (`committee = 0`) with deposit-only records, an extra action (`acts = w64 (rs.length + 1)`) has no `SpanRun`. -/
#tooth tooth_span_force_extra_action_refused :
    ∀ {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
      (r : SpanRun H Q P C mem fixed pre vault ret),
      r.s.committee = Dg.zero →
      (∀ rec ∈ r.rs, ¬(rec.mint = Dg.zero ∧ rec.kind = 1#64)) →
      r.acts = w64 (r.rs.length + 1) → False := by
  intro _ _ _ _ _ _ r hcom hnc hacts
  obtain ⟨_, hlt, _, _, hcalls⟩ := r.forced hcom
  have hzero := (r.taken.taken_of_no_calls hnc).2 r.es
  rw [hacts, w64_toNat (by omega), hzero, Nat.add_zero] at hcalls
  omega

/-- A native `kind = 1` forced call adds 2 actions unrefunded and 1 action when refunded (`kBack`). -/
#tooth tooth_span_forced_call_and_refund :
    ∀ (H : Comp) (r : Record), r.mint = Dg.zero → r.kind = 1#64 →
      SpanEntersAs H r ⟨r.recipient, r.amount, kCall, carried H r.refund r.payload⟩ ∧
      owes [] r.seq [spanCrossing H r] = 2 ∧
      owes [givenBack r.refund r.amount r.seq] r.seq [spanCrossing H r] = 1 := by
  intro H r native forced
  simp [SpanEntersAs, spanCrossing, native, forced, owes, wentBack, givenBack]

/-- **Refund-scan tooth (W6, both directions)**: for a single native `kind = 1` forced call under force
window (`committee = 0`), a matching `givenBack` exit on `r.es` forbids `r.acts = 2#64` (requires `1`),
and a `givenBack` exit for a different inbox index `j ≠ r.i0` forbids `r.acts = 1#64` (requires `2`). -/
#tooth tooth_span_refund_scan_required :
    ∀ {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
      (r : SpanRun H Q P C mem fixed pre vault ret) (rec : Record) (back : Dg) (amt j : Word),
      r.s.committee = Dg.zero →
      r.rs = [rec] → rec.mint = Dg.zero → rec.kind = 1#64 →
      (r.es = [givenBack back amt r.i0] → r.acts ≠ 2#64) ∧
      (r.es = [givenBack back amt j] → j ≠ r.i0 → r.acts ≠ 1#64) := by
  intro _ _ _ _ _ _ r rec back amt j hcom hrs hmint hkind
  obtain ⟨_, _, _, howes, _⟩ := r.forced hcom
  have ht := r.taken
  rw [hrs] at ht
  generalize r.ds = ds at howes ht
  cases ht with
  | cons _ _ hent htail =>
    cases htail
    have hk : (spanCrossing H rec).kind = kCall := (spanCrossing_kind_kCall H rec).2 ⟨hmint, hkind⟩
    rw [← hent] at howes
    constructor
    · intro hes hacts
      rw [hes, hacts] at howes
      simp only [owes, hk, true_and, back_word, decide_true, Bool.true_eq_false, ↓reduceIte, Nat.add_zero] at howes
      exact absurd howes (by decide)
    · intro hes hne hacts
      rw [hes, hacts] at howes
      simp only [owes, hk, true_and, back_word, decide_eq_false hne, ↓reduceIte, Nat.add_zero] at howes
      exact absurd howes (by decide)

#assert_std_axioms SpanChildChecked.mono SpanRun.mono SpanRun.words SpanRun.childOuts_eq spanSettleProg_bwp
  custodySpanBook_is custodySpanBook_run span_kid_proof custodySpan_entries_alone custodySpan_settles custodySpanBook_settles
  tooth_span_exec_slots_rejected tooth_span_orders_key_rejected tooth_span_claims_must_be_zero
  tooth_span_out_of_order_records_refused tooth_span_force_extra_action_refused
  tooth_span_forced_call_and_refund tooth_span_refund_scan_required

end PanZk.Zkvm.SolanaSquared.Book
