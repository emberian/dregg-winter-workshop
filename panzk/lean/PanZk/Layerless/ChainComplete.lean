import PanZk.Layerless.ChainNext

/-!
# `PanZk.Layerless.ChainComplete` — an accepted `blockStep` is an accepted step of the class

`block_complete`: for every state `s` encoding a chain `c`, every block `b` that `blockStep`
accepts at `c` with the hashes the ports compute at `h`, and every call `x` whose words are the
ticket, the ledger leaf's true statement, the domain constants and the canonical hints
(`HintWords`: each hint the quotient its recipe names, of `c` and `b`), meeting the class's hash
ports at `h`, with the block's time below `2^62` and `count + 1` below `2^32`: the class's step on
`x` accepts with refusal code `0`.

`open_encodes`: the state an accepted `open` writes encodes the genesis chain its operands name.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords
open PanZk.Layerless.ChainBlock (Chain Params Ticket Block Kind eraOf required)
open PanZk.Layerless.Spine (NecessityState)
open PanZk.Pancake (boolWord)

set_option autoImplicit false

/-! ## Guards from their conditions -/

/-- **The block's guards hold when their conditions do** (the converse of `guards_hold`). -/
theorem guards_of (E : List W) (b : BlockOut) (g : GuardFacts E b) :
    ∀ ch ∈ Kit.checksOf (blockGs b) E, ch.1 = true := by
  have d1 : domContentW % 2 ^ 64 = domContentW := Nat.mod_eq_of_lt (by unfold domContentW; decide)
  have d2 : domSigmaW % 2 ^ 64 = domSigmaW := Nat.mod_eq_of_lt (by unfold domSigmaW; decide)
  have d3 : domBoundW % 2 ^ 64 = domBoundW := Nat.mod_eq_of_lt (by unfold domBoundW; decide)
  have d4 : domTipW % 2 ^ 64 = domTipW := Nat.mod_eq_of_lt (by unfold domTipW; decide)
  have ac : ∀ j i, (BExp.var (nargs + j + i)) = c (j + i) := fun j i => by
    simp only [c, Nat.add_assoc]
  simp only [Kit.checksOf, blockGs, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [G.all, G.any, List.foldl, val_and, val_or, Bool.and_eq_true, Bool.or_eq_true, val_eq,
    val_ne, val_ltu, val_le, nv_lit_mod, gbit, Nat.reduceMod, Nat.reducePow, Nat.reduceSub,
    d1, d2, d3, d4, val_eqO E 4 _ _ (by decide), val_isE E 7 _ _ (by decide),
    val_isE E 4 _ _ (by decide), ac]
  exact ⟨g.opened, ⟨g.time, g.count⟩, ⟨⟨⟨g.domContent, g.domSigma⟩, g.domBound⟩, g.domTip⟩,
    g.ledger, g.eraDesync, g.chain, g.registry, g.era, ⟨⟨g.timeLo, g.timeHi⟩, g.median⟩, g.parent,
    g.height, g.target, g.onePass, by simpa using g.unbound,
    ⟨⟨⟨⟨g.okQ, g.okW⟩, g.okI⟩, g.okPB⟩, g.okEM⟩, g.work⟩

#assert_std_axioms guards_of

/-! ## Hints and words -/

/-- The drift's magnitude of the next state, `|t - (anchorTime' + spacing · count)|`. -/
def distOf (P : Params) (c : Chain) (t : Nat) : Nat :=
  let B := (if c.count = 0 then t else c.anchorTime) + P.spacing * c.count
  if B ≤ t then t - B else B - t

/-- **The canonical hint words** of a block call on the chain `c`: each hint is the quotient its
recipe names (`ChainProg.recipes`), as a number of two words. -/
structure HintWords (P : Params) (c : Chain) (b : Block) (x : Call) : Prop where
  q : (opw x Op.hintQ).toNat + 2 ^ 64 * (opw x (Op.hintQ + 1)).toNat =
    distOf P c b.ticket.time * 65536 / P.halflife
  w : (opw x Op.hintW).toNat + 2 ^ 64 * (opw x (Op.hintW + 1)).toNat = 2 ^ 96 / required P c
  i : (opw x Op.hintI).toNat + 2 ^ 64 * (opw x (Op.hintI + 1)).toNat =
    2 ^ 96 / required P c * P.gammaNum / P.gammaDen
  pb : (opw x Op.hintPB).toNat + 2 ^ 64 * (opw x (Op.hintPB + 1)).toNat =
    ChainBlock.perBurn P (required P c) c.burnEma
  em : (opw x Op.hintEM).toNat + 2 ^ 64 * (opw x (Op.hintEM + 1)).toNat =
    ChainBlock.emaStep P c.burnEma
      (if b.ticket.kind.isIdle then 0 else ChainBlock.fee P c b.body)

theorem ops_pt {x : Call} {s : St} {a a' n : Nat} (ha : a + n ≤ Op.count) (ha' : a' + n ≤ Op.count)
    (h : ops x a n = ops x a' n) :
    ∀ i, i < n → nv (blockEnv x s) (o (a + i)) = nv (blockEnv x s) (o (a' + i)) := by
  intro i hi
  have := congrArg (fun l => l.getD i 0) h
  simp only [ops, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some] at this
  rw [nvo x _ (by omega), nvo x _ (by omega), this]

theorem ops_cws_pt {x : Call} {s : St} {a j n : Nat} (ha : a + n ≤ Op.count) (hj : j + n ≤ Cell.count_)
    (h : ops x a n = cws s j n) :
    ∀ i, i < n → nv (blockEnv x s) (o (a + i)) = nv (blockEnv x s) (c (j + i)) := by
  intro i hi
  have := congrArg (fun l => l.getD i 0) h
  simp only [ops, cws, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some] at this
  rw [nvo x _ (by omega), nvc x _ (by omega), this]

theorem stepOf_block {x : Call} {s : St} (tag : x.w.getD 0 0 = 1) :
    cls.stepOf x s = some ((armOf blockP).run refuse x s) := by
  show (arms.find? fun a => x.w.getD 0 0 == a.1).map (fun a => a.2.run refuse x s) = _
  rw [arms, List.find?_cons, List.find?_cons]
  dsimp only
  have e0 : (x.w.getD 0 0 == (0 : W)) = false := by rw [tag]; decide
  have e1 : (x.w.getD 0 0 == (1 : W)) = true := by rw [tag]; decide
  rw [e0, e1]
  rfl

#assert_std_axioms ops_pt ops_cws_pt stepOf_block

section Complete

variable {P : Params} {D : NecessityState → List W}
  {TR : List Spine.TurnEnvelope → List Spine.EphemeralLink → ChainBlock.Dg50}
  {RG : ChainBlock.Dg50 → ChainBlock.D32} {h : List W → List W}
  {c : Chain} {b : Block} {l' : NecessityState} {s : St} {x : Call}

theorem feeU_eq (tk : TicketWords x b.ticket) (lf : LeafWords P D TR RG x c b l') :
    feeUOf (blockEnv x s) = (if b.ticket.kind.isIdle then 0 else ChainBlock.fee P c b.body) := by
  unfold feeUOf
  rw [nvo x Op.useful, nvo x Op.fee, lf.fee]
  have hk := tk.kind
  cases hkind : b.ticket.kind with
  | idle => rw [hkind] at hk; simp [hk, Kind.isIdle]
  | useful job pay => rw [hkind] at hk; simp [hk.1, Kind.isIdle]

/-- The canonical hint words are the hints the block's checks accept. -/
theorem canonical_of (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (hw : HintWords P c b x) : Canonical (blockEnv x s) := by
  have hreq := required_pos P c enc.anchorTargetPos enc.minPos enc.minLeMax
  have ov : ∀ i, i + 1 < Op.count → opv (blockEnv x s) i =
      (opw x i).toNat + 2 ^ 64 * (opw x (i + 1)).toNat := fun i hi => by
    unfold opv; rw [nvo x i (by omega), nvo x (i + 1) hi]
  have hW : opv (blockEnv x s) Op.hintW = 2 ^ 96 / required P c := by
    rw [ov _ (by decide)]; exact hw.w
  have htw : ChainBlock.targetWork (required P c) = 2 ^ 96 / required P c := by
    have hreqlt : required P c < 2 ^ 64 := by rw [← enc.required]; exact (cw s _).isLt
    unfold ChainBlock.targetWork
    rw [Nat.max_eq_left hreq]
    apply Nat.max_eq_left
    exact (Nat.le_div_iff_mul_le hreq).mpr (by omega)
  have hidle : idleOf (blockEnv x s) = ChainBlock.idleWork P (required P c) := by
    unfold idleOf ChainBlock.idleWork; rw [ov _ (by decide), hw.i, htw]
  have href : refOf (blockEnv x s) = ChainBlock.burnRef P c.burnEma := by
    unfold refOf ChainBlock.burnRef; rw [ema_enc x enc, nvc x _, enc.minBurnRef]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ov _ (by decide), hw.q, nvc x _, enc.halflife]
    unfold dOf bOf aTOf distOf
    rw [nvc x Cell.count, nvc x Cell.anchorTime, nvc x Cell.spacing, nvo x Op.time, enc.count,
      enc.anchorTime, enc.spacing, tk.time]
  · rw [hW, nvc x _, enc.required]
  · rw [ov _ (by decide), hw.i, hW, nvc x _, nvc x _, enc.gammaNum, enc.gammaDen]
  · rw [ov _ (by decide), hw.pb, hidle, href, nvc x _, enc.safetyBps]; rfl
  · rw [ov _ (by decide), hw.em, ema_enc x enc, nvc x _, enc.emaWindow, feeU_eq tk lf]; rfl

theorem bit_one {E : List W} {b : BExp} {p : Prop} [Decidable p]
    (h : b.eval E = boolWord (decide p)) (hp : p) : nv E b ≠ 0 := by
  rw [nv_bit E b _ h]; simp [hp]

/-- **An accepted `blockStep` is an accepted step of the class.** For every state `s` encoding a
chain `c`, every block `b` that `blockStep` with the ports' hashes at `h` accepts at `c`, and
every call `x` whose words are `b`'s ticket, the ledger leaf's true statement, the domain
constants and the canonical hints, meeting the class's hash ports at `h`, with the block's time
below `2^62` and `count + 1` below `2^32` (the ranges the program's words are exact in): the
class's step on `x` accepts, with refusal code `0`.

Who discharges each hypothesis: `enc`, the induction; `tk`, `lf`, `stp`, the ticket's and the
ledger's leaves; `port`, the registration (`Kit.Class.relation_step`); `dom` and `hw`, the host,
which writes the domain constants and fills the hints from `chain_step.hints`. -/
theorem block_complete (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (port : cls.Ported h x s) (dom : Domains x)
    (hw : HintWords P c b x) (tr : b.ticket.time < 2 ^ 62) (hc : c.count + 1 < 2 ^ 32)
    (tag : x.w.getD 0 0 = 1) {c' : Chain}
    (acc : ChainBlock.blockStep P (hashesOf h TR RG D) b c = ⟨c', none⟩) :
    ∃ r, cls.stepOf x s = some r ∧ r.why = 0 := by
  obtain ⟨hEra, hCh, hReg, hTEra, hTime, hPrev, hHt, hTg, hOne, hTx, hWork, -, -⟩ :=
    (ChainBlock.accepts_iff P _ b c c').mp acc
  have tr' : (opw x Op.time).toNat < 2 ^ 62 := by rw [tk.time]; exact tr
  have f := block_facts x enc tr'
  have cn := canonical_of enc tk lf hw
  have rg := range_of x enc tr'
  have hreq := required_pos P c enc.anchorTargetPos enc.minPos enc.minLeMax
  have dC := word_of_nv (by decide) (by unfold domContentW; decide)
    (by rw [nvo x _]; exact dom.content : nv (blockEnv x s) (o Op.domContent) = domContentW)
  have dS := word_of_nv (by decide) (by unfold domSigmaW; decide)
    (by rw [nvo x _]; exact dom.sigma : nv (blockEnv x s) (o Op.domSigma) = domSigmaW)
  have dB := word_of_nv (by decide) (by unfold domBoundW; decide)
    (by rw [nvo x _]; exact dom.bound : nv (blockEnv x s) (o Op.domBound) = domBoundW)
  have htime := hTime
  unfold ChainBlock.timeOk at htime
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at htime
  obtain ⟨⟨hlo, hhi⟩, hmed⟩ := htime
  have g : GuardFacts (blockEnv x s) blockOut := {
    opened := by rw [nvc x _, enc.opened]; decide
    time := by rw [nvo x _]; exact tr'
    count := by rw [nvc x _, enc.count]; omega
    domContent := by rw [nvo x _]; exact dom.content
    domSigma := by rw [nvo x _]; exact dom.sigma
    domBound := by rw [nvo x _]; exact dom.bound
    domTip := by rw [nvo x _]; exact dom.tip
    ledger := ops_cws_pt (by decide) (by decide) (lf.pre.trans enc.ledger.symm)
    eraDesync := by rw [nvc x _, nvo x _, enc.era, lf.era]; exact hEra
    chain := ops_cws_pt (by decide) (by decide) (by rw [tk.chainId, hCh, enc.chainId])
    registry := ops_pt (by decide) (by decide) (by rw [tk.registry, lf.registry]; exact congrArg w4 hReg)
    era := by rw [nvc x _, nvo x _, enc.era, tk.era]; exact hTEra
    timeLo := by rw [nvc x _, nvo x _, enc.tipTime, tk.time]; exact hlo
    timeHi := by rw [timeHi_val enc, nvo x _, tk.time]; exact hhi
    median := by
      rw [len_val enc f, nv_add, nv_shr, nv_lit _ 1 (by decide), len_val enc f, cnt_val enc tk f]
      have hl : c.recent.length ≤ 11 := by rw [enc.recentLen]; omega
      by_cases he : c.recent = []
      · left; simp [he]
      · right
        have hm : ChainBlock.median c.recent < b.ticket.time := by
          rcases hmed with h0 | h1
          · exact absurd (List.isEmpty_iff.mp h0) he
          · exact h1
        rw [ChainMath.median_lt_iff _ _ he] at hm
        rw [Nat.mod_eq_of_lt (by omega)]; exact hm
    parent := ops_cws_pt (by decide) (by decide) (by rw [tk.prev, hPrev, enc.tip])
    height := by rw [nvc x _, nvo x _, enc.count, tk.height]; exact hHt
    target := by rw [nvc x _, nvo x _, enc.required, tk.target]; exact hTg
    onePass := by
      have hk := tk.kind
      unfold ChainBlock.onePass at hOne
      cases hkind : b.ticket.kind with
      | idle => rw [hkind] at hk; left; rw [nvo x _, hk]; rfl
      | useful job pay =>
        rw [hkind] at hOne
        right; rw [nvo x _, tk.eta]; simpa using hOne
    unbound := by
      have hk := tk.kind
      unfold ChainBlock.boundTx at hTx
      cases hkind : b.ticket.kind with
      | idle =>
        rw [hkind] at hk hTx
        left
        refine ⟨by rw [nvo x _, hk]; rfl, ops_pt (by decide) (by decide) ?_⟩
        rw [tk.txRoot, hTx, content_eq lf port dC, w4_of4 _ (ops_length x _ _)]
      | useful job pay =>
        rw [hkind] at hk hTx
        obtain ⟨h1, hjob, hpay⟩ := hk
        right
        refine ⟨by rw [nvo x _, h1]; decide, ops_pt (by decide) (by decide) ?_⟩
        have hprev : ops x Op.prev 4 = w4 c.tip := by rw [tk.prev, hPrev]
        have hht : opw x Op.height = BitVec.ofNat 64 c.count := by
          rw [← hHt, ← tk.height, ofNat_toNat]
        have htg : opw x Op.target = BitVec.ofNat 64 (required P c) := by
          rw [← hTg, ← tk.target, ofNat_toNat]
        rw [tk.txRoot, hTx]
        show w4 ((hashesOf h TR RG D).bindContent
          ((hashesOf h TR RG D).jobSigma c.tip c.count (required P c) job pay b.ticket.coinbase)
          (ChainBlock.contentOf P (hashesOf h TR RG D) c b)) = _
        rw [bound_eq lf port dC dS dB hprev hht htg hjob hpay tk.coinbase,
          w4_of4 _ (ops_length x _ _)]
    okQ := bit_one f.okQ ((quot_iff _ _ _ (by have := rg.exp.hl0; omega)).mpr cn.q)
    okW := bit_one f.okW ((quot_iff (opv (blockEnv x s) Op.hintW) (nv (blockEnv x s) (ChainProg.c Cell.required))
      (2 ^ 96) (by rw [nvc x _, enc.required]; omega)).mpr cn.w)
    okI := bit_one f.okI ((quot_iff _ _ _ (by have := rg.work.gN; omega)).mpr cn.i)
    okPB := bit_one f.okPB ((quot_iff _ _ _ (by
      have : 65536 ≤ refOf (blockEnv x s) := by
        unfold refOf
        have := enc.minBurnRefPos
        rw [nvc x Cell.minBurnRef, enc.minBurnRef]
        exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
      omega)).mpr cn.pb)
    okEM := bit_one f.okEM ((quot_iff _ _ _ (by have := rg.w0; omega)).mpr cn.em)
    work := by
      have hv := work_val enc tk lf f cn
      obtain ⟨w0, w1, hw01⟩ := list_two blockOut.w.work f.workLen
      rw [hw01] at hv ⊢
      rw [nv_bit _ _ _ (eqL_eval _ [w0, w1] [o Op.work, o (Op.work + 1)] rfl)]
      have : valL (blockEnv x s) [w0, w1] = valL (blockEnv x s) [o Op.work, o (Op.work + 1)] := by
        rw [hv, ← hWork, ← lf.work, valL_two, nvo x _, nvo x _]
      simp [this] }
  refine ⟨_, stepOf_block tag, ?_⟩
  have all := guards_of _ _ g
  have hrun : (armOf blockP).run refuse x s = (armOf blockP).ok x s :=
    ChainBlock.gate_of_all _ _ _ all
  rw [hrun]
  exact blockOk_why x s

end Complete

#assert_std_axioms canonical_of block_complete

/-! ## Genesis -/

theorem ev_o_env (x : Call) (s : St) (i : Nat) (hi : i < Op.count) :
    (o i).eval (env x s) = opw x i := by
  show (env x s).getD (8 + i) 0 = _
  have hx := x.len
  have hs := s.len
  unfold env opEnv opw
  rw [getD_app_l _ _ _ (by simp [hx, hs]; unfold nargs; omega),
    getD_app_l _ _ _ (by rw [hx]; unfold nargs; omega)]

theorem nv_o_env (x : Call) (s : St) (i : Nat) (hi : i < Op.count := by decide) :
    nv (env x s) (o i) = (opw x i).toNat := by
  unfold nv; rw [ev_o_env x s i hi]

/-- The parameters an open call's words name. -/
structure ParamWords (x : Call) (P : Params) : Prop where
  chainId : ops x OpenOp.chainId 4 = w4 P.chainId
  spacing : (opw x OpenOp.spacing).toNat = P.spacing
  halflife : (opw x OpenOp.halflife).toNat = P.halflife
  minTarget : (opw x OpenOp.minTarget).toNat = P.minTarget
  maxTarget : (opw x OpenOp.maxTarget).toNat = P.maxTarget
  gammaNum : (opw x OpenOp.gammaNum).toNat = P.gammaNum
  gammaDen : (opw x OpenOp.gammaDen).toNat = P.gammaDen
  emaWindow : (opw x OpenOp.emaWindow).toNat = P.emaWindow
  minBurnRef : (opw x OpenOp.minBurnRef).toNat = P.minBurnRef
  safetyBps : (opw x OpenOp.safetyBps).toNat = P.safetyBps
  genesisEra : (opw x OpenOp.genesisEra).toNat = P.genesisEra
  eraLength : (opw x OpenOp.eraLength).toNat = P.eraLength

/-- The genesis chain an open call names, with the genesis ledger `L0`: the parent hash, no block,
the genesis time as the last time and the anchor, the initial target as the anchor target, no
trailing burn, and the genesis spine tip. -/
def genesis (x : Call) (L0 : NecessityState) : Chain where
  ledger := L0
  tip := of4 (ops x OpenOp.tip 4)
  count := 0
  tipTime := (opw x OpenOp.time).toNat
  recent := []
  anchorTarget := (opw x OpenOp.target).toNat
  anchorTime := (opw x OpenOp.time).toNat
  burnEma := 0
  spineTip := of7 (maskTip (ops x OpenOp.spineTip 7))

theorem open_moved {x : Call} {s : St} (j i : Nat) (hj : j < Cell.count_) (hi : i < Op.count)
    (hf : openList.find? (fun p => p.1 == nargs + j) = some (nargs + j, o i) := by rfl) :
    cw ((armOf openP).ok x s).st j = opw x i := by
  rw [open_cell x s j hj, hf]
  exact ev_o_env x s i hi

theorem open_moved_toNat {x : Call} {s : St} (j i : Nat) (hj : j < Cell.count_ := by decide)
    (hi : i < Op.count := by decide)
    (hf : openList.find? (fun p => p.1 == nargs + j) = some (nargs + j, o i) := by rfl) :
    (cw ((armOf openP).ok x s).st j).toNat = (opw x i).toNat := by
  rw [open_moved j i hj hi hf]

theorem open_lit {x : Call} {s : St} (j n : Nat) (hj : j < Cell.count_ := by decide)
    (hf : openList.find? (fun p => p.1 == nargs + j) = some (nargs + j, .lit n) := by rfl) :
    cw ((armOf openP).ok x s).st j = BitVec.ofNat 64 n := by
  rw [open_cell x s j hj, hf]; rfl

/-- **The state an accepted open writes encodes the genesis chain** its operands name: for every
call tagged `0` whose parameter words are `P` and whose ledger words are the digest and the
cumulative work of a genesis ledger `L0`, an accepted step writes the state words of
`genesis x L0`, in the ranges its guards check. The induction `ChainNext.block_encodes` starts
here. -/
theorem open_encodes {P : Params} {D : NecessityState → List W} {x : Call} {s : St} {r : Res}
    (pw : ParamWords x P) (L0 : NecessityState) (hl : ops x OpenOp.ledger 7 = D L0)
    (hcw : (opw x OpenOp.cumWork).toNat + 2 ^ 64 * (opw x (OpenOp.cumWork + 1)).toNat =
      L0.cumWork.toNat)
    (run : cls.stepOf x s = some r) (tag : x.w.getD 0 0 = 0) (acc : r.why = 0) :
    Encodes P D r.st (genesis x L0) := by
  obtain ⟨-, hr⟩ : x.w.getD 0 0 = 0 ∧ r = (armOf openP).run refuse x s := by
    rcases stepOf_cases run with h | ⟨h1, -⟩
    · exact h
    · rw [tag] at h1; exact absurd h1 (by decide)
  obtain ⟨all, rfl⟩ := accepted hr acc
  have all' : ∀ ch ∈ Kit.checksOf openGs (env x s), ch.1 = true := all
  have d : ∀ i, i < 7 → (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) := lt7
  simp only [Kit.checksOf, openGs, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at all'
  obtain ⟨-, hp⟩ := all'
  simp only [G.all, G.any, List.foldl, val_and, Bool.and_eq_true, val_eq, val_ne, val_ltu, val_le,
    nv_lit_mod, Nat.reduceMod, Nat.reducePow, nv_o_env x s OpenOp.spacing,
    nv_o_env x s OpenOp.halflife, nv_o_env x s OpenOp.minTarget, nv_o_env x s OpenOp.maxTarget,
    nv_o_env x s OpenOp.gammaNum, nv_o_env x s OpenOp.gammaDen, nv_o_env x s OpenOp.emaWindow,
    nv_o_env x s OpenOp.minBurnRef, nv_o_env x s OpenOp.safetyBps, nv_o_env x s OpenOp.genesisEra,
    nv_o_env x s OpenOp.eraLength, nv_o_env x s OpenOp.time, nv_o_env x s OpenOp.target] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hhl0⟩, hhl⟩, hmin0⟩, hminmax⟩, hgam⟩, hgd⟩, hw0⟩, hw⟩, hmr0⟩, hmr⟩,
    hb0⟩, hb⟩, hge⟩, hel⟩, ht⟩, htg⟩ := hp
  rw [pw.spacing] at hsp
  rw [pw.halflife] at hhl0 hhl
  rw [pw.minTarget] at hmin0 hminmax
  rw [pw.maxTarget] at hminmax
  rw [pw.gammaNum, pw.gammaDen] at hgam
  rw [pw.gammaDen] at hgd
  rw [pw.emaWindow] at hw0 hw
  rw [pw.minBurnRef] at hmr0 hmr
  rw [pw.safetyBps] at hb0 hb
  rw [pw.genesisEra] at hge
  rw [pw.eraLength] at hel
  exact {
    opened := open_lit Cell.opened 1
    chainId := by
      rw [← pw.chainId]
      unfold cws ops
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rcases lt4 k hk with rfl | rfl | rfl | rfl <;> exact open_moved _ _ (by decide) (by decide)
    spacing := by rw [open_moved_toNat Cell.spacing OpenOp.spacing]; exact pw.spacing
    halflife := by rw [open_moved_toNat Cell.halflife OpenOp.halflife]; exact pw.halflife
    minTarget := by rw [open_moved_toNat Cell.minTarget OpenOp.minTarget]; exact pw.minTarget
    maxTarget := by rw [open_moved_toNat Cell.maxTarget OpenOp.maxTarget]; exact pw.maxTarget
    gammaNum := by rw [open_moved_toNat Cell.gammaNum OpenOp.gammaNum]; exact pw.gammaNum
    gammaDen := by rw [open_moved_toNat Cell.gammaDen OpenOp.gammaDen]; exact pw.gammaDen
    emaWindow := by rw [open_moved_toNat Cell.emaWindow OpenOp.emaWindow]; exact pw.emaWindow
    minBurnRef := by rw [open_moved_toNat Cell.minBurnRef OpenOp.minBurnRef]; exact pw.minBurnRef
    safetyBps := by rw [open_moved_toNat Cell.safetyBps OpenOp.safetyBps]; exact pw.safetyBps
    genesisEra := by rw [open_moved_toNat Cell.genesisEra OpenOp.genesisEra]; exact pw.genesisEra
    eraLength := by rw [open_moved_toNat Cell.eraLength OpenOp.eraLength]; exact pw.eraLength
    spacingLt := hsp
    halflifePos := by omega
    halflifeLt := hhl
    minPos := by omega
    minLeMax := hminmax
    gammaLt := hgam
    gammaDenLt := hgd
    windowPos := by omega
    windowLt := hw
    minBurnRefPos := by omega
    minBurnRefLt := hmr
    safetyPos := by omega
    safetyLe := hb
    genesisEraLt := hge
    eraLengthPos := by omega
    ledger := by
      show _ = D L0
      rw [← hl]
      unfold cws ops
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rcases lt7 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact open_moved _ _ (by decide) (by decide)
    tip := by
      show _ = w4 (of4 (ops x OpenOp.tip 4))
      rw [w4_of4 _ (ops_length x _ _)]
      unfold cws ops
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rcases lt4 k hk with rfl | rfl | rfl | rfl <;> exact open_moved _ _ (by decide) (by decide)
    count := by rw [open_lit Cell.count 0]; rfl
    countLt := by show 0 < 2 ^ 32; decide
    tipTime := open_moved_toNat Cell.tipTime OpenOp.time
    tipTimeLt := by show (opw x OpenOp.time).toNat < 2 ^ 62; omega
    recentLen := rfl
    recent := by
      intro i hi
      show _ = ([] : List Nat).getD i 0
      have hf : openList.find? (fun p => p.1 == nargs + (Cell.recent + i)) =
          some (nargs + (Cell.recent + i), .lit 0) := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> rfl
      rw [open_lit (Cell.recent + i) 0 (by unfold Cell.recent Cell.count_; omega) hf]; rfl
    anchorTarget := open_moved_toNat Cell.anchorTarget OpenOp.target
    anchorTargetPos := by show 1 ≤ (opw x OpenOp.target).toNat; omega
    anchorTime := open_moved_toNat Cell.anchorTime OpenOp.time
    anchorTimeLt := by show (opw x OpenOp.time).toNat < 2 ^ 62; omega
    burnEma := by rw [open_lit Cell.burnEma 0, open_lit (Cell.burnEma + 1) 0]; rfl
    burnEmaLt := by show 0 < 2 ^ 80; decide
    cumWork := by
      rw [open_moved_toNat Cell.cumWork OpenOp.cumWork,
        open_moved_toNat (Cell.cumWork + 1) (OpenOp.cumWork + 1)]
      exact hcw
    era := by
      rw [open_moved_toNat Cell.era OpenOp.genesisEra, pw.genesisEra]
      show _ = P.genesisEra + 0 / P.eraLength
      simp
    eraPos := by rw [open_lit Cell.eraPos 0]; simp [genesis]
    required := by
      rw [open_moved_toNat Cell.required OpenOp.target]
      show _ = required P (genesis x L0)
      rfl
    spineTip := by
      show _ = w7 (of7 (maskTip (ops x OpenOp.spineTip 7)))
      rw [w7_of7 _ (ops_length x _ _)]
      unfold cws maskTip ops
      rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
      simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append]
      rw [open_moved (Cell.spineTip + 0) (OpenOp.spineTip + 0) (by decide) (by decide),
        open_moved (Cell.spineTip + 1) (OpenOp.spineTip + 1) (by decide) (by decide),
        open_moved (Cell.spineTip + 2) (OpenOp.spineTip + 2) (by decide) (by decide),
        open_moved (Cell.spineTip + 3) (OpenOp.spineTip + 3) (by decide) (by decide),
        open_moved (Cell.spineTip + 4) (OpenOp.spineTip + 4) (by decide) (by decide),
        open_moved (Cell.spineTip + 5) (OpenOp.spineTip + 5) (by decide) (by decide),
        open_cell x s (Cell.spineTip + 6) (by decide), (rfl : openList.find?
          (fun p => p.1 == nargs + (Cell.spineTip + 6)) =
            some (cs (Cell.spineTip + 6), .and (o (OpenOp.spineTip + 6)) (.lit 65535)))]
      show _ :: _ :: _ :: _ :: _ :: _ :: (BExp.eval (env x s) (.and (o (OpenOp.spineTip + 6))
        (.lit 65535))) :: [] = _
      rw [ev_and, ev_o_env x s _ (by decide)]
      rfl }

#assert_std_axioms open_encodes

end PanZk.Layerless.ChainProg
