import PanZk.Layerless.ChainAccept

/-!
# `PanZk.Layerless.ChainSound` — an accepted block step is an accepted `ChainBlock.blockStep`

`block_accepts`: for every state `s` that encodes a chain `c`, every block `b`, and every call `x`
whose words are `b`'s ticket and the ledger leaf's true statement of `c`'s ledger and `b`'s body
(`spineStep` takes the ledger to `l'`), and that meets the class's hash ports at the image `h`: if
the class's step on `x` accepts (refusal code `0`), then `ChainBlock.blockStep` with the hashes
the ports compute at `h` accepts `b` at `c`.

Who discharges each hypothesis: `Encodes` is the induction (`open_encodes` at genesis,
`ChainNext.block_encodes` after each block); `TicketWords` is what the ticket's leaf proof
(`TicketHolds`) publishes; `LeafWords` and `spineStep … = some l'` are the ledger leaf's
statement; `Ported` is `Kit.Class.relation_step` of a registration of `cls` at `h`.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords
open PanZk.Layerless.ChainBlock (Chain Params Ticket Block Kind eraOf required)
open PanZk.Layerless.Spine (NecessityState)
open PanZk.Pancake (boolWord)

set_option autoImplicit false

/-! ## Words and numbers -/

theorem word_eq {a b : W} (h : a.toNat = b.toNat) : a = b := BitVec.eq_of_toNat_eq h

theorem ops_eq_cws (x : Call) (s : St) (a j n : Nat) (ha : a + n ≤ Op.count)
    (hj : j + n ≤ Cell.count_)
    (h : ∀ i, i < n → nv (blockEnv x s) (o (a + i)) = nv (blockEnv x s) (c (j + i))) :
    ops x a n = cws s j n := by
  unfold ops cws
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have := h i hi
  rw [nv_o x s _ (by omega), nv_c x s _ (by omega)] at this
  exact word_eq this

theorem ops_eq_ops (x : Call) (s : St) (a a' n : Nat) (ha : a + n ≤ Op.count)
    (ha' : a' + n ≤ Op.count)
    (h : ∀ i, i < n → nv (blockEnv x s) (o (a + i)) = nv (blockEnv x s) (o (a' + i))) :
    ops x a n = ops x a' n := by
  unfold ops
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have := h i hi
  rw [nv_o x s _ (by omega), nv_o x s _ (by omega)] at this
  exact word_eq this

theorem ops_length (x : Call) (a n : Nat) : (ops x a n).length = n := by simp [ops]

theorem w4_length (d : ChainBlock.D32) : (w4 d).length = 4 := wordsOf_length 4 _

theorem ofNat_toNat (w : W) : BitVec.ofNat 64 w.toNat = w := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The required target is at least `1`. -/
theorem required_pos (P : Params) (c : Chain) (h0 : 1 ≤ c.anchorTarget) (h1 : 1 ≤ P.minTarget)
    (h2 : P.minTarget ≤ P.maxTarget) : 1 ≤ required P c := by
  unfold required
  split
  · exact h0
  · exact Nat.le_trans h1 (ChainBlock.asertScale_mem _ _ _ _ _ h2).1

/-- The recent times below `t`, counted over the eleven slots, are the chain's. -/
theorem countP_range (t : Nat) : ∀ (L : List Nat) (k : Nat), L.length ≤ k →
    (List.range k).countP (fun i => decide (i < L.length ∧ L.getD i 0 < t)) =
      L.countP (fun v => decide (v < t))
  | [], k, _ => by
    rw [List.countP_eq_zero.mpr]; · rfl
    intro i _; simp
  | a :: L, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
    have ih := countP_range t L k (by simp at hk; omega)
    have e : ((fun i => decide (i < (a :: L).length ∧ (a :: L).getD i 0 < t)) ∘ Nat.succ) =
        fun i => decide (i < L.length ∧ L.getD i 0 < t) := by
      funext i; simp
    rw [e, ih]
    simp

#assert_std_axioms ops_eq_cws ops_eq_ops required_pos countP_range

/-! ## The checks -/

section Accept

variable {P : Params} {D : NecessityState → List W}
  {TR : List Spine.TurnEnvelope → List Spine.EphemeralLink → ChainBlock.Dg50}
  {RG : ChainBlock.Dg50 → ChainBlock.D32} {h : List W → List W}
  {c : Chain} {b : Block} {l' : NecessityState} {s : St} {x : Call}

theorem timeHi_val (enc : Encodes P D s c) :
    nv (blockEnv x s) (.add (ChainProg.c Cell.tipTime) (mulN 3 (.lit 6) (ChainProg.c Cell.spacing))) =
      c.tipTime + 6 * P.spacing := by
  have hS := enc.spacingLt
  have e6 : nv (blockEnv x s) (mulN 3 (.lit 6) (ChainProg.c Cell.spacing)) = 6 * P.spacing := by
    rw [nv_mulN _ 3 _ _ (by rw [nv_lit _ 6 (by decide)]; decide)
      (by rw [nv_lit _ 6 (by decide), nvc x _, enc.spacing]; omega), nv_lit _ 6 (by decide),
      nvc x _, enc.spacing]
  have htt := enc.tipTimeLt
  rw [nv_add, e6, nvc x _, enc.tipTime, Nat.mod_eq_of_lt (by omega)]

theorem len_val (enc : Encodes P D s c) (f : BlockFacts (blockEnv x s) blockOut) :
    nv (blockEnv x s) blockOut.len = c.recent.length := by
  rw [f.len, nvc x _, enc.count, enc.recentLen]

theorem cnt_val (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (f : BlockFacts (blockEnv x s) blockOut) :
    nv (blockEnv x s) blockOut.cnt = c.recent.countP (fun v => decide (v < b.ticket.time)) := by
  rw [f.cnt, cntOf]
  have e : ∀ i ∈ List.range 11, (decide (i < nv (blockEnv x s) (ChainProg.c Cell.count) ∧
      nv (blockEnv x s) (ChainProg.c (Cell.recent + i)) < nv (blockEnv x s) (o Op.time))) =
      decide (i < c.recent.length ∧ c.recent.getD i 0 < b.ticket.time) := by
    intro i hi
    rw [List.mem_range] at hi
    rw [nvc x _, nvc x (Cell.recent + i) (by unfold Cell.recent Cell.count_; omega), nvo x _,
      enc.count, enc.recent i hi, tk.time, enc.recentLen]
    exact decide_iff ⟨fun ⟨a, b⟩ => ⟨by omega, b⟩, fun ⟨a, b⟩ => ⟨by omega, b⟩⟩
  rw [List.countP_congr (fun i hi => by rw [e i hi])]
  exact countP_range _ _ _ (by rw [enc.recentLen]; omega)

/-- The guards' and the bound words' conditions, as the chain's numbers. -/
theorem time_ok (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (g : GuardFacts (blockEnv x s) blockOut) (f : BlockFacts (blockEnv x s) blockOut) :
    ChainBlock.timeOk P c b.ticket.time = true := by
  have hlo := g.timeLo
  have hhi := g.timeHi
  have hm := g.median
  rw [nvc x _, nvo x _, enc.tipTime, tk.time] at hlo
  rw [timeHi_val enc, nvo x _, tk.time] at hhi
  rw [len_val enc f, nv_add, nv_shr, nv_lit _ 1 (by decide), len_val enc f, cnt_val enc tk f] at hm
  unfold ChainBlock.timeOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  by_cases he : c.recent = []
  · left; simp [he]
  · right
    rw [ChainMath.median_lt_iff _ _ he]
    have hl : c.recent.length ≤ 11 := by rw [enc.recentLen]; omega
    rcases hm with h0 | h1
    · exact absurd (List.length_eq_zero_iff.mp h0) he
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1

/-- The block's work is the governed work of `c`, from the canonical hints. -/
theorem work_val (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (f : BlockFacts (blockEnv x s) blockOut)
    (cn : Canonical (blockEnv x s)) :
    valL (blockEnv x s) blockOut.w.work = ChainBlock.work P c b := by
  have hreq := required_pos P c enc.anchorTargetPos enc.minPos enc.minLeMax
  have hreqlt : required P c < 2 ^ 64 := by rw [← enc.required]; exact (cw s _).isLt
  have hw := cn.w
  rw [nvc x _, enc.required] at hw
  have htw : ChainBlock.targetWork (required P c) = 2 ^ 96 / required P c := by
    unfold ChainBlock.targetWork
    rw [Nat.max_eq_left hreq]
    apply Nat.max_eq_left
    exact (Nat.le_div_iff_mul_le hreq).mpr (by omega)
  have hi := cn.i
  rw [nvc x _, nvc x _, enc.gammaNum, enc.gammaDen, hw] at hi
  have hidle : idleOf (blockEnv x s) = ChainBlock.idleWork P (required P c) := by
    unfold idleOf ChainBlock.idleWork; rw [hi, htw]
  have hpb := cn.pb
  have href : refOf (blockEnv x s) = ChainBlock.burnRef P c.burnEma := by
    unfold refOf ChainBlock.burnRef; rw [ema_enc x enc, nvc x _, enc.minBurnRef]
  rw [hidle, href, nvc x _, enc.safetyBps] at hpb
  have hle : idleOf (blockEnv x s) ≤ opv (blockEnv x s) Op.hintW := by
    rw [hidle, hw, ← htw]
    unfold ChainBlock.idleWork
    have h1 : ChainBlock.targetWork (required P c) * P.gammaNum / P.gammaDen ≤
        ChainBlock.targetWork (required P c) := by
      apply Nat.div_le_of_le_mul
      have := enc.gammaLt
      rw [Nat.mul_comm P.gammaDen]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 ≤ ChainBlock.targetWork (required P c) := Nat.le_max_right _ _
    omega
  rw [f.work hle, hidle, hw]
  unfold ChainBlock.work ChainBlock.blockWork ChainBlock.perBurn
  rw [htw, ← hpb, nvo x Op.fee, lf.fee, nvo x Op.useful]
  have hk := tk.kind
  cases hkind : b.ticket.kind with
  | idle =>
    rw [hkind] at hk
    simp [hk, Kind.isIdle]
  | useful job pay =>
    rw [hkind] at hk
    simp [hk.1, Kind.isIdle]


/-- The block's work is the governed work of `c`, from the canonical hints. -/
theorem work_ok (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l')
    (g : GuardFacts (blockEnv x s) blockOut) (f : BlockFacts (blockEnv x s) blockOut)
    (cn : Canonical (blockEnv x s)) :
    b.body.work = ChainBlock.work P c b := by
  have hv := work_val enc tk lf f cn
  have hg := g.work
  obtain ⟨w0, w1, hw01⟩ := list_two blockOut.w.work f.workLen
  rw [hw01] at hg hv
  rw [nv_bit _ _ _ (eqL_eval _ [w0, w1] [o Op.work, o (Op.work + 1)] rfl)] at hg
  rw [← hv, ← lf.work, ← nvo x _, ← nvo x _, ← valL_two]
  by_cases hne : valL (blockEnv x s) [w0, w1] = valL (blockEnv x s) [o Op.work, o (Op.work + 1)]
  · exact hne.symm
  · simp [hne] at hg

/-- A word whose number is a constant below `2 ^ 64` is that constant's word. -/
theorem word_of_nv {x : Call} {s : St} {i : Nat} (hi : i < Op.count) {n : Nat} (hn : n < 2 ^ 64)
    (h : nv (blockEnv x s) (o i) = n) : opw x i = BitVec.ofNat 64 n := by
  rw [nvo x i hi] at h
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem take4_len {l : List W} {k : List W} (h : k = l.take 4) (hk : k.length = 4) :
    (l.take 4).length = 4 := by rw [← h]; exact hk

/-- The content commitment of the block is the content port's words. -/
theorem content_eq (lf : LeafWords P D TR RG x c b l') (port : cls.Ported h x s)
    (dC : opw x Op.domContent = BitVec.ofNat 64 domContentW) :
    ChainBlock.contentOf P (hashesOf h TR RG D) c b = of4 (ops x Op.content 4) := by
  have hfee : opw x Op.fee = BitVec.ofNat 64 (ChainBlock.fee P c b.body) := by
    rw [← lf.fee, ofNat_toNat]
  have pc := port_content port
  rw [dC, lf.turns, lf.nft, hfee] at pc
  unfold ChainBlock.contentOf; rw [pc]; rfl

/-- The bound content of a useful block is the bound port's words, when the template's words are
the chain's tip, count and required target. -/
theorem bound_eq (lf : LeafWords P D TR RG x c b l') (port : cls.Ported h x s)
    (dC : opw x Op.domContent = BitVec.ofNat 64 domContentW)
    (dS : opw x Op.domSigma = BitVec.ofNat 64 domSigmaW)
    (dB : opw x Op.domBound = BitVec.ofNat 64 domBoundW)
    (hprev : ops x Op.prev 4 = w4 c.tip) (hht : opw x Op.height = BitVec.ofNat 64 c.count)
    (htg : opw x Op.target = BitVec.ofNat 64 (required P c)) {job : Nat} {pay : ChainBlock.D32}
    (hjob : (opw x Op.jobId).toNat = job) (hpay : ops x Op.payload 4 = w4 pay)
    (hcb : ops x Op.coinbase 4 = w4 b.ticket.coinbase) :
    (hashesOf h TR RG D).bindContent
      ((hashesOf h TR RG D).jobSigma c.tip c.count (required P c) job pay b.ticket.coinbase)
      (ChainBlock.contentOf P (hashesOf h TR RG D) c b) = of4 (ops x Op.bound 4) := by
  have hjb : opw x Op.jobId = BitVec.ofNat 64 job := by rw [← hjob, ofNat_toNat]
  have ps := port_sigma port
  rw [dS, hprev, hht, htg, hjb, hpay, hcb] at ps
  have pb := port_bound port
  rw [dB] at pb
  have hσ : w4 ((hashesOf h TR RG D).jobSigma c.tip c.count (required P c) job pay
      b.ticket.coinbase) = ops x Op.sigma 4 := by
    show w4 (of4 _) = _
    rw [w4_of4 _ (take4_len ps (ops_length x _ _)), ps]
  have hct : w4 (ChainBlock.contentOf P (hashesOf h TR RG D) c b) = ops x Op.content 4 := by
    rw [content_eq lf port dC, w4_of4 _ (ops_length x _ _)]
  show of4 ((h ([BitVec.ofNat 64 domBoundW] ++ w4 _ ++ w4 _)).take 4) = of4 (ops x Op.bound 4)
  rw [hσ, hct, pb]

/-- **The template's transaction root binds the block's content**, through the job's sigma for a
useful ticket, with the hashes the ports compute. -/
theorem txRoot_ok (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (port : cls.Ported h x s)
    (g : GuardFacts (blockEnv x s) blockOut) :
    b.ticket.txRoot = ChainBlock.boundTx P (hashesOf h TR RG D) c b := by
  have dC := word_of_nv (by decide) (by unfold domContentW; decide) g.domContent
  have dS := word_of_nv (by decide) (by unfold domSigmaW; decide) g.domSigma
  have dB := word_of_nv (by decide) (by unfold domBoundW; decide) g.domBound
  have hk := tk.kind
  have hu := g.unbound
  have htx : b.ticket.txRoot = of4 (ops x Op.txRoot 4) := by rw [tk.txRoot, of4_w4]
  unfold ChainBlock.boundTx
  cases hkind : b.ticket.kind with
  | idle =>
    rw [hkind] at hk
    have hu0 : nv (blockEnv x s) (o Op.useful) = 0 := by rw [nvo x _, hk]; rfl
    rcases hu with ⟨-, ht⟩ | ⟨hne, -⟩
    · rw [htx, ops_eq_ops x s _ _ 4 (by decide) (by decide) ht, content_eq lf port dC]
    · exact absurd hu0 hne
  | useful job pay =>
    rw [hkind] at hk
    obtain ⟨h1, hjob, hpay⟩ := hk
    have hu1 : nv (blockEnv x s) (o Op.useful) ≠ 0 := by rw [nvo x _, h1]; decide
    rcases hu with ⟨h0, -⟩ | ⟨-, ht⟩
    · exact absurd h0 hu1
    rw [htx, ops_eq_ops x s _ _ 4 (by decide) (by decide) ht]
    have hprev : ops x Op.prev 4 = w4 c.tip := by
      rw [ops_eq_cws x s _ _ 4 (by decide) (by decide) g.parent, enc.tip]
    have hht : opw x Op.height = BitVec.ofNat 64 c.count := by
      have := g.height
      rw [nvc x _, enc.count] at this
      exact word_of_nv (by decide) (by have := enc.countLt; omega) this
    have htg : opw x Op.target = BitVec.ofNat 64 (required P c) := by
      have := g.target
      rw [nvc x _, enc.required] at this
      exact word_of_nv (by decide) (by rw [← enc.required]; exact (cw s _).isLt) this
    exact (bound_eq lf port dC dS dB hprev hht htg hjob hpay tk.coinbase).symm

/-- **An accepted block step is an accepted `blockStep`.** For every state `s` encoding a chain
`c`, every block `b` and every call `x` whose words are `b`'s ticket and the ledger leaf's true
statement of `c`'s ledger and `b`'s body (`spineStep` takes the ledger to `l'`) and that meets the
class's hash ports at `h`: if the class's step on `x` (tag `1`) accepts with refusal code `0`, then
`ChainBlock.blockStep` with the hashes the ports compute at `h` (`hashesOf`) accepts `b` at `c`
with `advance` after.

Who discharges each hypothesis: `enc`, the induction (`open_encodes`, then `block_encodes` after
each block); `tk`, the ticket's leaf (`TicketHolds` publishes these words); `lf` and `stp`, the
ledger leaf's statement; `port`, `Kit.Class.relation_step` of a registration of `cls` at `h`. -/
theorem block_accepts (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (stp : Spine.spineStep P.spine c.ledger b.body = some l')
    (port : cls.Ported h x s) {r : Res} (run : cls.stepOf x s = some r)
    (tag : x.w.getD 0 0 = 1) (acc : r.why = 0) :
    ChainBlock.blockStep P (hashesOf h TR RG D) b c =
      ⟨ChainBlock.advance P (hashesOf h TR RG D) b c, none⟩ := by
  obtain ⟨g, -⟩ := block_checks run tag acc
  have tr : (opw x Op.time).toNat < 2 ^ 62 := by have := g.time; rwa [nvo x _] at this
  have f := block_facts x enc tr
  have rg := range_of x enc tr
  have hreq := required_pos P c enc.anchorTargetPos enc.minPos enc.minLeMax
  have cn := hints_canonical rg f g (by rw [nvc x _, enc.required]; exact hreq)
    (by rw [nvc x _, enc.minBurnRef]; exact enc.minBurnRefPos)
  rw [ChainBlock.accepts_iff]
  refine ⟨?_, ?_, ?_, ?_, time_ok enc tk g f, ?_, ?_, ?_, ?_, txRoot_ok enc tk lf port g,
    work_ok enc tk lf g f cn, by rw [stp]; rfl, rfl⟩
  · have := g.eraDesync
    rw [nvc x _, nvo x _, enc.era, lf.era] at this
    exact this
  · apply w4_inj
    rw [← tk.chainId, ← enc.chainId]
    exact ops_eq_cws x s _ _ 4 (by decide) (by decide) g.chain
  · show b.ticket.registry = RG c.ledger.weightRegistryRoot
    apply w4_inj
    rw [← tk.registry, ← lf.registry]
    exact ops_eq_ops x s _ _ 4 (by decide) (by decide) g.registry
  · have := g.era
    rw [nvc x _, nvo x _, enc.era, tk.era] at this
    exact this
  · apply w4_inj
    rw [← tk.prev, ← enc.tip]
    exact ops_eq_cws x s _ _ 4 (by decide) (by decide) g.parent
  · have := g.height
    rw [nvc x _, nvo x _, enc.count, tk.height] at this
    exact this
  · have := g.target
    rw [nvc x _, nvo x _, enc.required, tk.target] at this
    exact this
  · have hk := tk.kind
    have ho := g.onePass
    unfold ChainBlock.onePass
    cases hkind : b.ticket.kind with
    | idle => rfl
    | useful job pay =>
      rw [hkind] at hk
      rcases ho with h0 | h0
      · rw [nvo x _, hk.1] at h0; exact absurd h0 (by decide)
      · rw [nvo x _, tk.eta] at h0; simp [h0]

end Accept

#assert_std_axioms time_ok work_val work_ok content_eq bound_eq txRoot_ok block_accepts

end PanZk.Layerless.ChainProg
