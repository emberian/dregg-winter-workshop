import PanZk.Layerless.ChainSound

/-!
# `PanZk.Layerless.ChainNext` — the state an accepted block writes encodes `advance`

`block_encodes`: under the hypotheses of `ChainSound.block_accepts`, the state words the class's
step writes encode `ChainBlock.advance` of the chain: the ledger leaf's post digest, the block's
hash and time, the count, the recent times moved down, the anchor time, the trailing burn of hint
`EM` (`emaStep`), the cumulative work (`spineStep_cumWork`), the era kept incrementally
(`succ_div_mod`), the next required target (`ChainMath.asert_pos`, `asert_neg`) and the spine tip
the tip port states (`w7_of7`).
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords
open PanZk.Layerless.ChainBlock (Chain Params Ticket Block Kind eraOf required)
open PanZk.Layerless.Spine (NecessityState)
open PanZk.Pancake (boolWord)

set_option autoImplicit false

theorem succ_div_mod (n L : Nat) (hL : 0 < L) :
    (n + 1) / L = n / L + (if n % L + 1 = L then 1 else 0) ∧
    (n + 1) % L = (if n % L + 1 = L then 0 else n % L + 1) := by
  have h1 := Nat.div_add_mod n L
  have h2 := Nat.mod_lt n hL
  have hq : (n + 1) / L = n / L + (if n % L + 1 = L then 1 else 0) := by
    symm
    apply (quot_iff _ _ _ hL).mp
    generalize n / L = q at h1
    generalize n % L = r at h1 h2
    rw [Nat.add_mul, Nat.mul_comm q L]
    split <;> omega
  refine ⟨hq, ?_⟩
  have h3 := Nat.div_add_mod (n + 1) L
  rw [hq] at h3
  generalize n / L = q at h1 h3
  generalize n % L = r at h1 h2 h3 ⊢
  rw [Nat.mul_add, Nat.mul_comm L q] at h3
  rw [Nat.mul_comm L q] at h1
  split at h3 <;> split <;> omega

theorem cell_some {x : Call} {s : St} {j : Nat} (hj : j < Cell.count_) {k : Nat} {e : BExp}
    (hf : (blockList blockOut).find? (fun p => p.1 == nargs + j) = some (k, e)) :
    cw ((armOf blockP).ok x s).st j = e.eval (blockEnv x s) := by
  rw [block_cell x s j hj, hf]

theorem cell_none {x : Call} {s : St} {j : Nat} (hj : j < Cell.count_)
    (hf : (blockList blockOut).find? (fun p => p.1 == nargs + j) = none) :
    cw ((armOf blockP).ok x s).st j = cw s j := by
  rw [block_cell x s j hj, hf]

/-- The cells the block leaves alone. -/
theorem kept {x : Call} {s : St} (j : Nat) (hj : j < Cell.count_)
    (hn : (blockList blockOut).find? (fun p => p.1 == nargs + j) = none := by rfl) :
    cw ((armOf blockP).ok x s).st j = cw s j := cell_none hj hn

theorem kept_toNat {x : Call} {s : St} (j : Nat) (hj : j < Cell.count_)
    (hn : (blockList blockOut).find? (fun p => p.1 == nargs + j) = none := by rfl) :
    (cw ((armOf blockP).ok x s).st j).toNat = (cw s j).toNat := by rw [kept j hj hn]

/-- A cell the block copies an operand into. -/
theorem moved {x : Call} {s : St} (j i : Nat) (hj : j < Cell.count_) (hi : i < Op.count)
    (hf : (blockList blockOut).find? (fun p => p.1 == nargs + j) = some (nargs + j, o i) := by rfl) :
    cw ((armOf blockP).ok x s).st j = opw x i := by
  rw [cell_some hj hf, ev_o x s i hi]

/-- **The next target the block's words compute is ASERT's**, for the drift of the next state. -/
theorem next_target (t aT S n HL base lo hi : Nat) (hHL : 0 < HL) :
    ChainMath.tgtN (decide (aT + S * n ≤ t))
      ((if aT + S * n ≤ t then t - (aT + S * n) else aT + S * n - t) * 65536 / HL +
        (if ¬ aT + S * n ≤ t ∧
            (if aT + S * n ≤ t then t - (aT + S * n) else aT + S * n - t) * 65536 % HL ≠ 0
          then 1 else 0)) base lo hi =
      ChainBlock.asertScale base ((t : Int) - (aT : Int) - ((S * n : Nat) : Int)) HL lo hi := by
  generalize hX : S * n = X
  by_cases hb : aT + X ≤ t
  · simp only [hb, decide_true, ↓reduceIte, not_true_eq_false, false_and, Nat.add_zero]
    rw [ChainMath.asert_pos _ _ _ _ _ hHL]
    congr 1
    omega
  · simp only [hb, decide_false, ↓reduceIte, not_false_eq_true, true_and]
    have := ChainMath.asert_neg (aT + X - t) HL base lo hi hHL (by omega)
    have e : (if (aT + X - t) * 65536 % HL ≠ 0 then 1 else 0) =
        (if (aT + X - t) * 65536 % HL = 0 then 0 else 1) := by
      by_cases hm : (aT + X - t) * 65536 % HL = 0 <;> simp [hm]
    rw [e, this]
    congr 1
    omega

section Next

variable {P : Params} {D : NecessityState → List W}
  {TR : List Spine.TurnEnvelope → List Spine.EphemeralLink → ChainBlock.Dg50}
  {RG : ChainBlock.Dg50 → ChainBlock.D32} {h : List W → List W}
  {c : Chain} {b : Block} {l' : NecessityState} {s : St} {x : Call}

theorem cws_moved (j i n : Nat) (hj : j + n ≤ Cell.count_) (hi : i + n ≤ Op.count)
    (hf : ∀ k, k < n → (blockList blockOut).find? (fun p => p.1 == nargs + (j + k)) =
      some (nargs + (j + k), o (i + k))) :
    cws ((armOf blockP).ok x s).st j n = ops x i n := by
  unfold cws ops
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact moved (j + k) (i + k) (by omega) (by omega) (hf k hk)

theorem cws_kept (j n : Nat) (hj : j + n ≤ Cell.count_)
    (hf : ∀ k, k < n → (blockList blockOut).find? (fun p => p.1 == nargs + (j + k)) = none) :
    cws ((armOf blockP).ok x s).st j n = cws s j n := by
  unfold cws
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact kept (j + k) (by omega) (hf k hk)

/-- Cases of a bound below a small number. -/
theorem lt7 (k : Nat) (h : k < 7) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  omega

theorem lt4 (k : Nat) (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-- **The state an accepted block writes encodes `advance`.** Under the hypotheses of
`block_accepts`, the state words of the class's step encode `ChainBlock.advance` of the chain
with the hashes the ports compute at `h`. -/
theorem block_encodes (enc : Encodes P D s c) (tk : TicketWords x b.ticket)
    (lf : LeafWords P D TR RG x c b l') (stp : Spine.spineStep P.spine c.ledger b.body = some l')
    (port : cls.Ported h x s) {r : Res} (run : cls.stepOf x s = some r)
    (tag : x.w.getD 0 0 = 1) (acc : r.why = 0) :
    Encodes P D r.st (ChainBlock.advance P (hashesOf h TR RG D) b c) := by
  obtain ⟨g, rfl⟩ := block_checks run tag acc
  have tr : (opw x Op.time).toNat < 2 ^ 62 := by have := g.time; rwa [nvo x _] at this
  have f := block_facts x enc tr
  have rg := range_of x enc tr
  have hreq := required_pos P c enc.anchorTargetPos enc.minPos enc.minLeMax
  have cn := hints_canonical rg f g (by rw [nvc x _, enc.required]; exact hreq)
    (by rw [nvc x _, enc.minBurnRef]; exact enc.minBurnRefPos)
  have hcount := g.count
  rw [nvc x _, enc.count] at hcount
  simp only [ChainBlock.advance, stp]
  exact {
    opened := by rw [kept Cell.opened (by decide)]; exact enc.opened
    chainId := by
      rw [cws_kept Cell.chainId 4 (by decide) fun k hk => by rcases lt4 k hk with rfl | rfl | rfl | rfl <;> rfl]
      exact enc.chainId
    spacing := by rw [kept_toNat Cell.spacing (by decide)]; exact enc.spacing
    halflife := by rw [kept_toNat Cell.halflife (by decide)]; exact enc.halflife
    minTarget := by rw [kept_toNat Cell.minTarget (by decide)]; exact enc.minTarget
    maxTarget := by rw [kept_toNat Cell.maxTarget (by decide)]; exact enc.maxTarget
    gammaNum := by rw [kept_toNat Cell.gammaNum (by decide)]; exact enc.gammaNum
    gammaDen := by rw [kept_toNat Cell.gammaDen (by decide)]; exact enc.gammaDen
    emaWindow := by rw [kept_toNat Cell.emaWindow (by decide)]; exact enc.emaWindow
    minBurnRef := by rw [kept_toNat Cell.minBurnRef (by decide)]; exact enc.minBurnRef
    safetyBps := by rw [kept_toNat Cell.safetyBps (by decide)]; exact enc.safetyBps
    genesisEra := by rw [kept_toNat Cell.genesisEra (by decide)]; exact enc.genesisEra
    eraLength := by rw [kept_toNat Cell.eraLength (by decide)]; exact enc.eraLength
    spacingLt := enc.spacingLt
    halflifePos := enc.halflifePos
    halflifeLt := enc.halflifeLt
    minPos := enc.minPos
    minLeMax := enc.minLeMax
    gammaLt := enc.gammaLt
    gammaDenLt := enc.gammaDenLt
    windowPos := enc.windowPos
    windowLt := enc.windowLt
    minBurnRefPos := enc.minBurnRefPos
    minBurnRefLt := enc.minBurnRefLt
    safetyPos := enc.safetyPos
    safetyLe := enc.safetyLe
    genesisEraLt := enc.genesisEraLt
    eraLengthPos := enc.eraLengthPos
    ledger := by
      rw [cws_moved Cell.ledger Op.ledgerPost 7 (by decide) (by decide) fun k hk => by
        rcases lt7 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]
      exact lf.post
    tip := by
      rw [cws_moved Cell.tip Op.hash 4 (by decide) (by decide) fun k hk => by
        rcases lt4 k hk with rfl | rfl | rfl | rfl <;> rfl]
      exact tk.hash
    count := by
      rw [cell_some (by decide) (rfl : (blockList blockOut).find? (fun p => p.1 == nargs + Cell.count) =
        some (cs Cell.count, .add (ChainProg.c Cell.count) (.lit 1)))]
      show nv (blockEnv x s) (.add (ChainProg.c Cell.count) (.lit 1)) = _
      rw [nv_add, nvc x _, nv_lit _ 1 (by decide), enc.count]
      exact Nat.mod_eq_of_lt (by omega)
    countLt := by show c.count + 1 < 2 ^ 32; omega
    tipTime := by rw [moved Cell.tipTime Op.time (by decide) (by decide)]; exact tk.time
    tipTimeLt := by show b.ticket.time < 2 ^ 62; rw [← tk.time]; exact tr
    recentLen := by
      show (List.take 11 (b.ticket.time :: c.recent)).length = min (c.count + 1) 11
      simp [enc.recentLen]; omega
    recent := by
      intro i hi
      show _ = (List.take 11 (b.ticket.time :: c.recent)).getD i 0
      cases i with
      | zero =>
        rw [moved (Cell.recent + 0) Op.time (by decide) (by decide)]
        simp [tk.time]
      | succ k =>
        have hk : k < 10 := by omega
        have hf : (blockList blockOut).find? (fun p => p.1 == nargs + (Cell.recent + (k + 1))) =
            some (cs (Cell.recent + k + 1), ChainProg.c (Cell.recent + k)) := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
            k = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [cell_some (by unfold Cell.recent Cell.count_; omega) hf,
          ev_c x s _ (by unfold Cell.recent Cell.count_; omega), enc.recent k (by omega)]
        simp [List.getD_eq_getElem?_getD, hk]
    anchorTarget := by rw [kept_toNat Cell.anchorTarget (by decide)]; exact enc.anchorTarget
    anchorTargetPos := enc.anchorTargetPos
    anchorTime := by
      show _ = (if c.count = 0 then b.ticket.time else c.anchorTime)
      rw [cell_some (by decide) (rfl : (blockList blockOut).find?
        (fun p => p.1 == nargs + Cell.anchorTime) = some (cs Cell.anchorTime, blockOut.e.aT))]
      have := f.aT
      unfold aTOf at this
      unfold nv at this
      rw [this, ← nv, ← nv, ← nv, nvc x _, nvo x _, nvc x _, enc.count, tk.time, enc.anchorTime]
    anchorTimeLt := by
      show (if c.count = 0 then b.ticket.time else c.anchorTime) < 2 ^ 62
      have := enc.anchorTimeLt; rw [← tk.time]; split <;> omega
    burnEma := by
      show _ = ChainBlock.emaStep P c.burnEma
        (if b.ticket.kind.isIdle = true then 0 else ChainBlock.fee P c b.body)
      rw [moved Cell.burnEma Op.hintEM (by decide) (by decide),
        moved (Cell.burnEma + 1) (Op.hintEM + 1) (by decide) (by decide), ← nvo x _, ← nvo x _]
      have := cn.em
      unfold opv at this
      rw [this, ema_enc x enc, nvc x _, enc.emaWindow]
      have hfu : feeUOf (blockEnv x s) =
          (if b.ticket.kind.isIdle = true then 0 else ChainBlock.fee P c b.body) := by
        unfold feeUOf
        rw [nvo x Op.useful, nvo x Op.fee, lf.fee]
        have hk := tk.kind
        cases hkind : b.ticket.kind with
        | idle => rw [hkind] at hk; simp [hk, Kind.isIdle]
        | useful job pay => rw [hkind] at hk; simp [hk.1, Kind.isIdle]
      rw [hfu]
      rfl
    burnEmaLt := by
      show ChainBlock.emaStep P c.burnEma
        (if b.ticket.kind.isIdle = true then 0 else ChainBlock.fee P c b.body) < 2 ^ 80
      unfold ChainBlock.emaStep
      have hw := enc.windowPos
      have he := enc.burnEmaLt
      have hf : (if b.ticket.kind.isIdle = true then 0 else ChainBlock.fee P c b.body) < 2 ^ 64 := by
        split
        · omega
        · rw [← lf.fee]; exact (opw x Op.fee).isLt
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have h1 : c.burnEma * (P.emaWindow - 1) ≤ (2 ^ 80 - 1) * (P.emaWindow - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      generalize (if b.ticket.kind.isIdle = true then 0 else ChainBlock.fee P c b.body) = F at hf ⊢
      generalize c.burnEma * (P.emaWindow - 1) = X at h1 ⊢
      have : 2 ^ 80 * P.emaWindow = (2 ^ 80 - 1) * (P.emaWindow - 1) + 2 ^ 80 + (P.emaWindow - 1) := by
        rw [Nat.mul_sub, Nat.sub_mul]; omega
      omega
    cumWork := by
      show _ = l'.cumWork.toNat
      obtain ⟨k0, k1, hkk⟩ := list_two blockOut.w.cumWork f.cumWorkLen
      have h0 : (blockList blockOut).find? (fun p => p.1 == nargs + Cell.cumWork) =
          some (cs Cell.cumWork, wd blockOut.w.cumWork 0) := rfl
      have h1 : (blockList blockOut).find? (fun p => p.1 == nargs + (Cell.cumWork + 1)) =
          some (cs (Cell.cumWork + 1), wd blockOut.w.cumWork 1) := rfl
      rw [cell_some (by decide) h0, cell_some (by decide) h1, hkk]
      have := f.cumWork
      rw [hkk, valL_two, valL_two, nvc x _, nvc x _, enc.cumWork] at this
      unfold opv at this
      rw [nvo x _, nvo x _, lf.work] at this
      simp only [wd, List.getD_cons_zero, List.getD_cons_succ]
      unfold nv at this
      rw [this, ← Spine.spineStep_cumWork stp]
      exact Nat.mod_eq_of_lt l'.cumWork.isLt
    era := by
      show _ = eraOf P (c.count + 1)
      rw [cell_some (by decide) (rfl : (blockList blockOut).find?
        (fun p => p.1 == nargs + Cell.era) = some (cs Cell.era, blockOut.era))]
      have := f.era
      rw [nvc x _, nvc x _, nvc x _, enc.era, enc.eraPos, enc.eraLength] at this
      unfold nv at this
      rw [this]
      unfold eraOf
      rw [(succ_div_mod c.count P.eraLength (by have := enc.eraLengthPos; omega)).1]
      omega
    eraPos := by
      show _ = (c.count + 1) % P.eraLength
      rw [cell_some (by decide) (rfl : (blockList blockOut).find?
        (fun p => p.1 == nargs + Cell.eraPos) = some (cs Cell.eraPos, blockOut.eraPos))]
      have := f.eraPos
      rw [nvc x _, nvc x _, enc.eraPos, enc.eraLength] at this
      unfold nv at this
      rw [this, (succ_div_mod c.count P.eraLength (by have := enc.eraLengthPos; omega)).2]
    required := by
      show _ = required P _
      rw [cell_some (by decide) (rfl : (blockList blockOut).find?
        (fun p => p.1 == nargs + Cell.required) = some (cs Cell.required, blockOut.req))]
      have := f.req cn.q
      unfold bOf dOf bOf aTOf at this
      rw [nvc x Cell.count, nvc x Cell.anchorTime, nvc x Cell.spacing, nvc x Cell.halflife,
        nvc x Cell.anchorTarget, nvc x Cell.minTarget, nvc x Cell.maxTarget, nvo x Op.time,
        enc.count, enc.anchorTime, enc.spacing, enc.halflife, enc.anchorTarget, enc.minTarget,
        enc.maxTarget, tk.time] at this
      unfold nv at this
      rw [this, next_target _ _ _ _ _ _ _ _ (by have := enc.halflifePos; omega)]
      unfold required
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    spineTip := by
      show _ = w7 ((hashesOf h TR RG D).tip b.ticket.hash l')
      have pt := port_tip port
      have dT := word_of_nv (by decide) (by unfold domTipW; decide) g.domTip
      rw [dT, tk.hash, lf.post] at pt
      have hcells : cws ((armOf blockP).ok x s).st Cell.spineTip 7 = maskTip (ops x Op.spineTip 7) := by
        unfold cws maskTip ops
        rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
        simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append]
        rw [moved (Cell.spineTip + 0) (Op.spineTip + 0) (by decide) (by decide),
          moved (Cell.spineTip + 1) (Op.spineTip + 1) (by decide) (by decide),
          moved (Cell.spineTip + 2) (Op.spineTip + 2) (by decide) (by decide),
          moved (Cell.spineTip + 3) (Op.spineTip + 3) (by decide) (by decide),
          moved (Cell.spineTip + 4) (Op.spineTip + 4) (by decide) (by decide),
          moved (Cell.spineTip + 5) (Op.spineTip + 5) (by decide) (by decide),
          cell_some (by decide) (rfl : (blockList blockOut).find?
            (fun p => p.1 == nargs + (Cell.spineTip + 6)) =
              some (cs (Cell.spineTip + 6), .and (o (Op.spineTip + 6)) (.lit 65535)))]
        simp only [ev_and, ev_o x s _ (by decide : Op.spineTip + 6 < Op.count), BExp.lit, ev_const]
      rw [hcells]
      show _ = w7 (of7 (maskTip ((h ([BitVec.ofNat 64 domTipW] ++ w4 b.ticket.hash ++ D l')).take 7)))
      rw [← pt, w7_of7 _ (ops_length x _ _)] }

end Next

#assert_std_axioms succ_div_mod next_target block_encodes

end PanZk.Layerless.ChainProg
