-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Refine

/-!
# An execution of the step book is one of the kernel

The items between `begin` and `end` keep `Mid`; at the end the kernel accepts the execution they describe.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}

/-- The action is a message that an entry of the queue ordered, with evidence of what it wrote. -/
def Ordered (a : Action P) : Prop := ∃ (e : Exec P) (p : P), a = .exec e ∧ e.evidence = .ordered p ∧ e.writes ≠ []

/-- A transaction opened, by nobody's order (`o = []`) or by that of the entry taken in last. -/
theorem open_refines {c : Cx} {s : L2State} (h : Rel H Q c s) {tx salt pay : Dg} {o : List EvItem} {wr : Word} (hn : ChainIn H Q Dg.zero [salt])
    (he : ChainIn H Q Dg.zero (tx :: o.flatMap (EvItem.blocks H tx))) (none_ : wr ≠ 1#64) (ho : o = [] ∨ o = [.posted])
    (turn : EvItem.posted ∈ o → ∃ m pay d, salt = H m pay ∧ Q m pay ∧ s.inbox ≠ 0 ∧ cfg.deposits[s.inbox - 1]? = some d ∧ d.call = some (wide m)) :
    Mid H Q cfg be { c with tx, nm := chain H [salt], ev := chain H (tx :: o.flatMap (EvItem.blocks H tx)), pay
                            fn := 0#64, fa := 0#64, fv := 0#64, op := 1#64, wr }
      s salt o [] s.accounts s.accounts := by
  have ev : vaultW s.vault = c.vault := by rw [h.vault.1]; exact ofInt_toNat
  have w : o.filterMap EvItem.write? = [] := by rcases ho with rfl | rfl <;> rfl
  have k : o.filterMap EvItem.call? = [] := by rcases ho with rfl | rfl <;> rfl
  have x : o.filterMap EvItem.exit? = [] := by rcases ho with rfl | rfl <;> rfl
  exact {
    base := ⟨h.good, h.within, rfl, h.done, h.reg, by simp only [ev]; exact h.vault, h.fees, h.inbox, h.slot, h.bond⟩
    acc := h.acc
    ledger := h.good.ledger
    within := h.within.ledger
    mints := h.within.mints
    wrote := by rw [w]; exact .nil
    legs := rfl
    calls := by rw [k]; rfl
    vault := by rw [x]; exact ⟨h.vault.1, h.vault.2⟩
    flow := by rw [w, x]; exact flow_start
    keys := ⟨[], hn, rfl, by rw [w]; rfl⟩
    ev := ⟨rfl, he, fun y m => by rcases ho with rfl | rfl
                                  · cases m
                                  · rw [List.mem_singleton.1 m]; trivial⟩
    turn := turn
    op := .inl ⟨rfl, rfl⟩
    wr := .inl ⟨none_, w⟩ }

theorem legAll_snoc {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l m n : Ledger} {g : Leg P},
    legAll be tx slot l gs = some m → SolanaSquared.leg be tx slot m g = some n → legAll be tx slot l (gs ++ [g]) = some n
  | [], l, m, n, g, h, e => by
    obtain rfl := Option.some.inj h
    simp only [List.nil_append, legAll, e]
  | x :: gs, l, m, n, g, h, e => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l' e'
      simp only [List.cons_append, legAll, e']
      exact legAll_snoc gs h e

/-- One more touched account. -/
theorem keys_snoc {salt k nm : Dg} {ks : List Dg} (h : ChainIn H Q Dg.zero (salt :: ks)) (e : nm = chain H (salt :: ks)) (hk : Q nm k) :
    ChainIn H Q Dg.zero (salt :: (ks ++ [k])) ∧ H nm k = chain H (salt :: (ks ++ [k])) := by
  rw [← List.cons_append]
  refine ⟨ChainIn.append.2 ⟨h, ?_, trivial⟩, ?_⟩
  · change Q (chain H (salt :: ks)) k; rw [← e]; exact hk
  · rw [chain, chainFrom_append, e]; rfl

/-- One more item of evidence. -/
theorem ev_snoc {tx ev : Dg} {items : List EvItem} {x : EvItem}
    (h : ev = chain H (tx :: items.flatMap (EvItem.blocks H tx)) ∧ ChainIn H Q Dg.zero (tx :: items.flatMap (EvItem.blocks H tx)) ∧
      ∀ x ∈ items, x.In H Q tx) (hx : x.In H Q tx) (hq : ChainIn H Q ev (x.blocks H tx)) :
    chainFrom H ev (x.blocks H tx) = chain H (tx :: (items ++ [x]).flatMap (EvItem.blocks H tx)) ∧
      ChainIn H Q Dg.zero (tx :: (items ++ [x]).flatMap (EvItem.blocks H tx)) ∧ ∀ y ∈ items ++ [x], y.In H Q tx := by
  obtain ⟨rfl, h₂, h₃⟩ := h
  rw [List.flatMap_append, ← List.cons_append, List.flatMap_singleton]
  refine ⟨by rw [chain, chain, chainFrom_append], ChainIn.append.2 ⟨h₂, hq⟩, fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact h₃ y hy
  · rw [List.mem_singleton.1 hy]; exact hx

theorem net_one (a : Asset) (n : Int) (b : Asset) : net [(a, n)] b = if b = a then n else 0 := by
  simp only [net, eq_comm (a := a) (b := b), Int.add_zero]

/-- What one write moved, as the book adds it up: lamports, then what the old account had, then what the new one has. -/
theorem write_net {new old : Balances} {m m' : Dg} (hn : Holds new m') (ho : Holds old m) (a : Asset) :
    net (new ++ neg old) a = net [(native, (m'.b - m.b).toInt)] a +
      (net (if m.c = 0#64 then [] else [(m.c, (0#64 - tokenOf m).toInt)]) a + net (if m'.c = 0#64 then [] else [(m'.c, (tokenOf m').toInt)]) a) := by
  have d : (m'.b - m.b).toInt = (m'.b.toNat : Int) - m.b.toNat := by
    have := lt_lim hn.lamports; have := lt_lim ho.lamports
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
    split <;> omega
  rw [net_append, net_neg, hn.net a, ho.net a, net_one, d, ho.neg]
  have e₁ : net (if m.c = 0#64 then [] else [(m.c, -(tokenOf m).toInt)]) a = -(if m.c = 0#64 then 0 else if a = m.c then (tokenOf m).toInt else 0) := by
    by_cases z : m.c = 0#64
    · simp [z, net]
    · simp only [ite_eq_right z, net_one]; split <;> omega
  have e₂ : net (if m'.c = 0#64 then [] else [(m'.c, (tokenOf m').toInt)]) a = if m'.c = 0#64 then 0 else if a = m'.c then (tokenOf m').toInt else 0 := by
    by_cases z : m'.c = 0#64
    · simp [z, net]
    · simp only [ite_eq_right z, net_one]
  rw [e₁, e₂]
  by_cases z : a = native
  · simp only [ite_eq_left z]; omega
  · simp only [ite_eq_right z]; omega

theorem write_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)}
    {l₁ l : Ledger} (h : Mid H Q cfg be c s salt items gs l₁ l)
    {k x m x' m' acc' : Dg} {there : Bool} {fn' fa₁ fv₁ fa' fv' : Word} (first : c.op = 1#64)
    (kind : there = true → m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (gone : there = false → m = Dg.zero) (ok : WriteOk m')
    (lamports : Small (m'.b - m.b) ∧ fn' = c.fn + (m'.b - m.b) ∧ Small fn')
    (out : FlowAdd c.fa c.fv m.c (0#64 - tokenOf m) fa₁ fv₁) (in_ : FlowAdd fa₁ fv₁ m'.c (tokenOf m') fa' fv')
    (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x' m'))
    (put_ : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x' m')) c.acc acc')
    (hw : ChainIn H Q Dg.zero [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')])
    (ha : ChainIn H Q Dg.zero (assetOfL k)) (hn : Q c.nm k)
    (minted : m'.a = 3#64 → (m'.c = (mintOf H k).a ∧ fromL1 m'.c = false) ∧ IsIn H Q (idKey (mintOf H k).a) (mintOf H k) c.reg)
    (he : ChainIn H Q c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
      chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]]) :
    ∃ it l', it.exit? = none ∧ Mid H Q cfg be
      { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', wr := 1#64
               ev := chainFrom H c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
                chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]] }
      s salt (items ++ [it]) gs l' l' := by
  obtain ⟨_, rfl⟩ : c.op = 1#64 ∧ gs = [] := h.op.resolve_right fun q => by rw [first] at q; exact absurd q.1 (by decide)
  obtain rfl : l₁ = l := Option.some.inj h.legs
  obtain ⟨gv, ev⟩ := solAcc_enc (k := k) (x := x') ok
  rw [← ev] at new put_
  have oldForm : (if there = true then chain H (solRec k x m) else Dg.zero) = Dg.zero ∨
      ∃ R, R.head? = some k ∧ 2 ≤ R.length ∧ ChainIn H Q Dg.zero R ∧ (if there = true then chain H (solRec k x m) else Dg.zero) = chain H R := by
    cases there with
    | false => exact .inl rfl
    | true => exact .inr ⟨_, rfl, by simp [solRec], old, rfl⟩
  obtain ⟨e₁, back, gl, li, ea⟩ := ledger_put nb h.ledger h.within h.acc gv new oldForm put_
  -- What was there: its holdings, and that it is no key's.
  have was : Holds (heldBy (get (wide k) l₁)) m ∧ isVk (get (wide k) l₁) = false ∧
      ∀ a, get (wide k) l₁ = some a → GoodAcc a ∧ ChainIn H Q Dg.zero (enc (wide k) a) := by
    cases there with
    | false =>
      have g : get (wide k) l₁ = none := by
        cases g : get (wide k) l₁ with
        | none => rfl
        | some a =>
          rw [g] at e₁
          have hc : ChainIn H Q Dg.zero (enc (wide k) a) := by
            obtain ⟨j, mj⟩ := mem_of_get g
            have : ∀ {l : Ledger}, get (wide k) l = some a → (wide k, a) ∈ l := by
              intro l
              induction l with
              | nil => intro g; cases g
              | cons y l ih =>
                obtain ⟨j, b⟩ := y
                intro g
                unfold get at g
                split at g
                · rename_i q; subst q; cases g; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih g)
            exact h.within.records _ (this g)
          exact absurd e₁.symm (chain_ne_zero nb hc (enc_ne _ _))
      rw [g, gone rfl]
      exact ⟨holds_zero, rfl, fun a q => by cases q⟩
    | true =>
      obtain ⟨a, g, e⟩ := back _ old (by simp [solRec]) rfl
      obtain ⟨hh, hv⟩ := holds_sol (good_get h.ledger g) e (kind rfl)
      rw [g]
      exact ⟨hh, hv, fun b q => by cases q; exact ⟨good_get h.ledger g, by rw [e]; exact old⟩⟩
  obtain ⟨hold, hvk, hgood⟩ := was
  have hnew : Holds (solAcc x' m').holds m' := (holds_sol gv ev (by
    rcases ok.2.2 with q | q
    · exact .inl q.1
    · exact .inr q.1)).1
  have wr : writable cfg (wide k) (solAcc x' m') = true := by
    unfold solAcc
    split
    · rfl
    split
    · rfl
    rename_i n₁ n₂
    have t3 : m'.a = 3#64 ∧ m'.c ≠ 0#64 := by
      rcases ok.2.2 with q | q
      · exact absurd q.1 n₁
      · exact ⟨q.1.resolve_left n₂, q.2⟩
    have as : cfg.assetOf (wide k) = m'.c := (bc.asset k).trans (minted t3.1).1.1.symm
    simp only [writable, as, bc.bridged, (minted t3.1).1.2, Bool.or_false, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne]
    exact ⟨t3.2, t3.2⟩
  have mi : MintsIn H Q s.registry (put (wide k) (solAcc x' m') l₁) := h.mints.put fun n b q d e => by
    have t3 : m'.a = 3#64 ∧ m'.c = b := by
      unfold solAcc at e
      split at e
      · cases e
      split at e
      · cases e
      rename_i n₁ n₂
      refine ⟨?_, by cases e; rfl⟩
      rcases ok.2.2 with q | q
      · exact absurd q.1 n₁
      · exact q.1.resolve_left n₂
    obtain ⟨⟨as, own⟩, known⟩ := minted t3.1
    rw [nar_wide]
    exact ⟨⟨t3.2.symm.trans as, by rw [← t3.2]; exact own⟩, known.mint_mem nb h.base.good.registry h.base.within.registry (chain_ne_zero nb ha (by simp [assetOfL])) h.base.reg, ha⟩
  let it : EvItem := .write k (get (wide k) l₁) (solAcc x' m')
  have hb : it.blocks H c.tx = [⟨6#64, 0#64, 0#64, 0#64⟩, chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]] := by
    show [_, chain H [leafOf H k (get (wide k) l₁), chain H (enc (wide k) (solAcc x' m'))]] = _
    rw [← e₁, ev]
  have hin : it.In H Q c.tx := by
    refine ⟨?_, gv, new, hgood⟩
    show ChainIn H Q Dg.zero [leafOf H k (get (wide k) l₁), chain H (enc (wide k) (solAcc x' m'))]
    rw [← e₁, ev]; exact hw
  obtain ⟨ks, k₁, k₂, k₃⟩ := h.keys
  obtain ⟨n₁, n₂⟩ := keys_snoc k₁ k₂ hn
  have fm : (items ++ [it]).filterMap EvItem.write? = items.filterMap EvItem.write? ++ [(k, get (wide k) l₁, solAcc x' m')] := by
    rw [List.filterMap_append]; rfl
  have fc : (items ++ [it]).filterMap EvItem.call? = items.filterMap EvItem.call? := by rw [List.filterMap_append]; exact List.append_nil _
  have fe : (items ++ [it]).filterMap EvItem.exit? = items.filterMap EvItem.exit? := by rw [List.filterMap_append]; exact List.append_nil _
  refine ⟨it, put (wide k) (solAcc x' m') l₁, rfl, {
    base := ⟨h.base.good, h.base.within, h.base.acc, h.base.done, h.base.reg, h.base.vault, h.base.fees, h.base.inbox, h.base.slot, h.base.bond⟩
    acc := ea
    ledger := gl
    within := li
    mints := mi
    wrote := by rw [fm]; exact .snoc h.wrote k _ hvk wr
    legs := rfl
    calls := by rw [fc]; exact h.calls
    vault := by rw [fe]; exact h.vault
    flow := ?_
    keys := ⟨ks ++ [k], n₁, n₂, by rw [List.map_append, k₃, fm]; simp⟩
    ev := by have := ev_snoc h.ev hin (by rw [hb]; exact he); rw [hb] at this; exact this
    turn := fun m => h.turn ((List.mem_append.1 m).resolve_right (by simp [it]))
    op := .inl ⟨first, rfl⟩
    wr := .inr ⟨rfl, by rw [fm]; simp⟩ }⟩
  have f := ((h.flow.lamports lamports.1 (by rw [← lamports.2.1]; exact lamports.2.2)).add out).add in_
  rw [← lamports.2.1] at f
  refine f.congr fun a => ?_
  rw [fm, fe]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, net_append, write_net hnew hold a]
  omega

theorem leg_refines (nb : ¬ Broken H Q) {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)}
    {l₁ l : Ledger} (h : Mid H Q cfg be c s salt items gs l₁ l) (sigs : TakesSigs H Q be c.inst)
    {k vk m fl cm pt cm' pt' acc' : Dg} {d0 a d1 fn' fa' fv' : Word} {signed : Bool}
    {n : Word} (turn : MayBe m.b n) (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : n + 1#64 ≠ 0#64) (moved : PortAdd pt d0 a d1 pt')
    (lamports : fn' = c.fn + d0 ∧ Small fn') (flow_ : FlowAdd c.fa c.fv a d1 fa' fv')
    (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
    (new : ChainIn H Q Dg.zero [k, vk, ⟨m.a, n + 1#64, m.c, m.d⟩, fl, cm', pt'])
    (put_ : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, ⟨m.a, n + 1#64, m.c, m.d⟩, fl, cm', pt']) c.acc acc')
    {u : Word} (good : GoodIn signed c.slot u)
    (hl : ChainIn H Q Dg.zero (legOf c.tx k cm' d0 a d1 cm vk c.inst n u)) (hn : Q c.nm k)
    (he : ChainIn H Q c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)])
    (sig : signed = true → n.toNat % 2 ^ keyDepth < legKeys ∧ ∃ ps path, SigOk H Q vk n.toNat (chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst n u)) ps path)
    (held : ∀ y ∈ (if signed then [] else [chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst n c.slot)]), Held H Q be c.inst y) :
    ∃ it g l', it.exit? = none ∧ Mid H Q cfg be
      { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', op := 2#64
               ev := chainFrom H c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)] }
      s salt (items ++ [it]) (gs ++ [g]) l₁ l' := by
  have ev := put_was nb h.within.tree h.acc (.inr (val_of rfl (by simp) old)) (val_of rfl (by simp) new) put_
  obtain ⟨acct, ga, ea⟩ := get_of_leaf nb old rfl h.ledger.keys h.within.records ev.symm
  obtain ⟨v, rfl, gv, b⟩ := vk_of_enc (good_get h.ledger ga) ea tag
  have moved' := moved
  rw [← b.port] at moved'
  obtain ⟨gp, ep⟩ := port_adjust gv.port moved'
  have count : v.nonce + (n.toNat - m.b.toNat) = n.toNat := by rw [b.nonce]; exact Nat.add_sub_of_le turn.later
  have enew := enc_vk (vk' := vk) (cm' := cm') (p := adjust v.port (ofDeltas (deltasOf d0 a d1))) (n := v.nonce + (n.toNat - m.b.toNat) + 1) b ea ((succ_word room).trans (by rw [count]))
  rw [ep] at enew
  have nlt : v.nonce + (n.toNat - m.b.toNat) + 1 < 2 ^ 64 := by rw [count, ← succ_word room]; exact BitVec.isLt _
  rw [← enew] at put_ new
  have gnew : GoodVk { v with vk := wide vk, commitment := wide cm', port := adjust v.port (ofDeltas (deltasOf d0 a d1)), nonce := v.nonce + (n.toNat - m.b.toNat) + 1 } :=
    ⟨narrow_wide vk, gv.floor, narrow_wide cm', nlt, gp⟩
  obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.ledger h.within h.acc (.vk _ gnew) new (.inr ⟨_, rfl, by simp [solRec], old, rfl⟩) put_
  have acc_ : ∃ q, be.leg (wide vk) (legSt c.tx k cm' d0 a d1 cm n c.slot) q = true := by
    cases signed with
    | true => obtain ⟨few, ps, path, ok⟩ := sig rfl; exact sigs.leg _ _ _ _ _ _ _ _ _ _ _ _ _ few good.still ok
    | false =>
      obtain rfl := good.claimed rfl
      exact leg_held (held_list nb hl (held _ (by simp)))
  obtain ⟨q, hq⟩ := acc_
  let g : Leg P := ⟨wide k, wide cm', deltasOf d0 a d1, q, n.toNat - m.b.toNat⟩
  have hafter : v.after g = { v with vk := wide vk, commitment := wide cm', port := adjust v.port (ofDeltas (deltasOf d0 a d1)), nonce := v.nonce + (n.toNat - m.b.toNat) + 1 } := by
    simp only [VkAccount.after, g, ← b.vk]
  have hstates : v.states (wide c.tx) s.slot g = legSt c.tx k cm' d0 a d1 cm n c.slot := by
    simp only [VkAccount.states, legSt, g, count, b.commitment, h.base.slot]
  have hleg : SolanaSquared.leg be (wide c.tx) s.slot l g = some (put (wide k) (.vk (v.after g)) l) := by
    unfold SolanaSquared.leg
    simp only [show get g.key l = some (.vk v) from ga]
    rw [ite_eq_left]
    rw [Bool.and_eq_true, Bool.and_eq_true, hstates, b.vk]
    exact ⟨⟨hq, by rw [hafter]; exact solvent_of_good gp⟩, inKey_iff.2 (by show (v.nonce + (n.toNat - m.b.toNat)) / _ = _; rw [count, b.nonce]; exact turn.own)⟩
  rw [← hafter] at gl li ha
  let it : EvItem := .call k cm' d0 a d1
  have hin : it.In H Q c.tx := (ChainIn.append.1 hl).1
  obtain ⟨ks, k₁, k₂, k₃⟩ := h.keys
  obtain ⟨n₁, n₂⟩ := keys_snoc k₁ k₂ hn
  have fm : (items ++ [it]).filterMap EvItem.write? = items.filterMap EvItem.write? := by rw [List.filterMap_append]; exact List.append_nil _
  have fc : (items ++ [it]).filterMap EvItem.call? = items.filterMap EvItem.call? ++ [(wide k, wide cm', deltasOf d0 a d1)] := by
    rw [List.filterMap_append]; rfl
  have fe : (items ++ [it]).filterMap EvItem.exit? = items.filterMap EvItem.exit? := by rw [List.filterMap_append]; exact List.append_nil _
  refine ⟨it, g, _, rfl, {
    base := ⟨h.base.good, h.base.within, h.base.acc, h.base.done, h.base.reg, h.base.vault, h.base.fees, h.base.inbox, h.base.slot, h.base.bond⟩
    acc := ha
    ledger := gl
    within := li
    mints := h.mints.put fun _ _ _ _ e => by cases e
    wrote := by rw [fm]; exact h.wrote
    legs := legAll_snoc _ h.legs hleg
    calls := by rw [fc, h.calls, List.map_append]; rfl
    vault := by rw [fe]; exact h.vault
    flow := ?_
    keys := ⟨ks ++ [k], n₁, n₂, by rw [List.map_append, k₃, fm, List.map_append, List.append_assoc]; rfl⟩
    ev := ev_snoc h.ev hin he
    turn := fun m => h.turn ((List.mem_append.1 m).resolve_right (by simp [it]))
    op := .inr ⟨rfl, by simp⟩
    wr := by rw [fm]; exact h.wr }⟩
  have f := (h.flow.lamports moved.1 (by rw [← lamports.1]; exact lamports.2)).add flow_
  rw [← lamports.1] at f
  refine f.congr fun b => ?_
  rw [fm, fe]
  have dl : net (ofDeltas (deltasOf d0 a d1)) b = net [(native, d0.toInt)] b + net (if a = 0#64 then [] else [(a, d1.toInt)]) b := by
    by_cases z : a = 0#64
    · simp [deltasOf, ofDeltas, z, net]
    · simp [deltasOf, ofDeltas, z, net]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, net_append, g, dl]
  omega

theorem exit_refines {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)}
    {l₁ l : Ledger} (h : Mid H Q cfg be c s salt items gs l₁ l) {x : Crossing} {rest : Dg} (amount : x.n.toNat < lim) (small : Small (c.fn + x.n))
    (held : (c.vault - x.n).toNat < lim) (he : ChainIn H Q c.ev [⟨8#64, x.n, x.kind, 0#64⟩, x.to, x.data]) :
    Mid H Q cfg be { c with vault := c.vault - x.n, fn := c.fn + x.n, pay := rest, ev := chainFrom H c.ev [⟨8#64, x.n, x.kind, 0#64⟩, x.to, x.data] }
      s salt (items ++ [.exit x]) gs l₁ l := by
  have fm : (items ++ [EvItem.exit x]).filterMap EvItem.write? = items.filterMap EvItem.write? := by
    rw [List.filterMap_append]; exact List.append_nil _
  have fc : (items ++ [EvItem.exit x]).filterMap EvItem.call? = items.filterMap EvItem.call? := by
    rw [List.filterMap_append]; exact List.append_nil _
  have fe : (items ++ [EvItem.exit x]).filterMap EvItem.exit? = items.filterMap EvItem.exit? ++ [(native, x.n.toNat)] := by
    rw [List.filterMap_append]; rfl
  have ev : ((c.vault - x.n).toNat : Int) = c.vault.toNat - x.n.toNat := by
    have := lt_lim h.vault.2; have := lt_lim amount; have := lt_lim held
    rw [BitVec.toNat_sub] at this ⊢; omega
  refine {
    base := ⟨h.base.good, h.base.within, h.base.acc, h.base.done, h.base.reg, h.base.vault, h.base.fees, h.base.inbox, h.base.slot, h.base.bond⟩
    acc := h.acc, ledger := h.ledger, within := h.within, mints := h.mints, wrote := by rw [fm]; exact h.wrote, legs := h.legs
    calls := by rw [fc]; exact h.calls
    vault := ⟨?_, held⟩
    flow := ?_
    keys := by rw [fm]; exact h.keys
    ev := ev_snoc (x := .exit x) h.ev trivial he
    turn := fun m => h.turn ((List.mem_append.1 m).resolve_right (by simp))
    op := h.op, wr := by rw [fm]; exact h.wr }
  · have fp : cfg.paid (items.filterMap EvItem.exit? ++ [(native, x.n.toNat)]) = cfg.paid (items.filterMap EvItem.exit?) ++ [(native, x.n.toNat)] := by
      simp [Config.paid, List.filter_append]
    rw [fe, fp, amounts, List.map_append, neg, List.map_append]
    show List.foldl _ _ _ = _
    rw [List.foldl_append]
    have := h.vault.1
    simp only [adjust, neg, amounts] at this
    rw [this]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, bump, ite_true, ev]
    rfl
  · have f := h.flow.lamports (small_of_lt amount) small
    refine f.congr fun b => ?_
    rw [fm, fe, toInt_of_lt amount]
    simp only [amounts, List.map_append, List.map_cons, List.map_nil, net_append]
    omega

/-- Tokens that leave: the accounts gave up as many, and the vault's lamports are as they were. -/
theorem send_refines (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)}
    {l₁ l : Ledger} (h : Mid H Q cfg be c s salt items gs l₁ l) {x : Crossing} {rest : Dg} {a fa' fv' : Word} (class_ : fromL1 a = true) (amount : x.n.toNat < lim)
    (flow_ : FlowAdd c.fa c.fv a x.n fa' fv') (he : ChainIn H Q c.ev [⟨20#64, x.n, x.kind, a⟩, x.to, x.data]) :
    Mid H Q cfg be { c with fa := fa', fv := fv', pay := rest, ev := chainFrom H c.ev [⟨20#64, x.n, x.kind, a⟩, x.to, x.data] }
      s salt (items ++ [.sent x a]) gs l₁ l := by
  have ne : a ≠ 0#64 := ne_native_of_fromL1 class_
  have fm : (items ++ [EvItem.sent x a]).filterMap EvItem.write? = items.filterMap EvItem.write? := by
    rw [List.filterMap_append]; exact List.append_nil _
  have fc : (items ++ [EvItem.sent x a]).filterMap EvItem.call? = items.filterMap EvItem.call? := by
    rw [List.filterMap_append]; exact List.append_nil _
  have fe : (items ++ [EvItem.sent x a]).filterMap EvItem.exit? = items.filterMap EvItem.exit? ++ [(a, x.n.toNat)] := by
    rw [List.filterMap_append]; rfl
  have fp : cfg.paid (items.filterMap EvItem.exit? ++ [(a, x.n.toNat)]) = cfg.paid (items.filterMap EvItem.exit?) := by
    simp [Config.paid, List.filter_append, bc.uncounted class_]
  refine {
    base := ⟨h.base.good, h.base.within, h.base.acc, h.base.done, h.base.reg, h.base.vault, h.base.fees, h.base.inbox, h.base.slot, h.base.bond⟩
    acc := h.acc, ledger := h.ledger, within := h.within, mints := h.mints, wrote := by rw [fm]; exact h.wrote, legs := h.legs
    calls := by rw [fc]; exact h.calls
    vault := by rw [fe, fp]; exact h.vault
    flow := ?_
    keys := by rw [fm]; exact h.keys
    ev := ev_snoc (x := .sent x a) h.ev trivial he
    turn := fun m => h.turn ((List.mem_append.1 m).resolve_right (by simp))
    op := h.op, wr := by rw [fm]; exact h.wr }
  refine (h.flow.add flow_).congr fun b => ?_
  rw [fm, fe, ite_eq_right ne, toInt_of_lt amount]
  simp only [amounts, List.map_append, List.map_cons, List.map_nil, net_append]
  omega

/-- **The kernel accepts the execution.** -/
theorem finish_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} {salt : Dg} {items : List EvItem} {gs : List (Leg P)}
    {l₁ l : Ledger} (h : Mid H Q cfg be c s salt items gs l₁ l) {fee : Word} {done' : Dg} (amount : fee.toNat < lim)
    (some_ : c.op = 2#64 ∨ c.wr = 1#64)
    (native_ : c.fn + fee = 0#64) (other : c.fv = 0#64) (fees : (c.fees + fee).toNat < lim) (named : c.nm = c.tx)
    (put_ : Enters H Q c.tx Dg.zero c.done done') (he : Q c.ev (evEnd fee c.slot))
    (held : ∀ y ∈ (if c.wr = 1#64 then [H c.ev (evEnd fee c.slot)] else []), Held H Q be c.inst y) :
    ∃ e t, exitsOf e = items.filterMap EvItem.exit? ∧ (EvItem.posted ∈ items → c.wr = 1#64 → Ordered e) ∧ apply cfg be s e = some t ∧
      Rel H Q { c with done := done', fees := c.fees + fee, op := 0#64 } t := by
  obtain ⟨ks, k₁, k₂, k₃⟩ := h.keys
  let ws : List (Key × Account) := (items.filterMap EvItem.write?).map fun w => (wide w.1, w.2.2)
  have wsk : ws.map (·.1) = (items.filterMap EvItem.write?).map fun w => wide w.1 := by simp [ws, List.map_map, Function.comp_def]
  -- The evidence, when there are writes.
  have evid : ∃ e : Evidence P, ((items.filterMap EvItem.write?).map (·.1)).Nodup ∧
      (items.filterMap EvItem.write? = [] ∨ evidenceOk be (stOf c.tx c.slot fee items) e = true ∧ OrderedAs items e) := by
    rcases h.wr with ⟨w0, wn⟩ | ⟨w1, _⟩
    · have ne : gs ≠ [] := by
        rcases some_ with q | q
        · rcases h.op with ⟨o, _⟩ | ⟨_, ne⟩
          · rw [q] at o; exact absurd o (by decide)
          · exact ne
        · exact absurd q w0
      obtain ⟨g, gs', rfl⟩ := List.exists_cons_of_ne_nil ne
      exact ⟨.builtin g.proof, by rw [wn]; exact List.nodup_nil, .inl wn⟩
    · have q : ChainIn H Q Dg.zero (evBlocks H c.tx c.slot fee items) := by
        rw [evBlocks, ← List.cons_append]
        exact ChainIn.append.2 ⟨h.ev.2.1, by rw [show chainFrom H Dg.zero _ = c.ev from h.ev.1.symm]; exact he, trivial⟩
      have e : H c.ev (evEnd fee c.slot) = chain H (evBlocks H c.tx c.slot fee items) := by
        rw [evBlocks, ← List.cons_append, chain, chainFrom_append, show chainFrom H Dg.zero _ = c.ev from h.ev.1.symm]; rfl
      have hh := held _ (by rw [ite_eq_left w1]; exact List.mem_singleton.2 rfl)
      rw [e] at hh
      obtain ⟨once, ev, ord, ok⟩ := evidence_held nb h.ev.2.2 (held_list nb q hh)
      exact ⟨ev, once, .inr ⟨ok, ord⟩⟩
  obtain ⟨evd, once, evok⟩ := evid
  obtain ⟨hl₁, each⟩ := h.wrote.all once
  let e : Exec P := ⟨wide c.tx, ws, evd, gs, items.filterMap EvItem.exit?, fee.toNat⟩
  have fresh := put_.key_put nb h.base.good.done h.base.within.done (by rw [← named, k₂]; exact chain_ne_zero nb k₁ (by simp)) h.base.done
  have onceK : (ws.map (·.1)).Nodup := by
    rw [wsk]
    exact List.pairwise_map.2 ((List.pairwise_map.1 once).imp fun ne e => ne (wide_inj e))
  have hw : writeAll cfg s.accounts ws = some (l₁, wrote s.accounts ws) := by
    rw [hl₁]
    refine writeAll_eq ws s.accounts onceK fun w m => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact ⟨(each y hy).2.2, (each y hy).2.1⟩
  have hwn : wrote s.accounts ws = (items.filterMap EvItem.write?).flatMap fun w => w.2.2.holds ++ neg (heldBy w.2.1) := by
    simp only [wrote, ws, List.flatMap_map]
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun w m => by rw [(each w m).1])
  have bal : balanced (flow e (wrote s.accounts ws)) = true := by
    have := h.flow.balanced amount native_ other
    simp only [flow, e, hwn]
    exact this
  have hd : e.does cfg = true := by
    have nm : cfg.names (wide c.tx) = some (ks.map wide) := by rw [← named, k₂]; exact bc.names salt ks k₁
    have tch : e.touches = ks.map wide := by rw [k₃, ← wsk]; rfl
    unfold Exec.does
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [tch, k₃]
      rcases some_ with q | q
      · rcases h.op with ⟨o, _⟩ | ⟨_, ne⟩
        · rw [q] at o; exact absurd o (by decide)
        · obtain ⟨g, gs', rfl⟩ := List.exists_cons_of_ne_nil ne; simp
      · rcases h.wr with ⟨o, _⟩ | ⟨_, ne⟩
        · exact absurd q o
        · obtain ⟨g, gs', q'⟩ := List.exists_cons_of_ne_nil ne; simp [q']
    · show (match cfg.names (wide c.tx) with | none => false | some ks => ks.all fun k => e.touches.contains k) = true
      rw [nm, tch]
      exact List.all_eq_true.2 fun k m => List.contains_iff_mem.2 m
  have est : statementOf s e = stOf c.tx c.slot fee items := by
    simp only [statementOf, stOf, e, h.base.slot, h.calls]
    congr 1
    simp only [ws, List.map_map]
    exact List.map_congr_left fun w m => by simp only [Function.comp]; rw [(each w m).1]
  have sv : solvent (adjust s.vault (neg (amounts (cfg.paid (items.filterMap EvItem.exit?))))) = true := by rw [h.vault.1]; simp [solvent]
  have efees : (c.fees + fee).toNat = c.fees.toNat + fee.toNat := by
    have hf := h.base.good.fees
    rw [h.base.fees] at hf
    have a₁ := lt_lim hf; have a₂ := lt_lim amount
    simp only at a₁
    rw [BitVec.toNat_add]; omega
  refine ⟨.exec e, { s with accounts := l, vault := [(native, (c.vault.toNat : Int))], fees := s.fees + fee.toNat, done := wide c.tx :: s.done }, rfl, ?_, ?_, ?_⟩
  · intro mem w1
    have ne : items.filterMap EvItem.write? ≠ [] := (h.wr.resolve_left fun q => q.1 w1).2
    obtain ⟨p, ep⟩ := (evok.resolve_left ne).2.2 mem
    exact ⟨e, p, rfl, ep, by simpa [e, ws] using ne⟩
  · show exec cfg be s e = some _
    unfold exec
    rw [ite_eq_left hd]
    unfold clear
    have f₁ : s.done.contains e.tx = false := by simpa using fresh.1
    have f₂ : (!(e.writes.isEmpty || (evidenceOk be (statementOf s e) e.evidence && inTurn cfg s e.tx e.evidence))) = false := by
      rw [est]
      rcases evok with z | ⟨ok, ord⟩
      · simp [e, ws, z]
      have t : inTurn cfg s (wide c.tx) evd = true := by
        cases evd with
        | builtin | bytecode => rfl
        | ordered p =>
          obtain ⟨m, pay, d, rfl, hq, some', hd, hc⟩ := h.turn (ord.1 ⟨p, rfl⟩)
          have es : cfg.salt (wide c.tx) = some (wide m) := by rw [← named, k₂]; exact bc.salt m pay ks hq k₁
          simp only [inTurn, es, hd, Option.bind_some, hc, Option.isSome_some, beq_self_eq_true, Bool.and_true, bne_iff_ne, ne_eq, some',
            not_false_eq_true]
      simp only [e, ok, t, Bool.and_self, Bool.or_true, Bool.not_true]
    rw [f₁, f₂]
    simp only [Bool.false_eq_true, ite_false, show writeAll cfg s.accounts e.writes = _ from hw, show legAllCfg cfg be e.tx s.slot l₁ e.legs = _ from legAllCfg_of_legAll cfg h.legs]
    rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨bal, sv⟩)]
    simp only [e, h.vault.1]
  · have b := h.base
    refine ⟨⟨h.ledger, fresh.2.1, b.good.registry, ⟨_, h.vault.2, rfl⟩, ?_, b.good.inbox, b.good.slot, b.good.bond⟩,
      ⟨h.within, fresh.2.2.1, b.within.registry, h.mints⟩, h.acc, fresh.2.2.2, b.reg, ⟨rfl, h.vault.2⟩, ?_, b.inbox, b.slot, b.bond⟩
    · show s.fees + fee.toNat < lim
      rw [b.fees, ← efees]; exact fees
    · show s.fees + fee.toNat = _
      rw [efees, b.fees]

#assert_std_axioms open_refines write_refines leg_refines exit_refines send_refines finish_refines

end PanZk.Zkvm.SolanaSquared.Book
