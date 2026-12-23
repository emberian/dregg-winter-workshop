-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Bystanders
import SolanaLift.Vault.Sends

/-!
# Whatever is sent to a vault is the model's entry

A deposit, a message, a sealed envelope, an account that leaves: each goes through `enqueueF`, and leaves the vault with one entry more, its lamports, and the slot that the next one is counted from.
`sent_port` reads that off the last state of a run (`sentSays`), whatever else the handler did.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

/-- The vault, region `r`, has one entry more, of `a` lamports, which came to it; the slot was counted when the runtime had given `ck` words. -/
def sentSays (r : Nat) (a : V) (ck : Nat) (o : Trail) : Bool :=
  let l (w : MemWidth) (p : Nat) (v : V) : Bool := Sym.look w r p o.at_.sym.cells = some v
  keeps o.at_.sym r kept_ && l .b1 (aData + vFrozen) (.old .b1 r (aData + vFrozen)) && l .b8 (aData + vDeposits) (.bin .add (was r vDeposits) (.lit 1)) &&
  l .b8 (aData + vDeposited) (.bin .add (was r vDeposited) a) && l .b8 aLamports (.bin .add (lam r) a) && l .b8 (aData + vNext) (.new (ck + 1)) &&
  Sym.look .b8 0 (tagAt - heap) o.at_.sym.cells = some (.old .b8 0 (tagAt - heap)) &&
  [⟨.ne, a, .lit 0, true⟩, ⟨.le, a, .bin .sub most (was r vDeposited), true⟩, ⟨.eq, .old .b1 r (aData + vFrozen), .lit 0, true⟩, ⟨.le, a, .bin .sub most (lam r), true⟩].all (fun f : Fact => [f] ∈ o.at_.sym.facts) &&
  o.evs.any fun e => e.act = .count r && e.given = ck && e.notes = countNotes r && Sym.look .b8 r (aData + vNext) e.cells = some (was r vNext) && Sym.look .b8 r (aData + vGap) e.cells = some (was r vGap)

/-- It is so of some amount, which is what the vault's lamports grew by. -/
def isSent (r : Nat) (o : Trail) : Bool := match Sym.look .b8 r aLamports o.at_.sym.cells, o.evs.find? fun e => decide (e.act = .count r) with
  | some (.bin .add _ a), some e => sentSays r a e.given o
  | _, _ => false

section
variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {ε : Env} {U : List Nat} {g g' : GuestMem}

/-- Entries that are all of something. -/
def Some_ (P : Port) : Prop := ∀ e ∈ P.v.deposits, 0 < e.2

theorem sent_port {o : Trail} (K : Holds ε U o.at_.sym g') (evs : ∀ e ∈ o.evs, e.holds S ε U) (e0 : ε.g0 = g) (h0 : 0 ∈ U) {r a : Nat} (hr : r ∈ U) (r1 : 1 ≤ r ∧ r ≤ 32) (hb : ε.base r = a) (says : isSent r o = true)
    {P : Port} {rent : Nat} (hV : Held P rent g a) (kp : Kept' P.v) (pos : Some_ P) (time : Slots S P) (back : Dg) :
    ∃ n now, Clock S now ∧ 0 < n ∧ Acts H Q N vault now P [] (P.sends back n now) ∧ Held (P.sends back n now) rent g' a ∧ Some_ (P.sends back n now) ∧ TagSame g g' := by
  obtain ⟨v, ck, says⟩ : ∃ v ck, sentSays r v ck o = true := by
    unfold isSent at says
    split at says
    · exact ⟨_, _, says⟩
    · cases says
  simp only [sentSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.any_eq_true] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨kf, lf⟩, ld⟩, ls⟩, ll⟩, ln⟩, lt⟩, f1, f2, f3, f4⟩, clk, hclk, ⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩ := says
  have rr : room r = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have b0 : ε.base 0 = heap := K.lay.heap
  have at_ : ∀ {p : Nat}, ε.at_ r p = .ofNat (a + p) := fun {p} => congrArg (fun x => UInt64.ofNat (x + p)) hb
  have old : ∀ {w : MemWidth} {p : Nat} {x : UInt64}, g.load w (.ofNat (a + p)) = some x → (V.old w r p).val ε = x := fun e => by
    show (ε.g0.load _ (ε.at_ r _)).getD 0 = _; rw [at_, e0, e]; rfl
  have after : ∀ {w : MemWidth} {p : Nat} {u : V} {x : UInt64}, p + size w ≤ 10328 → Sym.look w r p o.at_.sym.cells = some u → g.load w (.ofNat (a + p)) = some x → g'.load w (.ofNat (a + p)) = some (u.val ε) := fun hp hl e => by
    have := K.field hr (by rw [rr]; exact hp) hl (by rw [e0, at_]; exact e)
    rwa [at_] at this
  obtain ⟨dv, d1, d2⟩ := hV.made
  obtain ⟨sv, s1, s2⟩ := hV.sum
  obtain ⟨lv, l1, l2⟩ := hV.lamports
  have vd : (was r vDeposits).val ε = dv := old d1
  have vs : (was r vDeposited).val ε = sv := old s1
  have vl : (lam r).val ε = lv := old l1
  have g1 := K.fact f1; have g2 := K.fact f2; have g3 := K.fact f3; have g4 := K.fact f4
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  obtain ⟨am, ham⟩ : ∃ am, v.val ε = am := ⟨_, rfl⟩
  have := sv.toNat_lt; have := am.toNat_lt; have := dv.toNat_lt; have := lv.toNat_lt
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g2 g4
  rw [ham, show (V.bin .sub most (was r vDeposited)).val ε = 0xffffffffffffffff - sv by show _ - V.val ε _ = _; rw [vs]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g2
  rw [ham, show (V.bin .sub most (lam r)).val ε = 0xffffffffffffffff - lv by show _ - V.val ε _ = _; rw [vl]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g4
  have npos : 0 < am.toNat := by
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at g1
    rw [ham] at g1
    exact Nat.pos_of_ne_zero fun e => g1 (UInt64.toNat_inj.mp e)
  have live : P.v.frozen = false := by
    have z := hV.frozen
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at g3
    rw [old z] at g3
    cases y : P.v.frozen with
    | false => rfl
    | true => rw [y] at g3; exact absurd (show (1 : UInt64) = 0 from g3) (by decide)
  have rn := (kp.live live).1
  have le_ := len_le_amt pos
  have sum' : (sv + am).toNat = amt P.v.deposits + am.toNat := by rw [UInt64.toNat_add]; omega
  have made' : (dv + 1).toNat = P.v.deposits.length + 1 := by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
  -- The slot.
  obtain ⟨now, yn, clock, vn, yn1⟩ : ∃ (now : Nat) (yn : UInt64), Clock S now ∧ ε.gave (ck + 1) = yn ∧ yn.toNat = P.counts now + P.gap := by
    obtain ⟨gc, mc, Hc, Cn, nn⟩ := evs clk hclk
    rw [ck1] at Cn
    change Counted S (ε.base r) gc mc at Cn
    rw [hb] at Cn
    rw [ck3, ck2] at nn
    obtain ⟨t, nx, gp, f, y, ⟨u', hs, ht⟩, h1, h2, ⟨h3, h4⟩, h5, h6⟩ := Cn
    have rd : ∀ {q : Nat} {z x : UInt64}, aData + q + 8 ≤ 10328 → Sym.look .b8 r (aData + q) clk.cells = some (was r q) → wd gc (a + (aData + q)) = some z → dw g a q = some x → z = x := fun hq hl hz hx => by
      have := Hc.reads .b8 r (aData + _) _ hr (by rw [rr]; exact hq) hl _ (by rw [at_]; exact hz)
      rw [this]; exact old hx
    obtain ⟨x, n1, n2⟩ := hV.next
    obtain ⟨x', n3, n4⟩ := hV.gap
    have e1 := rd (q := vNext) (by decide) ck4 h1 n1
    have e2 := rd (q := vGap) (by decide) ck5 h2 n3
    subst e1; subst e2
    have cl : Clock S t.toNat := ⟨gc, u', t, hs, ht, rfl⟩
    have := time _ cl
    refine ⟨t.toNat, y, cl, ?_, by rw [n2] at this ⊢; omega⟩
    refine (nn 1 r (aData + vNext) rfl).trans ?_
    rw [at_, show mc.load .b8 _ = some y from h5]; rfl
  refine ⟨am.toNat, now, clock, npos, .send P _ _ live, ?_, fun e he => ?_, fun t ht => tag_kept K h0 lt (by rw [e0]; exact ht)⟩
  · have kw : ∀ o' ∈ kept_, ∀ x, dw g a o' = some x → dw g' a o' = some x := fun o' ho x e => by
      have := kept_word K hr kf ho (x := x) (by rw [hb, e0]; exact e)
      rwa [hb] at this
    have go : ∀ {o' : Nat}, o' ∈ kept_ → ∀ {p : UInt64 → Prop}, (∃ x, dw g a o' = some x ∧ p x) → ∃ x, dw g' a o' = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    obtain ⟨nx, n1, -⟩ := hV.next
    refine ⟨?_, ⟨dv + 1, (after (by decide) ld d1).trans (congrArg some (by show V.val ε _ + 1 = _; rw [vd])), by rw [made']; simp [Port.sends]⟩,
      ⟨sv + am, (after (by decide) ls s1).trans (congrArg some (by show V.val ε _ + V.val ε _ = _; rw [vs, ham])), by rw [sum']; simp [Port.sends, amt]⟩,
      go (by decide) hV.inbox, go (by decide) ?_, go (by decide) hV.exited, go (by decide) ?_, go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind,
      go (by decide) hV.window, go (by decide) hV.gap, ⟨yn, (after (by decide) ln n1).trans (congrArg some vn), fun t => ?_⟩, ?_, ?_⟩
    · exact (after (by decide) lf hV.frozen).trans (congrArg some (old hV.frozen))
    · obtain ⟨x, h1, h2⟩ := hV.taken
      refine ⟨x, h1, h2.trans ?_⟩
      show amt (P.v.deposits.take P.v.inbox) = amt ((P.v.deposits ++ _).take P.v.inbox)
      rw [List.take_append_of_le_length kp.inbox]
    · obtain ⟨x, h1, h2⟩ := hV.reclaimed
      refine ⟨x, h1, h2.trans ?_⟩
      show gone _ _ P.v.reclaimed = gone _ _ P.v.reclaimed
      rw [rn, gone_nil, gone_nil]
    · rw [yn1]; simp [Port.counts, Port.sends]
    · obtain ⟨x, hx, e⟩ := hV.root
      have : ∀ i, i < 4 → vState + 8 * i ∈ kept_ := by decide
      exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
    · exact ⟨lv + am, (after (by decide) ll l1).trans (congrArg some (by show V.val ε _ + V.val ε _ = _; rw [vl, ham])), by rw [UInt64.toNat_add]; show _ = rent + (P.v.lamports + am.toNat); omega⟩
  · rcases List.mem_append.1 he with he | he
    · exact pos e he
    · cases List.mem_singleton.1 he; exact npos

/-- Of an entry's data and its link in the chain no more than that they are written. -/
def enqueueJ : List Join := [
  { stm := compress fPermute (lit eData) (lit eBack) (lit eWhat), outs := [heapAt lanes 448, heapAt eData 32] },
  { stm := link (lit eChain) (at_ eVault + lit (aData + vChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData), outs := [heapAt slices 192, heapAt names 32, heapAt eChain 32] }]

/-- The loop over the signers of a sealed entry, whose keys it lays side by side. -/
def sealJ : List Join := enqueueJ ++ SealedQueue.post.loops.map fun s => { stm := s, outs := [heapAt SealedQueue.qI 8, heapAt SealedQueue.qKeys 512], names := [(0, SealedQueue.qI - heap)], kept := true }
/-- And of a message, whose keys are compared. -/
def postJ : List Join := enqueueJ ++ Life.post.loops.map fun s => { stm := s, outs := [heapAt pI 8, heapAt pAt 8] }

theorem seal_runs : sweepsOf [0, 1, 2] (fun _ => sealJ) SealedQueue.post 2000 (fun who o => isSent (who 1 + 1) o || untouches o.at_ (who 1 + 1)) = true := by decide +kernel
theorem post_runs : sweepsOf [0, 1, 2] (fun _ => postJ) Life.post 2000 (fun who o => isSent (who 1 + 1) o || untouches o.at_ (who 1 + 1)) = true := by decide +kernel

variable {g0 : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} {P : Port} {rent : Nat}

/-- **A handler of which every run sends the vault something, or writes nothing of it, is the model's.** The vault is account `i`. -/
theorem sends_port (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {J : (Nat → Nat) → List Join} {h : Stm} {k i : Nat} (hi : i ∈ K)
    (e : sweepsOf K J h k (fun who o => isSent (who i + 1) o || untouches o.at_ (who i + 1)) = true) (r : h.eval S statements (n + 1) d g = .ok g') (hV : Held P rent g (A i)) (kp : Kept' P.v) (pos : Some_ P)
    (time : Slots S P) (back : Dg) :
    (∃ n now, Clock S now ∧ 0 < n ∧ Acts H Q N vault now P [] (P.sends back n now) ∧ Held (P.sends back n now) rent g' (A i) ∧ Some_ (P.sends back n now) ∧ TagSame g g') ∨ (Held P rent g' (A i) ∧ TagSame g g') := by
  obtain ⟨who, o, ε, q, says, eb, -, e0, K', -, evs⟩ := sweepsOf_ok T Y B nd lt e r
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first i hi
  have := lt _ f1
  have there : who i + 1 ∈ regionsOf K who := mem_regionsOf.2 (.inr (.inr (.inr ⟨who i, f1, f2, rfl⟩)))
  rw [f3] at hV ⊢
  rcases Bool.or_eq_true_iff.1 says with says | says
  · exact .inl (sent_port K' evs e0 (mem_regionsOf.2 (.inl rfl)) there (by omega) (by rw [eb]; exact base_acct (by omega)) says hV kp pos time back)
  · exact .inr (untouched K' eb e0 (i := who i) (by omega) (mem_regionsOf.2 (.inl rfl)) there says hV)

theorem four_first {h t : Stm} {r : Nat} (B : Began g0 g c A L D l) (e : h = .seq (must r (le 4 (at_ countAt))) t) (ran : h.eval S statements (n + 1) d g = .ok g') : 4 ≤ c := by
  subst e
  obtain ⟨m, h1, -⟩ := Res.bind_ok ran
  obtain ⟨x, y, e1, e2, le⟩ := le_held (must_ok h1).1
  cases e1
  rw [at_val, B.walked.count] at e2; cases e2
  have few := B.walked.few
  rw [lit_toNat (n := c) (by omega)] at le; exact le
end

#assert_std_axioms sent_port seal_runs post_runs sends_port
end SolanaLift.Vault
