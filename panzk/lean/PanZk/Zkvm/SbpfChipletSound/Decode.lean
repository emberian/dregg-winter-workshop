-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.DecodeStages

/-!
# `PanZk.Zkvm.SbpfChipletSound.Decode`: a decoded cell is a function of the code

`decode_pins`: a lane of `sbpf_decode` for slot `i` that does not trap has read, at cell `dec + i`,
exactly `slotD`, a function of the slot's word, the next slot's and the control word of its
opcode. So no prover chooses the region an instruction runs in, its operands or its successor.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- What a decode lane that does not trap has read: slot `i`'s cell of the decoded table is
`slotD` of the two code words and the opcode's control word, and the chain goes on to slot
`i + 1` until the last. -/
def DecodeSpec (i nSlots codeBase tab dec : B64) (log : List (Query × Reply)) : Prop :=
  ∃ (cw cw' ct cell : Reply) (rest : List (Query × Reply)),
    log = [(.read (codeBase + i >>> 1), cw), (.read (codeBase + (i + 1#64) >>> 1), cw'),
      (.read (tab + (half cw i &&& 0xFF#64)), ct), (.read (dec + i), cell)] ++ rest ∧
    (cell.getD 0 0#64, cell.getD 1 0#64) =
      slotD (routeD (ct.getD 0 0#64) (half cw i)) (half cw i) (half cw' (i + 1#64)) i nSlots dec ∧
    ((i + 1#64).toNat < nSlots.toNat → ∃ (fuel : B64) (r : Reply),
      rest = [(.call (BitVec.ofNat 64 rDecode) (i + 1#64) nSlots fuel [codeBase, tab, dec], r)])

section
variable {V : Nat → B64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem wp_fetchW {cb tb i : W .u64} (hc : cb.id < n) (ht : tb.id < n) (hi : i.id < n) :
    SemWP V g true n es (fetchW cb tb i) (fun o n' es' =>
      n < n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n') ∧ ∃ cw cw' ct : Reply,
        es'.log = es.log ++ [(.read (V cb.id + V i.id >>> 1), cw), (.read (V cb.id + (V i.id + 1#64) >>> 1), cw'),
          (.read (V tb.id + (half cw (V i.id) &&& 0xFF#64)), ct)] ∧
        V o.1.id = V i.id + 1#64 ∧ V o.2.1.id = ct.getD 0 0#64 ∧ V o.2.2.1.id = half cw (V i.id) ∧
        V o.2.2.2.id = half cw' (V i.id + 1#64)) := by
  unfold fetchW
  refine (wp_addKW (a := i) (by omega)).step ?_; intro i1 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_slotW (cb := cb) (j := i) (by omega) (by omega)).step ?_; intro raw n2 e2 _ ⟨a2, b2, cw, l2, v2⟩
  refine (wp_slotW (cb := cb) (j := i1) (by omega) (by omega)).step ?_; intro raw2 n3 e3 _ ⟨a3, b3, cw', l3, v3⟩
  refine (wp_constW _).step ?_; intro kf n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_andW (a := raw) (b := kf) (by omega) (by omega)).step ?_; intro op n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_addW (a := tb) (b := op) (by omega) (by omega)).step ?_; intro tp n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_consReadW (p := tp.toConsPtr) b6).step ?_
  intro ⟨ctl, junk⟩ n7 e7 _ ⟨a7, b7, _, h7, _⟩
  obtain ⟨l7, v7, _⟩ := h7 rfl
  dsimp only at b7 v7 ⊢
  have hp : V tp.toConsPtr.id = V tb.id + (half cw (V i.id) &&& 0xFF#64) := by
    show V tp.id = _; rw [v6, v5, v4, v2]
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, b7, by dsimp only; omega, by dsimp only; omega⟩, cw, cw',
    e6.reply, ?_, v1, v7, v2, by rw [v3, v1]⟩
  rw [l7, l6, l5, l4, l3, l2, l1, hp, v1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem wp_buildW {ctl raw raw2 i nn dec : W .u64} (h1 : ctl.id < n) (h2 : raw.id < n) (h3 : raw2.id < n)
    (h4 : i.id < n) (h5 : nn.id < n) (h6 : dec.id < n) :
    SemWP V g gVal n es (buildW ctl raw raw2 i nn dec) (fun o n' es' =>
      n < n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧ es'.log = es.log ∧
      (V o.1.id, V o.2.id) = slotD (V ctl.id) (V raw.id) (V raw2.id) (V i.id) (V nn.id) (V dec.id)) := by
  unfold buildW
  refine (wp_fieldsW (by omega) (by omega)).step ?_
  intro ⟨dst, sr, aReg, a, y⟩ n8 e8 _ ⟨a8, ⟨p1, p2, p3, p4, p5⟩, l8, v8⟩
  dsimp only at p1 p2 p3 p4 p5 v8 ⊢
  refine (wp_immW (raw := raw) (raw2 := raw2) (by omega) (by omega) (by omega)).step ?_; intro imm n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_targetW (raw := raw) (i := i) (dec := dec) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨fall, to, jumps, hi⟩ n10 e10 _ ⟨a10, ⟨q1, q2, q3, q4⟩, l10, r1, r2, r3, r4⟩
  dsimp only at q1 q2 q3 q4 r1 r2 r3 r4 ⊢
  refine (wp_badSlotW (raw := raw) (raw2 := raw2) (nn := nn) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) r3 (V a.id) (V y.id) (V hi.id)).step ?_
  intro bad n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_constW _).step ?_; intro km n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_andW (a := ctl) (b := km) (by omega) (by omega)).step ?_; intro keep n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_xorW (a := keep) (b := a) (by omega) (by omega)).step ?_; intro t1 n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_shlW (a := y) (by omega)).step ?_; intro y4 n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_xorW (a := t1) (b := y4) (by omega) (by omega)).step ?_; intro t2 n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_shlW (a := hi) (by omega)).step ?_; intro h32 n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_xorW (a := t2) (b := h32) (by omega) (by omega)).step ?_; intro good n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_constW _).step ?_; intro no n19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro d n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨b20, by dsimp only; omega⟩,
    by rw [l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8], ?_⟩
  have ht : (⟨V fall.id, V to.id, (tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id)).jumps, V hi.id⟩ : Tgt) =
      tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id) := by rw [r1, r2, r4]
  have hya : V a.id = (flds (V ctl.id) (V raw.id)).a := by rw [← v8]
  have hyy : V y.id = (flds (V ctl.id) (V raw.id)).y := by rw [← v8]
  refine Prod.ext ?_ v9
  dsimp only
  rw [v20, v11, maskOf_getLsbD_zero, v8, ht, v19, v18, v17, v16, v15, v14, v13, v12, hya, hyy, r4]
  rfl

/-- The end of a chain's lane: it calls the next lane when `more` holds, and nothing otherwise. -/
theorem wp_chainEnd {more : W .mask} {self a0 a1 : W .u64} {carry : List (W .u64)} {b : Bool}
    (hm : more.id < n) (hs : self.id < n) (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n)
    (hb : (V more.id).getLsbD 0 = b) :
    SemWP V g true n es (ifW more (callNextW self a0 a1 carry) (constW 0#64)) (fun _ _ es' =>
      ∃ rest, es'.log = es.log ++ rest ∧ (b = true → ∃ (fuel : B64) (r : Reply),
        rest = [(.call (V self.id) (V a0.id) (V a1.id) fuel (carry.map fun w => V w.id), r)])) := by
  unfold ifW
  refine (wp_notW (a := more) hm).step ?_; intro nc n1 e1 _ ⟨a1', b1, l1, _⟩
  refine wp_withGuard_bind (cond := more) (by omega) (fun g1 m1 s1 u1 w1 lg1 => ?_)
  refine (wp_callNextW (callee := self) (a0 := a0) (a1 := a1) (by omega) (by omega) (by omega)
    (fun w hw => Nat.lt_trans (hc w hw) (by omega))).weaken ?_
  intro r m2 s2 _ ⟨a2, b2, ht, hf⟩
  refine wp_withGuard_bind (cond := nc) (by omega) (fun g2 m3 s3 u3 w3 lg3 => ?_)
  refine (wp_constW _).weaken ?_; intro zz m4 s4 _ ⟨a4, b4, l4, _⟩
  refine (wp_muxW (c := more) (t := r) (f := zz) (by omega) (by omega) b4).weaken ?_
  intro w m5 s5 _ ⟨_, _, l5, _⟩
  cases b with
  | true =>
    obtain ⟨rep, lr, _⟩ := ht (by rw [hb]; rfl)
    exact ⟨_, by rw [l5, l4, lg3, lr, lg1, l1], fun _ => ⟨s1.fuel, rep, rfl⟩⟩
  | false =>
    obtain ⟨lr, _⟩ := hf (by rw [hb]; rfl)
    exact ⟨[], by rw [l5, l4, lg3, lr, lg1, l1, List.append_nil], fun h => nomatch h⟩

theorem decode_wp {i nSlots codeBase tab dec : B64} (h0 : V 0 = i) (h1 : V 1 = nSlots)
    (hcb : V 2 = codeBase) (htb : V 3 = tab) (hdc : V 4 = dec) (hl : es.log = []) :
    SemWP V ⟨5⟩ true 6 es decodeProg (fun _ _ es' => DecodeSpec i nSlots codeBase tab dec es'.log) := by
  unfold decodeProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (wp_fetchW (cb := ⟨2⟩) (tb := ⟨3⟩) (i := ⟨0⟩) (by decide) (by decide) (by decide)).step ?_
  intro ⟨i1, ctl, raw, raw2⟩ n1 e1 _ ⟨a1, ⟨b0, p1, p2, p3⟩, cw, cw', ct, l1, v0, x1, x2, x3⟩
  dsimp only at b0 p1 p2 p3 l1 v0 x1 x2 x3 ⊢
  refine (wp_routeW (ctl := ctl) (raw := raw) p1 p2).step ?_
  intro ctl' nr er _ ⟨ar, br, lr', vr⟩
  rw [x1, x2] at vr
  refine (wp_buildW (ctl := ctl') (raw := raw) (raw2 := raw2) (i := ⟨0⟩) (nn := ⟨1⟩) (dec := ⟨4⟩) br (Nat.lt_trans p2 ar)
    (Nat.lt_trans p3 ar) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro ⟨d, imm⟩ n2 e2 _ ⟨a2, ⟨b2, c2⟩, l2, v2⟩
  dsimp only at b2 c2 v2 ⊢
  refine (wp_addW (a := ⟨4⟩) (b := ⟨0⟩) (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro cp n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_consReadW (p := cp.toConsPtr) b3).step ?_
  intro ⟨d1, imm1⟩ n4 e4 _ ⟨a4, b4, c4, h4, _⟩
  obtain ⟨l4, x4, y4⟩ := h4 rfl
  dsimp only at b4 c4 x4 y4 ⊢
  refine (wp_requireEqW (a := d) (b := d1) (by omega) (by omega)).step ?_; intro _ n5 e5 _ ⟨a5, l5, v5⟩
  refine (wp_requireEqW (a := imm) (b := imm1) (by omega) (by omega)).step ?_; intro _ n6 e6 _ ⟨a6, l6, v6⟩
  refine (wp_ltW (a := i1) (b := ⟨1⟩) (by omega) (by dsimp only; omega)).step ?_; intro more n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_constW _).step ?_; intro self n9 e9 _ ⟨a9, b9, l9, v9⟩
  have hi1 : V i1.id = i + 1#64 := v0.trans (by rw [h0])
  have e1' : V d.id = V d1.id := v5 rfl
  have e2' : V imm.id = V imm1.id := v6 rfl
  have hcp : V cp.toConsPtr.id = dec + i := v3.trans (by rw [h0, hdc])
  have hslot : (e3.reply.getD 0 0#64, e3.reply.getD 1 0#64) =
      slotD (routeD (ct.getD 0 0#64) (half cw i)) (half cw i) (half cw' (i + 1#64)) i nSlots dec := by
    rw [← x4, ← y4, ← e1', ← e2', v2, vr, x2, x3, h0, h1, hdc]
  have hlog : e9.log = [(.read (codeBase + i >>> 1), cw), (.read (codeBase + (i + 1#64) >>> 1), cw'),
      (.read (tab + (half cw i &&& 0xFF#64)), ct), (.read (dec + i), e3.reply)] := by
    rw [l9, l8, l6, l5, l4, l3, l2, lr', l1, hl, hcp, h0, hcb, htb]
    simp only [List.nil_append, List.cons_append]
  have hbit : (V more.id).getLsbD 0 = decide ((i + 1#64).toNat < nSlots.toNat) := by
    rw [v8, maskOf_getLsbD_zero, hi1, h1]
  have g1 : more.id < n9 := by omega
  have g2 : i1.id < n9 := by omega
  have g3 : (⟨1⟩ : W .u64).id < n9 := by show 1 < n9; omega
  refine (wp_chainEnd (carry := [⟨2 + 0⟩, ⟨2 + 1⟩, ⟨2 + 2⟩]) g1 b9 g2 g3 ?_ hbit).weaken ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h <;> subst h
    · show 2 + 0 < n9; omega
    · show 2 + 1 < n9; omega
    · show 2 + 2 < n9; omega
  intro _ _ es' _ ⟨rest, lr, hr⟩
  refine ⟨cw, cw', ct, e3.reply, rest, by rw [lr, hlog], hslot, fun hlt => ?_⟩
  obtain ⟨fuel, r, hrest⟩ := hr (by simpa using hlt)
  refine ⟨fuel, r, ?_⟩
  rw [hrest, v9, hi1, h1]
  simp only [List.map_cons, List.map_nil]
  rw [show V (2 + 0) = codeBase from hcb, show V (2 + 1) = tab from htb, show V (2 + 2) = dec from hdc]

end

/-- **Slot `i`'s decoded cell is `slotD`.** -/
theorem decode_pins (i nSlots codeBase tab dec fuel : B64) (rs : List Reply)
    (hok : (evalSrc (SemM.regionC rDecode "sbpf_decode" 1 3 decodeProg) i nSlots fuel [codeBase, tab, dec] rs).status
      = 0#64) :
    DecodeSpec i nSlots codeBase tab dec
      (evalSrc (SemM.regionC rDecode "sbpf_decode" 1 3 decodeProg) i nSlots fuel [codeBase, tab, dec] rs).log :=
  (SemM.evalSrcC_wp rDecode "sbpf_decode" 1 3 decodeProg i nSlots fuel [codeBase, tab, dec] rfl rs
    (fun _ log => DecodeSpec i nSlots codeBase tab dec log)
    (fun _ _ h0 h1 hc hl => decode_wp h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) hl) hok).2

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.decode_pins
