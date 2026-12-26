-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabStep

/-!
# Sequences, branches and loops of the circuit are the program's

The rest of `Execs` (`SolanaLift.Surface.ToSlabStep`), up to every statement: `stepOf_execs`.
-/

namespace SolanaLift.Surface.ToSlab
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)

set_option autoImplicit false

variable {G : GuestMem} {K : Wit → Prop} {m : SlabLin} {s : St}

theorem good_seq {f g : Env → GuestMem → End} {e : Env} {M : GuestMem} (h : Good (seqE f g e M)) : Good (f e M) := by
  cases c : f e M with
  | next e' M' => exact .inl ⟨e', M', rfl⟩
  | done r => rw [seqE, c] at h; exact h

theorem seqE_next {f g : Env → GuestMem → End} {e e' : Env} {M M' : GuestMem} (h : f e M = .next e' M') : seqE f g e M = g e' M' := by rw [seqE, h]
theorem seqE_done {f g : Env → GuestMem → End} {e : Env} {M : GuestMem} {r : Res} (h : f e M = .done r) : seqE f g e M = .done r := by rw [seqE, h]

theorem MemIs.of_eq {cs cs' : List SlabLin} {w : Wit} {M : GuestMem} (h : MemIs G cs w M) (e : (cs'.map fun c => c.eval w) = cs.map fun c => c.eval w) :
    MemIs G cs' w M := by
  have l := congrArg List.length e
  rw [List.length_map, List.length_map] at l
  exact ⟨by rw [l]; exact h.1, by rw [e]; exact h.2⟩

/-- What is known of a witness after both parts of a sequence of which the first may have ended the program. -/
def SeqAt (G : GuestMem) (g t : SlabLin) (σ1 : Sym) (o : Option (Sym × SlabLin)) (r : End) (w : Wit) : Prop :=
  g.eval w = maskOf (Slab.top (t.eval w)) ∧
    ((Slab.top (t.eval w) = true ∧ ∃ M, r = .done (.ok M) ∧ MemIs G σ1.mem w M) ∨ (Slab.top (t.eval w) = false ∧ Post G o r w))

theorem seqX_execs {A B : Step} {f g : Env → GuestMem → End} (hA : Execs G A f) (hB : Execs G B g) : Execs G (seqX A B) (seqE f g) := by
  intro m σ s o h hi hm hσ
  obtain ⟨p, hp, h⟩ := bind_ok.mp h
  obtain ⟨ba, ra⟩ := hA hp hi hm hσ
  have xa := hA.ext hp hi hm hσ
  have hm1 := lin_bounded_mono hm xa.le
  split at h
  · rename_i e0
    cases h
    exact ⟨ba, fun e M K hK hk => (ra e M K hK hk).weaken good_seq fun w _ q => by rw [e0] at q; exact q.elim⟩
  rename_i σ1 t e0
  rw [e0] at ba ra
  obtain ⟨bσ, bt⟩ := ba
  split at h
  · rename_i c hc
    split at h
    · rename_i d
      cases h
      refine ⟨by rw [e0]; exact ⟨bσ, bt⟩, fun e M K hK hk => (ra e M K hK hk).weaken good_seq fun w _ q => ?_⟩
      rw [e0]
      have tt : Slab.top (t.eval w) = true := by rw [const?_eval hc]; exact d
      rw [Post, ite_eq_left tt] at q ⊢
      obtain ⟨M1, e1, e2⟩ := q
      exact ⟨M1, seqE_done e1, e2⟩
    · rename_i d
      obtain ⟨bb, rb⟩ := hB h xa.inv hm1 bσ
      refine ⟨bb, fun e M K hK hk => ?_⟩
      refine Runs.chain (ι := Env × GuestMem) (e, M) (K2 := fun i w => K w ∧ f e M = .next i.1 i.2 ∧ Sees G σ1 w i.1 i.2) hm hK (ra e M K hK hk)
        (fun i => rb i.1 i.2 _ (fun w w' a k => ⟨hK.mono xa.le _ _ a k.1, k.2.1, Sees.stable bσ _ _ _ _ a k.2.2⟩) fun w k => k.2.2)
        good_seq (fun w k q => ?_) fun w i _ _ k q => by rw [seqE_next k.2.1]; exact q
      have tt : ¬ Slab.top (t.eval w) = true := by rw [const?_eval hc]; exact d
      rw [Post, ite_eq_right tt] at q
      obtain ⟨e1, M1, h1, h2⟩ := q
      exact ⟨(e1, M1), ⟨k, h1, h2⟩, fun g => by rw [seqE_next h1] at g; exact g⟩
  · obtain ⟨q, hq, h⟩ := bind_ok.mp h
    obtain ⟨a1, a2, _, a4⟩ := armF_ext xa.inv hm1 bt
    obtain ⟨bb, rb⟩ := hB hq a1.inv a4 (bσ.mono a1.le)
    have xb := hB.ext hq a1.inv a4 (bσ.mono a1.le)
    have l3 := Nat.le_trans a1.le xb.le
    have both : ∀ (e : Env) (M : GuestMem) (K : Wit → Prop), Stable s.next K → (∀ w, K w → Sees G σ w e M) →
        Runs K m s q.2 (Good (seqE f g e M)) (SeqAt G (armF m t p.2).1 t σ1 q.1 (seqE f g e M)) := fun e M K hK hk => by
      let K2 : Option (Env × GuestMem) → Wit → Prop := fun i w => match i with
        | none => K w ∧ Slab.top (t.eval w) = true ∧ ∃ M1, f e M = .done (.ok M1) ∧ MemIs G σ1.mem w M1
        | some i => K w ∧ Slab.top (t.eval w) = false ∧ f e M = .next i.1 i.2 ∧ Sees G σ1 w i.1 i.2
      have st : ∀ i, Stable p.2.next (K2 i) := fun i w w' a k => by
        have ht := lin_congr bt a
        cases i with
        | none =>
          obtain ⟨k0, k1, M1, k2, k3⟩ := k
          exact ⟨hK.mono xa.le _ _ a k0, by rw [ht]; exact k1, M1, k2, k3.congr bσ.mem a⟩
        | some i => exact ⟨hK.mono xa.le _ _ a k.1, by rw [ht]; exact k.2.1, k.2.2.1, Sees.stable bσ _ _ _ _ a k.2.2.2⟩
      have h0 : Ext [] p.2 (armF m t p.2).2.2 (fun _ => True) fun w => (xorF m (armF m t p.2).2.1).eval w = m.eval w &&& maskOf (!Slab.top (t.eval w)) ∧
          (armF m t p.2).1.eval w = maskOf (Slab.top (t.eval w)) := a1.weaken (fun _ _ h => h) fun w _ q => ⟨q.2.2, q.1⟩
      refine Runs.chain (ι := Option (Env × GuestMem)) none (K2 := K2) (P2 := fun i => match i with | none => True | some i => Good (g i.1 i.2))
        (Q2 := fun i w => (armF m t p.2).1.eval w = maskOf (Slab.top (t.eval w)) ∧ match i with | none => True | some i => Post G q.1 (g i.1 i.2) w)
        hm hK (ra e M K hK hk) (fun i => ?_) good_seq (fun w k q => ?_) fun w i _ _ k q => ?_
      · cases i with
        | none =>
          exact (Runs.narrow hm1 (st none) (b := fun w => !Slab.top (t.eval w)) (p := false) (fun w k => by rw [k.2.1]; rfl) h0 xb (fun _ _ h => nomatch h)).weaken
            (fun _ h => nomatch h) fun w _ q => ⟨q.2, trivial⟩
        | some i =>
          exact (Runs.narrow hm1 (st (some i)) (b := fun w => !Slab.top (t.eval w)) (p := true) (fun w k => by rw [k.2.1]; rfl) h0
            (rb i.1 i.2 _ ((st (some i)).mono a1.le) fun w k => k.2.2.2) (fun _ k _ => k)).weaken (fun g _ => g) fun w _ q => ⟨q.2, q.1 rfl⟩
      · by_cases tt : Slab.top (t.eval w) = true
        · rw [Post, ite_eq_left tt] at q
          exact ⟨none, ⟨k, tt, q⟩, fun _ => trivial⟩
        · rw [Post, ite_eq_right tt] at q
          obtain ⟨e1, M1, h1, h2⟩ := q
          exact ⟨some (e1, M1), ⟨k, by simpa using tt, h1, h2⟩, fun g => by rw [seqE_next h1] at g; exact g⟩
      · cases i with
        | none =>
          obtain ⟨_, k1, M1, k2, k3⟩ := k
          exact ⟨q.1, .inl ⟨k1, M1, seqE_done k2, k3⟩⟩
        | some i => exact ⟨q.1, .inr ⟨k.2.1, by rw [seqE_next k.2.2.1]; exact q.2⟩⟩
    split at h
    · rename_i e1
      cases h
      refine ⟨⟨bσ.mono l3, bounded_const _ _⟩, fun e M K hK hk => (both e M K hK hk).weaken id fun w _ q => ?_⟩
      rcases q.2 with ⟨_, M1, k2, k3⟩ | ⟨_, k⟩
      · show Post G (some (σ1, _)) _ w
        rw [Post, ite_eq_left (by rw [top_const]; decide)]
        exact ⟨M1, k2, k3⟩
      · rw [e1] at k; exact k.elim
    · rename_i σ2 u e1
      rw [e1] at bb
      obtain ⟨bσ2, bu⟩ := bb
      split at h
      · rename_i hl
        cases h
        obtain ⟨m1, m2⟩ := muxMem_ext xb.inv (lin_bounded_mono a2 xb.le) (bσ.mem.mono l3) bσ2.mem hl
        obtain ⟨m3, m4⟩ := orF_yields noTables m1.inv (lin_bounded_mono bt (Nat.le_trans l3 m1.le)) (lin_bounded_mono bu m1.le)
        refine ⟨⟨⟨fun x v hv => lin_bounded_mono (bσ2.env x v hv) (Nat.le_trans m1.le m3.le), m2.mono m3.le⟩, m4⟩, fun e M K hK hk =>
          (both e M K hK hk).post (m1.andThen m3 fun w a b => And.intro a b) fun w _ q z => ?_⟩
        obtain ⟨z1, z2⟩ := z
        have z1 := z1 _ q.1
        dsimp only at z2
        show Post G (some (_, _)) _ w
        rw [Post, z2, show Slab.top (t.eval w ||| u.eval w) = (Slab.top (t.eval w) || Slab.top (u.eval w)) from BitVec.getLsbD_or]
        rcases q.2 with ⟨k1, M1, k2, k3⟩ | ⟨k1, k⟩
        · rw [k1] at z1 ⊢
          exact ⟨M1, k2, k3.of_eq z1⟩
        · rw [k1] at z1 ⊢
          rw [e1, Post] at k
          rw [Bool.false_or]
          by_cases c : Slab.top (u.eval w) = true
          · rw [ite_eq_left c] at k ⊢
            obtain ⟨M1, k2, k3⟩ := k
            exact ⟨M1, k2, k3.of_eq z1⟩
          · rw [ite_eq_right c] at k ⊢
            obtain ⟨e2, M1, k2, k3⟩ := k
            exact ⟨e2, M1, k2, k3.1, k3.2.of_eq z1⟩
      · cases h

theorem iteX_execs (F : Flat G) (L : Var → Bool) (c : C) {A B : Step} {f g : Env → GuestMem → End} (hA : Execs G A f) (hB : Execs G B g) :
    Execs G (iteX L c A B) (iteE c f g) := by
  intro m σ s o h hi hm hσ
  obtain ⟨t, ht, h⟩ := bind_ok.mp h
  have hc := fun e M K hK hk => condF_holds F (K := K) e M c ht hi hm hσ hK hk
  have b0 := hc (fun _ => 0) G (fun _ => False) (fun _ _ _ k => k) fun _ k => k.elim
  have l1 := b0.ext.le
  have hm1 := lin_bounded_mono hm l1
  split at h
  · rename_i k hk
    split at h
    · rename_i d
      obtain ⟨ba, ra⟩ := hA h b0.ext.inv hm1 (hσ.mono l1)
      refine ⟨ba, fun e M K hK hs => cond_runs (Q := Post G o.1) hm hK (hc e M K hK hs) fun p => ?_⟩
      have r := ra e M (fun w => K w ∧ Slab.top (t.1.eval w) = p) ((hK.mono l1).and b0.bounded fun z => Slab.top z = p) fun w k => hs w k.1
      cases p
      · exact r.vac fun w k => by have := k.2; rw [const?_eval hk, d] at this; cases this
      · exact r
    · rename_i d
      obtain ⟨bb, rb⟩ := hB h b0.ext.inv hm1 (hσ.mono l1)
      refine ⟨bb, fun e M K hK hs => cond_runs (Q := Post G o.1) hm hK (hc e M K hK hs) fun p => ?_⟩
      have r := rb e M (fun w => K w ∧ Slab.top (t.1.eval w) = p) ((hK.mono l1).and b0.bounded fun z => Slab.top z = p) fun w k => hs w k.1
      cases p
      · exact r
      · exact r.vac fun w k => by have := k.2; rw [const?_eval hk] at this; exact d this
  · obtain ⟨p, hp, h⟩ := bind_ok.mp h
    obtain ⟨q, hq, h⟩ := bind_ok.mp h
    obtain ⟨a1, a2, a3, a4⟩ := armF_ext b0.ext.inv hm1 b0.bounded
    have l2 := Nat.le_trans l1 a1.le
    obtain ⟨ba, ra⟩ := hA hp a1.inv a3 (hσ.mono l2)
    have xa := hA.ext hp a1.inv a3 (hσ.mono l2)
    have l3 := Nat.le_trans l2 xa.le
    obtain ⟨bb, rb⟩ := hB hq xa.inv (lin_bounded_mono a4 xa.le) (hσ.mono l3)
    have xb := hB.ext hq xa.inv (lin_bounded_mono a4 xa.le) (hσ.mono l3)
    have both : ∀ (e : Env) (M : GuestMem) (K : Wit → Prop), Stable s.next K → (∀ w, K w → Sees G σ w e M) →
        Runs K m s q.2 (Good (iteE c f g e M)) fun w => (armF m t.1 t.2).1.eval w = maskOf (Slab.top (t.1.eval w)) ∧
          (if Slab.top (t.1.eval w) then Post G p.1 (iteE c f g e M) w else Post G q.1 (iteE c f g e M) w) := fun e M K hK hs => by
      refine cond_runs (Q := fun r w => (armF m t.1 t.2).1.eval w = maskOf (Slab.top (t.1.eval w)) ∧ (if Slab.top (t.1.eval w) then Post G p.1 r w else Post G q.1 r w))
        hm hK (hc e M K hK hs) fun pb => ?_
      have K1 := (hK.mono l1).and b0.bounded fun z => Slab.top z = pb
      have first := Runs.narrow hm1 K1 (b := fun w => Slab.top (t.1.eval w)) (p := pb) (fun w k => k.2)
        (a1.weaken (fun _ _ h => h) fun w _ q => (⟨q.2.1, q.1⟩ : _ ∧ (armF m t.1 t.2).1.eval w = maskOf (Slab.top (t.1.eval w))))
        (ra e M _ (K1.mono a1.le) fun w k => hs w k.1) fun _ k _ => k
      have second := Runs.narrow (lin_bounded_mono hm l3) (K1.mono (Nat.le_trans a1.le xa.le)) (b := fun w => !Slab.top (t.1.eval w)) (p := !pb) (fun w k => congrArg _ k.2)
        (Ext.refl xa.inv fun w hw => (⟨(a1.sound w (Ext.back xa hw)).2.2, trivial⟩ : _ ∧ True))
        (rb e M _ (K1.mono (Nat.le_trans a1.le xa.le)) fun w k => hs w k.1) fun _ k _ => k
      refine (Runs.both hm1 K1 first second).weaken (fun g => ?_) fun w k q => ⟨q.1.2, ?_⟩
      · cases pb
        · exact ⟨fun e => (nomatch e), fun _ => g⟩
        · exact ⟨fun _ => g, fun e => (nomatch e)⟩
      · rw [k.2]
        cases pb
        · exact q.2.1 rfl
        · exact q.1.1 rfl
    split at h
    · rename_i e1
      cases h
      refine ⟨bb, fun e M K hK hs => (both e M K hK hs).weaken id fun w _ z => ?_⟩
      have z2 := z.2
      by_cases c : Slab.top (t.1.eval w) = true
      · rw [ite_eq_left c, e1] at z2; exact z2.elim
      · rw [ite_eq_right c] at z2; exact z2
    · rename_i x e1 e2
      cases h
      rw [e1] at ba
      refine ⟨ba.mono xb.le, fun e M K hK hs => (both e M K hK hs).weaken id fun w _ z => ?_⟩
      have z2 := z.2
      by_cases c : Slab.top (t.1.eval w) = true
      · rw [ite_eq_left c, e1] at z2; exact z2
      · rw [ite_eq_right c, e2] at z2; exact z2.elim
    · rename_i σ1 t1 σ2 t2 e1 e2
      rw [e1] at ba
      rw [e2] at bb
      obtain ⟨bσ1, bt1⟩ := ba
      obtain ⟨bσ2, bt2⟩ := bb
      split at h
      · rename_i hl
        cases h
        have bg := lin_bounded_mono a2 (Nat.le_trans xa.le xb.le)
        obtain ⟨m1, m2⟩ := muxMem_ext xb.inv bg (bσ1.mem.mono xb.le) bσ2.mem hl
        obtain ⟨m3, m4⟩ := joinEnv_ext L m1.inv (t1 := t1) (t2 := t2) (lin_bounded_mono bg m1.le) (EnvB.mono bσ1.env (Nat.le_trans xb.le m1.le)) (EnvB.mono bσ2.env m1.le)
        have bt1' := lin_bounded_mono bt1 (Nat.le_trans xb.le (Nat.le_trans m1.le m3.le))
        have bt2' := lin_bounded_mono bt2 (Nat.le_trans m1.le m3.le)
        obtain ⟨m5, m6⟩ := andF_yields noTables m3.inv (lin_bounded_mono bg (Nat.le_trans m1.le m3.le)) (bounded_xorF bt1' bt2')
        refine ⟨⟨⟨EnvB.mono m4 m5.le, m2.mono (Nat.le_trans m3.le m5.le)⟩, bounded_xorF (lin_bounded_mono bt2' m5.le) m6⟩, fun e M K hK hs =>
          (both e M K hK hs).post ((m1.andThen m3 fun w a b => And.intro a b).andThen m5 fun w a b => And.intro a b) fun w _ z y => ?_⟩
        obtain ⟨⟨y1, y2⟩, y3⟩ := y
        obtain ⟨z1, z2⟩ := z
        have y1 := y1 _ z1
        have y2 := y2 _ z1
        dsimp only at y3
        have key : (xorF t2 (andF (armF m t.1 t.2).1 (xorF t1 t2) (joinEnv L (armF m t.1 t.2).1 t1 t2 σ1.env σ2.env (muxMem (armF m t.1 t.2).1 σ1.mem σ2.mem q.2).2).2).1).eval w =
            if Slab.top (t.1.eval w) then t1.eval w else t2.eval w := by rw [xorF_eval, y3, z1, xorF_eval, mux_word]
        show Post G (some (_, _)) _ w
        rw [Post, key]
        by_cases c : Slab.top (t.1.eval w) = true
        · rw [ite_eq_left c, e1, Post] at z2
          rw [ite_eq_left c]
          rw [c] at y1 y2
          by_cases d : Slab.top (t1.eval w) = true
          · rw [ite_eq_left d] at z2 ⊢
            obtain ⟨M1, k2, k3⟩ := z2
            exact ⟨M1, k2, k3.of_eq y1⟩
          · rw [ite_eq_right d] at z2 ⊢
            obtain ⟨e', M1, k2, k3⟩ := z2
            refine ⟨e', M1, k2, fun x v hv => ?_, k3.2.of_eq y1⟩
            obtain ⟨u, u1, u2⟩ := y2 (by simpa using d) x v hv
            rw [u2]; exact k3.1 x u u1
        · rw [ite_eq_right c, e2, Post] at z2
          rw [ite_eq_right c]
          have c' : Slab.top (t.1.eval w) = false := by simpa using c
          rw [c'] at y1 y2
          by_cases d : Slab.top (t2.eval w) = true
          · rw [ite_eq_left d] at z2 ⊢
            obtain ⟨M1, k2, k3⟩ := z2
            exact ⟨M1, k2, k3.of_eq y1⟩
          · rw [ite_eq_right d] at z2 ⊢
            obtain ⟨e', M1, k2, k3⟩ := z2
            refine ⟨e', M1, k2, fun x v hv => ?_, k3.2.of_eq y1⟩
            obtain ⟨u, u1, u2⟩ := y2 (by simpa using d) x v hv
            rw [u2]; exact k3.1 x u u1
      · cases h

theorem whileX_execs (F : Flat G) (L : Var → Bool) (c : C) {B : Step} {f : Env → GuestMem → End} (hB : Execs G B f) :
    ∀ n, Execs G (whileX L c B n) (turns (fun again => iteE c (seqE f again) .next) n)
  | 0 => refuseX_execs fun _ _ => not_good_more
  | n + 1 => iteX_execs F L c (seqX_execs hB (whileX_execs F L c hB n)) skipX_execs

theorem repeatX_execs (F : Flat G) (L : Var → Bool) (c : C) {B : Step} {f : Env → GuestMem → End} (hB : Execs G B f) :
    ∀ n, Execs G (repeatX L B c n) (turns (fun again => seqE f (iteE c again .next)) n)
  | 0 => refuseX_execs fun _ _ => not_good_more
  | n + 1 => seqX_execs hB (iteX_execs F L c (repeatX_execs F L c hB n) skipX_execs)

/-- A runtime without functions. -/
def noCalls : Runtime := fun _ _ _ => none

/-- **Every statement.** -/
theorem stepOf_execs (F : Flat G) (N : Nat) : ∀ (s : S) (out : Nat), Execs G (stepOf N s out) (s.eval noCalls N)
  | .skip, _ => skipX_execs.congr fun _ _ => rfl
  | .set x a, _ => setX_execs F noCalls N x a
  | .st w b o a, _ => storeX_execs F noCalls N w b o a
  | .req c k, _ => requireX_execs F noCalls N c k
  | .seq a b, out => Execs.congr (seqX_execs (stepOf_execs F N a (b.live out)) (stepOf_execs F N b out)) fun _ _ => rfl
  | .ite c t f, out => Execs.congr (iteX_execs F _ c (stepOf_execs F N t out) (stepOf_execs F N f out)) fun _ _ => rfl
  | .while c b, _ => Execs.congr (whileX_execs F _ c (stepOf_execs F N b _) N) fun _ _ => rfl
  | .repeat b c, _ => Execs.congr (repeatX_execs F _ c (stepOf_execs F N b _) N) fun _ _ => rfl
  | .sys _ _ _, _ => fun h => nomatch h
  | .accept, _ => acceptX_execs.congr fun _ _ => rfl
  | .reject _, _ => refuseX_execs fun _ _ => not_good_fail

#assert_std_axioms stepOf_execs

end SolanaLift.Surface.ToSlab
