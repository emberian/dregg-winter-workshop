-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanSound
import SolanaLift.Vault.CleanTag

/-!
# The scan of a handler goes through its calls

`invoked_ok`: a transfer, the creation of an account, and a call of a token program, as `Calls` has them. `scan_ok`: every statement. `ends_ok`: from the walk of
the accounts to the handler's end.
-/

namespace SolanaLift.Vault.AccountScan
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean

set_option autoImplicit false
set_option maxRecDepth 4000

variable {Γ : Ctx} {P : Asked} {s s' t : St} {m m' : GuestMem}

/-! ## Calls -/

theorem Core.ptr_says (C : Core P Γ s m) {p j o : Nat} (e : cellAt s.cells .b8 p = some (.ptr j o)) : Says m .b8 p (.ofNat (Γ.A j + o)) := fun _ l => (C.cell e l).2.2

/-- The place of an account's header, its key and what is said of it, as they are laid out for an invocation. -/
structure LaidOut (Γ : Ctx) (m : GuestMem) (i j : Nat) : Prop where
  lt : j < Γ.c
  key : Says m .b8 (metasAt + 16 * i) (.ofNat (Γ.A j + aKey))
  info : Says m .b8 (infosAt + 56 * i) (.ofNat (Γ.A j + aKey)) ∧ Says m .b8 (infosAt + 56 * i + 8) (.ofNat (Γ.A j + aLamports)) ∧ Says m .b8 (infosAt + 56 * i + 24) (.ofNat (Γ.A j + aData)) ∧
    Says m .b8 (infosAt + 56 * i + 32) (.ofNat (Γ.A j + aOwner))
  len : ∀ x, wd m (infosAt + 56 * i + 16) = some x → wd m (Γ.A j + aLen) = some x

theorem named_ok (C : Core P Γ s m) {i j : Nat} (h : named s i = some j) : LaidOut Γ m i j := by
  unfold named at h
  dsimp only at h
  split at h
  · rename_i j' o e
    split at h
    · rename_i q
      cases h
      obtain ⟨rfl, a, b, c, d, f⟩ := q
      obtain ⟨x, hx⟩ := C.cell_there e
      exact ⟨(C.cell e hx).1, C.ptr_says e, ⟨C.ptr_says a, C.ptr_says b, C.ptr_says d, C.ptr_says f⟩, fun x hx => (C.cell c hx).2⟩
    · cases h
  · cases h

theorem low_byte0 : lowOf .b1 0 = 0 := by decide +kernel
theorem low_byte1 : lowOf .b1 1 = 1 := by decide +kernel
theorem low_tag2 : lowOf .b4 2 = 2 := by decide +kernel
theorem low_tag13 : lowOf .b4 13 = 13 := by decide +kernel
theorem low_tags {x : UInt64} (h : x ∈ tags) : lowOf .b1 x = x := by
  simp only [tags, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem flag_says (C : Core P Γ s m) {p : Nat} {v : UInt64} (h : flag s p v = true) : Says m .b1 p (lowOf .b1 v) := fun _ l => C.cell (of_decide_eq_true h) l

/-- What follows a call that leaves zero. -/
theorem sys_ran {S : Runtime} {fs : List Stm} {k d : Nat} {name : UInt32} {args : List E} (r : (Stm.sys name args).eval S fs (k + 1) d m = .ok m') : ∃ vs, vals m args = some vs ∧ S name vs m = some (0, m') := by
  have r := Res.of_ok r
  simp only [Option.bind_eq_some_iff] at r
  obtain ⟨vs, hv, ⟨x, u⟩, e, r⟩ := r
  dsimp only at r
  split at r
  · rename_i z; cases r; subst z; exact ⟨vs, hv, e⟩
  · cases r

theorem apart_of (F : Fits P Γ) {j k : Nat} (hj : j < Γ.c) (hk : k < Γ.c) (ne : Γ.A j ≠ Γ.A k) : Apart (Γ.A j) (Γ.A k) := by
  have := span_ge (Γ.L j); have := span_ge (Γ.L k); have l3 := least_eq; have a5 := aData_eq
  unfold Apart
  rcases F.walk.walk.apart j k hj hk with ⟨e, -⟩ | e | e
  · exact absurd e ne
  · left; omega
  · right; omega

theorem place_word (j o k : Nat) : place Γ (j, o, some k) = (Γ.A j + o, k) := rfl

/-- The owner of the watched account is watched. -/
theorem owner_fixed (F : Fits P Γ) (C : Core P Γ s m) (on : Γ.on) {j : Nat} (hj : j < 4) : wd m (Γ.A Γ.i + (aOwner + 8 * j)) = wd Γ.g (Γ.A Γ.i + (aOwner + 8 * j)) := by
  have sd := F.sound
  simp only [Asked.sound, Bool.and_eq_true] at sd
  have a := aOwner_eq; have b := least_eq
  exact has_ok F C on sd.1.1.1.1.1.2 (by omega) (by omega) (by omega)

theorem token_ok_ (F : Fits P Γ) (H : Calls Γ.S) (I : Inv P Γ s m) {N : Nat} {l : List (List Part)} (hN : N ≤ 4) {k : List UInt64} (hk : k ∈ Crossing.tokenKeys) {q : Nat}
    (w0 : Says m .b8 ixAt (.ofNat q)) (wk : ∀ j, j < 4 → Says m .b8 (q + 8 * j) (k.getD j 0)) (w1 : Says m .b8 (ixAt + 8) (.ofNat metasAt)) (w2 : Says m .b8 (ixAt + 16) (.ofNat N)) (w3 : Says m .b8 (ixAt + 24) (.ofNat ixData))
    {tg : UInt64} (ht : tg ∈ tags) (wt : Says m .b1 ixData tg) (hl : (List.range N).mapM (tokenPart s) = some l)
    (h : write P s [(infosAt, 56 * N)] l.flatten = some s') {sg kk : UInt64} (run : Γ.S sysInvoke [.ofNat ixAt, .ofNat infosAt, .ofNat N, sg, kk] m = some (0, m')) : Inv P Γ s' m' := by
  have C := I.core
  have each : ∀ i, ∃ x : Nat × Bool, i < N → LaidOut Γ m i x.1 ∧ Says m .b1 (metasAt + 16 * i + 8) (if x.2 then 1 else 0) ∧ ∃ out ∈ l, tokenPart s i = some out ∧ (x.2 = true → out = [(x.1, aLamports, some 8), (x.1, aData, none)]) := fun i => by
    by_cases hi : i < N
    · obtain ⟨out, ho, e⟩ := mapM_each hl i (List.mem_range.2 hi)
      have e0 := e
      unfold tokenPart at e
      obtain ⟨j, hj, e⟩ := Option.bind_eq_some_iff.1 e
      have L := named_ok C hj
      split at e
      · rename_i f
        cases e
        exact ⟨(j, true), fun _ => ⟨L, by have := flag_says C f; rw [low_byte1] at this; exact this, _, ho, e0, fun _ => rfl⟩⟩
      · split at e
        · rename_i f
          cases e
          exact ⟨(j, false), fun _ => ⟨L, by have := flag_says C f; rw [low_byte0] at this; exact this, _, ho, e0, fun h => by cases h⟩⟩
        · cases e
    · exact ⟨(0, false), fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
  let L : Nat → Nat := fun i => num m (Γ.A (f i).1 + aLen)
  have listed : ∀ i, i < N → Listed m metasAt infosAt i (Γ.A (f i).1) (f i).2 (L i) := fun i hi => by
    obtain ⟨a, b, -⟩ := hf i hi
    have := F.low a.lt; have := F.small a.lt
    refine ⟨⟨by omega, by omega⟩, a.key, b, a.info, fun x hx => ?_, fun x hx => ?_⟩
    · show x = .ofNat (num m _); rw [num_of (a.len x hx), UInt64.ofNat_toNat]
    · show x = .ofNat (num m _); rw [num_of hx, UInt64.ofNat_toNat]
  have io : heap ≤ infosAt ∧ infosAt + 56 * N ≤ input := by
    have a : infosAt = heap + 616 := rfl; have b : input = heap + 2 ^ 32 := rfl; omega
  have K : Keeps ((infosAt, 56 * N) :: (List.range N).flatMap fun i => if (f i).2 then [(Γ.A (f i).1 + aLamports, 8), (Γ.A (f i).1 + aData, L i)] else []) m m' := by
    have old : tg ∈ tokenTags ∨ tg ∈ [(12 : UInt64), 21] := by
      simp only [tags, tokenTags, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h | h | h <;> simp [h]
    rcases old with old | old
    · exact H.system.token C.flat io hk ⟨q, w0, wk⟩ w1 w2 w3 wt old listed run
    · exact H.token C.flat io hk ⟨q, w0, wk⟩ w1 w2 w3 wt old listed run
  have lt : ∀ j o n, (j, o, n) ∈ l.flatten → j < Γ.c := fun j o n hm => by
    obtain ⟨out, ho, hm⟩ := List.mem_flatten.1 hm
    obtain ⟨i, hi, e⟩ := mapM_mem hl out ho
    have hi := List.mem_range.1 hi
    unfold tokenPart at e
    obtain ⟨j', hj, e⟩ := Option.bind_eq_some_iff.1 e
    have L := named_ok C hj
    split at e
    · cases e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> exact L.lt
    · split at e <;> cases e
      cases hm
  refine (write_ok F I h lt (K.widen fun w hw => ?_)).1
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨i, hi, hw⟩ := List.mem_flatMap.1 hw
    split at hw
    · rename_i wr
      obtain ⟨a, -, out, ho, -, e⟩ := hf i (List.mem_range.1 hi)
      have e := e wr
      subst e
      have mem : ∀ x, x ∈ ([((f i).1, aLamports, some 8), ((f i).1, aData, none)] : List Part) → place Γ x ∈ (infosAt, 56 * N) :: l.flatten.map (place Γ) := fun x hx =>
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨_, ho, hx⟩, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
      · refine ⟨_, mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Nat.le_refl _, ?_⟩
        have : L i ≤ Γ.L (f i).1 + growth := by
          show num m _ ≤ _
          cases e : wd m (Γ.A (f i).1 + aLen) with
          | none => unfold num; rw [e]; exact Nat.zero_le _
          | some x => rw [num_of e]; exact C.ext _ a.lt x e
        simp only [place, span]; omega
    · cases hw

theorem transfer_ok_ (F : Fits P Γ) (H : Calls Γ.S) (O : P.ours = false → OwnersPay Γ.S) (I : Inv P Γ s m) {p t : Nat} {q : Nat} (w0 : Says m .b8 ixAt (.ofNat q)) (wk : ∀ j, j < 4 → Says m .b8 (q + 8 * j) 0) (w1 : Says m .b8 (ixAt + 8) (.ofNat metasAt))
    (w2 : Says m .b8 (ixAt + 16) 2) (w3 : Says m .b8 (ixAt + 24) (.ofNat ixData)) (w4 : Says m .b8 (ixAt + 32) 12) (wt : Says m .b4 ixData 2) (lp : LaidOut Γ m 0 p) (lt : LaidOut Γ m 1 t)
    (f1 : Says m .b1 (metasAt + 8) 1) (f2 : Says m .b1 (metasAt + 9) 1) (f3 : Says m .b1 (metasAt + 24) 1) (f4 : Says m .b1 (metasAt + 25) 0) (ne : Γ.A p ≠ Γ.A t) (pays : s.no.contains p = true ∨ P.ours = false)
    (h : (if s.no.contains t then (if s.no.contains p then write P s [(infosAt, 112)] [(p, aLamports, some 8), (t, aLamports, some 8)]
            else if misses P s [(p, aLamports, some 8), (t, aLamports, some 8)] then some (s.after P [(infosAt, 112)] [(p, aLamports, some 8), (t, aLamports, some 8)]) else none)
          else if P.self = some t ∧ cellAt s.cells .b8 (ixData + 4) = some P.amt ∧ s.lam = .same ∧ misses P s [(p, aLamports, some 8), (t, aLamports, some 8)] = true then
            some { s.after P [(infosAt, 112)] [(p, aLamports, some 8), (t, aLamports, some 8)] with lam := .plus } else none) = some s')
    {sg kk : UInt64} (run : Γ.S sysInvoke [.ofNat ixAt, .ofNat infosAt, 2, sg, kk] m = some (0, m')) : Inv P Γ s' m' := by
  have C := I.core
  have nm : ∀ {i j : Nat} {sn : UInt64}, LaidOut Γ m i j → Says m .b1 (metasAt + 16 * i + 8) 1 → Says m .b1 (metasAt + 16 * i + 9) sn → Named m metasAt infosAt i (Γ.A j) sn := fun {i j sn} L a b => by
    have := F.low L.lt; have := F.small L.lt
    refine ⟨⟨by omega, by omega⟩, L.key, a, b, L.info, .ofNat (num m (Γ.A j + aLen)), fun x hx => ?_, fun x hx => ?_⟩
    · rw [num_of (L.len x hx), UInt64.ofNat_toNat]
    · rw [num_of hx, UInt64.ofNat_toNat]
  let y : UInt64 := (wd m (ixData + 4)).getD 0
  have sy : Says m .b8 (ixData + 4) y := fun x hx => by show x = (wd m (ixData + 4)).getD 0; rw [show wd m (ixData + 4) = some x from hx]; rfl
  obtain ⟨⟨a, b, m1, m2, m3, m4, m5, m6⟩, K⟩ := H.system.transfer (n := y) C.flat ⟨by decide, by decide⟩ ⟨⟨q, w0, wk⟩, w1, w2, w3, w4⟩ (nm lp f1 f2) (nm lt f3 f4) (apart_of F lp.lt lt.lt ne) wt sy run
  have lt_ : ∀ j o n, (j, o, n) ∈ ([(p, aLamports, some 8), (t, aLamports, some 8)] : List Part) → j < Γ.c := fun j o n hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e
    · exact lp.lt
    · exact lt.lt
  split at h
  · rename_i nt
    split at h
    · exact (write_ok F I h lt_ K).1
    rename_i np
    split at h
    rotate_left
    · cases h
    rename_i ms
    cases h
    have ou := pays.resolve_left np
    have W : Writes Γ [(infosAt, 112)] [(p, aLamports, some 8), (t, aLamports, some 8)] m m' := ⟨K, by decide +kernel, fun j o n hm => ⟨lt_ _ _ _ hm, (misses_ok ms hm).1, (misses_ok ms hm).2.1⟩⟩
    refine ⟨C.missed F W ms (same_lengths F C W rfl), fun on => (I.track on).same ?_ ?_ rfl rfl rfl rfl⟩
    · exact W.word F C F.here .b8 (by decide) fun k o' n' hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with e | e <;> cases e <;> exact .inr (by decide)
    · have nt := C.no on _ (List.contains_iff_mem.mp nt) lt.lt
      by_cases e : Γ.A p = Γ.A Γ.i
      · by_cases y0 : y = 0
        · rw [← e, m1, m5, y0, UInt64.sub_zero]
        · have z := (O ou).transfer C.flat ⟨by decide, by decide⟩ ⟨⟨q, w0, wk⟩, w1, w2, w3, w4⟩ (nm lp f1 f2) (nm lt f3 f4) (apart_of F lp.lt lt.lt ne) wt sy run y0
          refine absurd (fun j hj => ?_) ((F.alien ou on).2 [0, 0, 0, 0] List.mem_cons_self)
          rw [← owner_fixed F C on hj, ← e, z j hj]
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
      · exact W.word F C F.here .b8 (by decide) fun k o' n' hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with e' | e' <;> cases e'
          · exact .inl fun h => e h.symm
          · exact .inl nt.symm
  · split at h
    · rename_i q
      cases h
      obtain ⟨se, am, ls, ms⟩ := q
      have W : Writes Γ [(infosAt, 112)] [(p, aLamports, some 8), (t, aLamports, some 8)] m m' := ⟨K, by decide +kernel, fun j o n hm => ⟨lt_ _ _ _ hm, (misses_ok ms hm).1, (misses_ok ms hm).2.1⟩⟩
      obtain ⟨on, -, se⟩ := F.self _ se
      have rs : wd m' (Γ.A Γ.i + resAt) = wd m (Γ.A Γ.i + resAt) := W.word F C F.here .b8 (by decide) fun k o' n' hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with e | e <;> cases e <;> exact .inr (by decide)
      have rn : num m' (Γ.A Γ.i + resAt) = num m (Γ.A Γ.i + resAt) := by unfold num; rw [rs]
      have stable := (by have sd := F.sound; simp only [Asked.sound, Bool.and_eq_true] at sd; exact sd.1.1.1.1.1.1 : P.amt.stable = true)
      have yn : y = Γ.n := by
        obtain ⟨z, hz⟩ := C.cell_there am
        rw [← sy z hz]; exact F.amt z (HV.ok_stable stable (C.cell am hz))
      have T := I.track on
      have tl := T.lam
      rw [ls] at tl
      have tl : num m (Γ.A Γ.i + aLamports) = num Γ.g (Γ.A Γ.i + aLamports) := tl
      have now : num m' (Γ.A Γ.i + aLamports) = num m (Γ.A Γ.i + aLamports) + Γ.n.toNat := by
        rw [← se, num_of m2, num_of m6, UInt64.toNat_add, yn]; rw [yn] at m4; omega
      refine ⟨{ C.missed F W ms (same_lengths F C W rfl) with }, fun _ => ⟨by show Q.rel _ _ _ s.res; rw [rn]; exact T.res, ?_, T.zero, fun h => (T.covered h).imp id fun ⟨per, h1, h2⟩ => ⟨per, h1, by rw [rn, now]; omega⟩⟩⟩
      show _ = _ + _
      rw [now, tl]
    · cases h

/-- The accounts that a creation writes, for one that is not the watched account. -/
theorem made_ok (F : Fits P Γ) (I : Inv P Γ s m) {hw : List (Nat × Nat)} {aw : List Part} {t B : Nat} (tc : t < Γ.c) (nt : t ∈ s.no) (hh : inHeap_ hw = true) (lt : ∀ j o n, (j, o, n) ∈ aw → j < Γ.c)
    (K : Keeps (hw ++ aw.map (place Γ)) m m') (ms : misses P s aw = true) (small : B ≤ growth) {sp : UInt64} (hs : wd m' (Γ.A t + aLen) = some sp) (hB : sp.toNat ≤ B)
    (rest : ∀ j o n, (j, o, n) ∈ aw → j = t ∨ (o = aLamports ∧ n = some 8)) (lam : Γ.on → num m' (Γ.A Γ.i + aLamports) = num m (Γ.A Γ.i + aLamports)) : Inv P Γ (s.after P hw aw) m' := by
  have C := I.core
  have W : Writes Γ hw aw m m' := ⟨K, hh, fun j o n hm => ⟨lt _ _ _ hm, (misses_ok ms hm).1, (misses_ok ms hm).2.1⟩⟩
  have rs : Γ.on → wd m' (Γ.A Γ.i + resAt) = wd m (Γ.A Γ.i + resAt) := fun on => W.word F C F.here .b8 (by decide) fun k o' n' hk => by
    rcases rest _ _ _ hk with rfl | ⟨rfl, rfl⟩
    · exact .inl (C.no on _ nt tc).symm
    · exact .inr (by decide)
  have rn : Γ.on → num m' (Γ.A Γ.i + resAt) = num m (Γ.A Γ.i + resAt) := fun on => by unfold num; rw [rs on]
  refine ⟨C.missed F W ms fun j hj x hx => ?_, fun on => ⟨by show Q.rel _ _ _ s.res; rw [rn on]; exact (I.track on).res, by show Q.rel _ _ _ s.lam; rw [lam on]; exact (I.track on).lam, (I.track on).zero, fun h => ((I.track on).covered h).imp id fun ⟨per, h1, h2⟩ => ⟨per, h1, by rw [rn on, lam on]; exact h2⟩⟩⟩
  by_cases e : Γ.A j = Γ.A t
  · rw [e, hs] at hx; cases hx; omega
  · refine C.ext j hj x ?_
    rw [← hx]
    refine (W.word F C hj .b8 (by decide) fun k o' n' hk => ?_).symm
    rcases rest _ _ _ hk with rfl | ⟨rfl, rfl⟩
    · exact .inl e
    · exact .inr (by decide)

theorem invoked_ok (F : Fits P Γ) (H : Calls Γ.S) (O : P.ours = false → OwnersPay Γ.S) (I : Inv P Γ s m) {args : List E} (h : invoked_ P s args = some s') {vs : List UInt64} (hv : vals m args = some vs)
    (run : Γ.S sysInvoke vs m = some (0, m')) : Inv P Γ s' m' := by
  have C := I.core
  unfold invoked_ at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i a b n sg kk
  split at h
  rotate_left
  · cases h
  rename_i N q e1 e2
  split at h
  rotate_left
  · cases h
  rename_i c
  obtain ⟨rfl, rfl, c1, c2, c3, c4⟩ := c
  obtain ⟨sg', kk', rfl⟩ : ∃ a b, vs = [.ofNat ixAt, .ofNat infosAt, N, a, b] := by
    obtain ⟨x, hx, r⟩ := Option.bind_eq_some_iff.mp hv
    cases hx
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨y, hy, r⟩ := Option.bind_eq_some_iff.mp hb
    cases hy
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨x, y, z, hx, rfl⟩ := Tag.args3 hc
    exact ⟨y, z, by rw [show x = N from abs_ok F C e1 hx]⟩
  have hp : heap = 12884901888 := rfl
  have hix : ixAt = heap + 512 := rfl
  have hme : metasAt = heap + 552 := rfl
  have hda : ixData = heap + 848 := rfl
  have w0 : Says m .b8 ixAt (.ofNat q.toNat) := by rw [UInt64.ofNat_toNat]; exact C.says e2
  have w1 := C.says c1
  have w2 := C.says c2
  have w3 := C.says c3
  have nm : ∀ {i j : Nat} {sn : UInt64}, LaidOut Γ m i j → Says m .b1 (metasAt + 16 * i + 8) 1 → Says m .b1 (metasAt + 16 * i + 9) sn → Named m metasAt infosAt i (Γ.A j) sn := fun {i j sn} L a b => by
    have := F.low L.lt; have := F.small L.lt
    refine ⟨⟨by omega, by omega⟩, L.key, a, b, L.info, .ofNat (num m (Γ.A j + aLen)), fun x hx => ?_, fun x hx => ?_⟩
    · rw [num_of (L.len x hx), UInt64.ofNat_toNat]
    · rw [num_of hx, UInt64.ofNat_toNat]
  split at h
  · rename_i ky
    have wk : ∀ j, j < 4 → Says m .b8 (q.toNat + 8 * j) 0 := fun j hj => by
      have := C.says (of_decide_eq_true (List.all_eq_true.mp ky j (List.mem_range.2 hj)))
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact this
    split at h
    · rename_i t2
      obtain ⟨rfl, t2, t3⟩ := t2
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp', t, ht', h⟩ := h
      split at h
      rotate_left
      · cases h
      rename_i f
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at f
      obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := f
      have lp := named_ok C hp'
      have lt := named_ok C ht'
      exact transfer_ok_ F H O I w0 wk w1 w2 w3 (C.says t3) (fun x l => (C.cell t2 l).trans low_tag2) lp lt (by have := flag_says C f1; rwa [low_byte1] at this) (by have := flag_says C f2; rwa [low_byte1] at this)
        (by have := flag_says C f3; rwa [low_byte1] at this) (by have := flag_says C f4; rwa [low_byte0] at this) (distinct_ok F C lp.lt lt.lt f5) (f6.imp id And.left) h run
    · split at h
      rotate_left
      · cases h
      rename_i t2
      obtain ⟨t2, t3⟩ := t2
      have wt : Says m .b4 ixData 13 := fun x l => (C.cell t2 l).trans low_tag13
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, ht', B, ⟨z, hz, hB⟩, h⟩ := h
      split at h
      rotate_left
      · cases h
      rename_i f
      simp only [Bool.and_eq_true, List.contains_iff_mem] at f
      obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := f
      have small := Nat.le_of_ble_eq_true f4
      have lt := named_ok C ht'
      have nt := nm lt (by have := flag_says C f1; rwa [low_byte1] at this) (by have := flag_says C f2; rwa [low_byte1] at this)
      obtain ⟨sp, hsp⟩ := C.cell_there hz
      let n : UInt64 := (wd m (ixData + 4)).getD 0
      have sn : Says m .b8 (ixData + 4) n := fun x hx => by show x = (wd m (ixData + 4)).getD 0; rw [show wd m (ixData + 4) = some x from hx]; rfl
      have spB : sp.toNat ≤ B := by
        have := C.cell hz hsp
        cases z <;> simp only [HV.top, Option.some.injEq, reduceCtorEq] at hB
        · subst hB; rw [show sp = _ from this]; exact Nat.le_refl _
        · subst hB; exact this
        · subst hB; exact this.2
      have so : ∀ j, j < 4 → Says m .b8 (ixData + (20 + 8 * j)) ((fun j => (wd m (ixData + (20 + 8 * j))).getD 0) j) := fun j _ x hx => by
        show x = (wd m _).getD 0; rw [show wd m _ = some x from hx]; rfl
      have a2 := aOwner_eq; have a3 := aLam_eq
      split at h
      · rename_i N1
        subst N1
        split at h
        rotate_left
        · cases h
        rename_i ms
        cases h
        obtain ⟨⟨y, y1, y2⟩, fr, K⟩ := H.system.createFree C.flat ⟨by decide, by decide⟩ ⟨⟨q.toNat, w0, wk⟩, w1, w2, w3, C.says t3⟩ nt wt sn (fun x hx => Option.some.inj (hx.symm.trans hsp)) so run
        refine made_ok F I lt.lt f3 (by decide +kernel) (fun j o n hm => by cases List.mem_singleton.1 hm; exact lt.lt) (K.widen fun w hw => ?_) ms small fr.len spB (fun j o n hm => by cases List.mem_singleton.1 hm; exact .inl rfl) ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Nat.le_refl _, by simp only [place]; omega⟩
        · intro on
          have ne := C.no on _ f3 lt.lt
          unfold num
          rw [K.wd C.flat (by have := F.small F.here; omega) fun w hw => ?_]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have := F.low F.here
          rcases hw with rfl | rfl
          · right; have i1 : infosAt = heap + 616 := rfl; have i2 := input_eq; simp only; omega
          · have := parts_off F (o := aLamports) (n := some 8) (o' := aOwner) (n' := some (48 + sp.toNat)) F.here lt.lt rfl (Nat.ble_eq_true_of_le (by have := least_eq; have := growth_eq; omega)) (.inl ne.symm)
            exact this
      · split at h
        rotate_left
        · cases h
        rename_i N2
        subst N2
        obtain ⟨p, hp', h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        rotate_left
        · cases h
        rename_i g
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at g
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, ms⟩ := g
        have lp := named_ok C hp'
        have np := nm lp (by have := flag_says C g1; rwa [low_byte1] at this) (by have := flag_says C g2; rwa [low_byte1] at this)
        have ne := distinct_ok F C lp.lt lt.lt g3
        have ap := apart_of F lp.lt lt.lt ne
        have T : ToSystem m ixAt metasAt ixData 2 52 := ⟨⟨q.toNat, w0, wk⟩, w1, w2, w3, C.says t3⟩
        obtain ⟨⟨x, y, m1, m2, m3, m4, m5, m6⟩, fr, K⟩ := H.system.create C.flat ⟨by decide, by decide⟩ T nt np ap wt sn (fun x hx => Option.some.inj (hx.symm.trans hsp)) so run
        refine made_ok F I lt.lt f3 (by decide +kernel) (fun j o n hm => ?_) (K.widen fun w hw => ?_) ms small fr.len spB (fun j o n hm => ?_) ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with e | e <;> cases e
          · exact lp.lt
          · exact lt.lt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), Nat.le_refl _, by simp only [place]; omega⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with e | e <;> cases e
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl rfl
        · intro on
          by_cases e : Γ.A p = Γ.A Γ.i
          · rcases g4 with g4 | ⟨g4, -⟩
            · exact absurd e (C.no on _ g4 lp.lt)
            · by_cases n0 : n = 0
              · rw [← e, num_of m1, num_of m5, n0, UInt64.sub_zero]
              · have z := (O g4).create C.flat ⟨by decide, by decide⟩ T nt np ap wt sn run n0
                refine absurd (fun j hj => ?_) ((F.alien g4 on).2 [0, 0, 0, 0] List.mem_cons_self)
                rw [← owner_fixed F C on hj, ← e, z j hj]
                rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
          · have ne := C.no on _ f3 lt.lt
            unfold num
            rw [K.wd C.flat (by have := F.small F.here; omega) fun w hw => ?_]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have := F.low F.here
            rcases hw with rfl | rfl | rfl
            · right; have i1 : infosAt = heap + 616 := rfl; have i2 := input_eq; simp only; omega
            · exact parts_off F (o := aLamports) (n := some 8) (o' := aOwner) (n' := some (48 + sp.toNat)) F.here lt.lt rfl (Nat.ble_eq_true_of_le (by have := least_eq; have := growth_eq; omega)) (.inl ne.symm)
            · exact parts_off F (o := aLamports) (n := some 8) (o' := aLamports) (n' := some 8) F.here lp.lt rfl rfl (.inl fun h => e h.symm)
  · split at h
    rotate_left
    · cases h
    rename_i ky
    simp only [Bool.and_eq_true] at ky
    obtain ⟨⟨ky, tg_⟩, -⟩ := ky
    obtain ⟨key, hk, ky⟩ := List.any_eq_true.1 ky
    obtain ⟨tg, ht, fl⟩ := List.any_eq_true.1 tg_
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    have wk : ∀ j, j < 4 → Says m .b8 (q.toNat + 8 * j) (key.getD j 0) := fun j hj => C.says (of_decide_eq_true (List.all_eq_true.mp ky j (List.mem_range.2 hj)))
    have en : UInt64.ofNat N.toNat = N := UInt64.ofNat_toNat
    exact token_ok_ F H I c4 hk w0 wk w1 (by rw [en]; exact w2) w3 ht (by have := flag_says C fl; rwa [low_tags ht] at this) hl h (by rw [en]; exact run)

section
variable {fs : List Stm} {k d : Nat}

theorem const_heap {l : List Part} (h : l = []) {W : List (Nat × Nat)} (K : Keeps W m m') : Keeps (W ++ l.map (place Γ)) m m' := by
  subst h; simpa using K

/-- A statement that writes at constant places only. -/
theorem foot_ok (F : Fits P Γ) (H : Calls Γ.S) (I : Inv P Γ s m) {b : Stm} (h : (b.foot.bind fun W => write P s W []) = some s') (r : b.eval Γ.S fs (k + 1) d m = .ok m') : Inv P Γ s' m' := by
  obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
  exact (write_ok F I h (fun _ _ _ hm => by cases hm) (const_heap rfl (foot_keeps H.tidy.tidy _ _ _ _ hW _ _ I.core.flat r))).1

theorem host_ok (F : Fits P Γ) (H : Calls Γ.S) (O : P.ours = false → OwnersPay Γ.S) (I : Inv P Γ s m) {name : UInt32} {args : List E} (h : host P s name args = some s')
    (r : (Stm.sys name args).eval Γ.S fs (k + 1) d m = .ok m') : Inv P Γ s' m' := by
  have C := I.core
  obtain ⟨vs, hv, run⟩ := sys_ran r
  unfold host at h
  split at h
  · rename_i e; subst e; exact invoked_ok F H O I h hv run
  · split at h
    · rename_i nm
      split at h
      rotate_left
      · cases h
      rename_i a x n
      obtain ⟨p, y, z, hp, rfl⟩ := Tag.args3 hv
      have hz : n.val m = some z := by
        obtain ⟨_, _, r⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨bs, hb, e⟩ := Option.map_eq_some_iff.mp r
        obtain ⟨_, _, r⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨cs, hc, e'⟩ := Option.map_eq_some_iff.mp r
        obtain ⟨w, hw, r⟩ := Option.bind_eq_some_iff.mp hc
        have r : cs = [w] := (Option.some.inj r).symm
        subst r; subst e'; cases e; exact hw
      have K := H.tidy.moves _ _ _ _ _ _ _ nm C.flat run
      split at h
      rotate_left
      · cases h
      rename_i j q e
      obtain ⟨hj, hq, rfl⟩ := abs_ok F C e hp
      have fa := far_eq
      rw [F.nat hj (by omega)] at K
      split at h
      · rename_i c
        obtain ⟨rfl, c⟩ := c
        obtain ⟨-, le⟩ := abs_ok F C c hz
        refine (write_ok F I h (fun _ _ _ hm => by cases List.mem_singleton.1 hm; exact hj) (K.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩)).1
        cases List.mem_singleton.1 hw
        have := C.ext j hj z le
        simp only [place, span]; omega
      · obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        have := bound_ok C hz (fun h e => abs_ok F C e hz) hb
        refine (write_ok F I h (fun _ _ _ hm => by cases List.mem_singleton.1 hm; exact hj) (K.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩)).1
        cases List.mem_singleton.1 hw
        simp only [place]; omega
    · exact foot_ok F H I h r

theorem ask_ok_ (F : Fits P Γ) (H : Calls Γ.S) (I : Inv P Γ s m) (h : write P s [(cRetBuf, 8), (cRetProg, 32), (cRetLen, 8)] [] = some s')
    (r : (Stm.ask sysGetReturnData [lit cRetBuf, 8, lit cRetProg] cRetLen).eval Γ.S fs (k + 1) d m = .ok m') : Inv P Γ s' m' := by
  have t := Res.of_ok r
  obtain ⟨vs, l, t⟩ := Option.bind_eq_some_iff.mp t
  have v : vs = [.ofNat cRetBuf, 8, .ofNat cRetProg] := Option.some.inj l.symm
  subst vs
  obtain ⟨⟨y, z⟩, sy, st⟩ := Option.bind_eq_some_iff.mp t
  have K1 := H.result I.core.flat sy
  have K2 := store_keeps K1.flat st
  refine (write_ok F I h (fun _ _ _ hm => by cases hm) (const_heap rfl ((K1.widen fun w hw => ?_).trans (K2.widen fun w hw => ?_)))).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_self, by decide +kernel⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by decide +kernel⟩
  · cases List.mem_singleton.1 hw
    exact ⟨(cRetLen, 8), by simp, by decide +kernel⟩

/-! ## Comparisons of whole keys -/

theorem ownerOf_ok (F : Fits P Γ) (C : Core P Γ s m) {x : E} {o j : Nat} (h : ownerOf s x o = some j) : o = aOwner ∧ ∀ {i : Nat} {y : UInt64}, i < 4 → (w8 x (o + 8 * i)).val m = some y →
    j < Γ.c ∧ wd m (Γ.A j + (aOwner + 8 * i)) = some y := by
  unfold ownerOf at h
  split at h
  rotate_left
  · cases h
  rename_i e
  split at h
  · rename_i j' q
    cases h
    refine ⟨e, fun {i y} hi v => ?_⟩
    subst e
    have a2 := aOwner_eq
    obtain ⟨a, va, v⟩ := Option.bind_eq_some_iff.1 (show (x.val m).bind (fun a => m.load .b8 (a + off (.ofNat (aOwner + 8 * i)))) = some y from v)
    obtain ⟨hj, -, rfl⟩ := abs_ok F C q va
    rw [ofNat_off _ (by omega), Nat.add_zero] at v
    exact ⟨hj, v⟩
  · cases h

theorem prog_word (F : Fits P Γ) (C : Core P Γ s m) {y : E} (h : abs s y = some .prog) {i : Nat} {x : UInt64} (hi : i < 4) (v : (w8 y (0 + 8 * i)).val m = some x) : wd Γ.g (Γ.D + Γ.l + 8 * i) = some x := by
  obtain ⟨a, va, v⟩ := Option.bind_eq_some_iff.1 (show (y.val m).bind (fun a => m.load .b8 (a + off (.ofNat (0 + 8 * i)))) = some x from v)
  obtain rfl := abs_ok F C h va
  rw [ofNat_off _ (by omega), Nat.zero_add] at v
  rw [← v]
  have := F.high
  refine (load_same F.flat C.flat C.rd fun z h _ => C.inst z ?_).symm
  rw [lit_toNat (by omega)] at h; omega

theorem need_same {S : Runtime} {r : Nat} : ∀ {ts : List Test}, (need r ts).eval S fs (k + 1) d m = .ok m' → m' = m
  | [], h => by cases h
  | _ :: _, h => by
    rcases unless_ok h with ⟨-, e⟩ | ⟨-, h⟩
    · exact e
    · exact need_same h

theorem quarter {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem alien_ok (F : Fits P Γ) (I : Inv P Γ s m) {b : Stm} {j : Nat} (h : alien P s b = some j) (r : b.eval Γ.S fs (k + 1) d m = .ok m') : m' = m ∧ (Γ.on → Γ.A j ≠ Γ.A Γ.i) := by
  have C := I.core
  unfold alien at h
  split at h
  · rename_i x ox y oy rr _
    split at h
    · cases h
    rename_i ou
    have ou : P.ours = false := by simpa using ou
    obtain ⟨j', hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, own⟩ := ownerOf_ok F C hj
    split at h
    rotate_left
    · cases h
    rename_i e
    rw [e] at r
    obtain ⟨rfl, w⟩ := same_words r
    refine ⟨rfl, ?_⟩
    split at h
    · rename_i q
      split at h
      · rename_i z
        cases h
        subst z
        intro on a
        refine (F.alien ou on).1 fun i hi => ?_
        obtain ⟨v, h1, h2⟩ := w i hi
        exact ⟨v, by rw [← owner_fixed F C on hi, ← a]; exact (own hi h1).2, prog_word F C q hi h2⟩
      · cases h
    · rename_i k q
      split at h
      · rename_i z
        cases h
        obtain ⟨rfl, tk⟩ := z
        obtain ⟨hk, key, mem, ks⟩ := C.toks _ (List.contains_iff_mem.mp tk)
        intro on a
        refine (F.alien ou on).2 key (List.mem_cons_of_mem _ mem) fun i hi => ?_
        obtain ⟨v, h1, h2⟩ := w i hi
        rw [← owner_fixed F C on hi, ← a, (own hi h1).2, ← ks i hi]
        have a1 := aKey_eq; have a2 := aOwner_eq
        obtain ⟨p, vp, h2⟩ := Option.bind_eq_some_iff.1 (show (y.val m').bind (fun a => m'.load .b8 (a + off (.ofNat (aKey + 8 * i)))) = some v from h2)
        obtain ⟨-, -, rfl⟩ := abs_ok F C q vp
        rw [ofNat_off _ (by omega), Nat.add_zero] at h2
        rw [← h2]
        refine load_same F.flat C.flat C.rd fun z h1 h2 => C.head _ hk z ?_ ?_
        · rw [F.nat hk (by omega)] at h1; omega
        · rw [F.nat hk (by omega)] at h2; simp only [size] at h2; omega
      · cases h
    · cases h
  · rename_i x ox rr _
    split at h
    · cases h
    rename_i ou
    have ou : P.ours = false := by simpa using ou
    obtain ⟨j', hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, own⟩ := ownerOf_ok F C hj
    split at h
    rotate_left
    · cases h
    rename_i e
    cases h
    rw [e] at r
    obtain ⟨rfl, w⟩ := zeros_held r
    refine ⟨rfl, fun on a => (F.alien ou on).2 _ List.mem_cons_self fun i hi => ?_⟩
    rw [← owner_fixed F C on hi, ← a, (own hi (w i hi)).2]
    rcases quarter hi with rfl | rfl | rfl | rfl <;> rfl
  · rename_i x ox y oy _
    split at h
    rotate_left
    · cases h
    rename_i ou
    obtain ⟨j', hj, h'⟩ := Option.bind_eq_some_iff.1 h
    clear h
    split at h'
    rotate_left
    · cases h'
    rename_i e
    cases h'
    obtain ⟨rfl, own⟩ := ownerOf_ok F C hj
    obtain ⟨e, q, rfl⟩ := e
    rw [e] at r
    refine ⟨need_same r, fun on a => ?_⟩
    obtain ⟨t, ht, tv⟩ := need_held r
    obtain ⟨⟨w, o⟩, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi, he⟩ : ∃ i, i < 4 ∧ (w, o) = (MemWidth.b8, 8 * i) := by
      rw [show pieces 32 = (List.range 4).map (fun j => (MemWidth.b8, 8 * j)) from rfl] at hp
      obtain ⟨i, hi, he⟩ := List.mem_map.1 hp
      exact ⟨i, List.mem_range.1 hi, he.symm⟩
    cases he
    obtain ⟨u, v, hu, hv, ne⟩ := ne_held tv
    have h1 := (own hi hu).2
    rw [a, owner_fixed F C on hi, F.ours ou i hi, prog_word F C q hi hv] at h1
    exact ne (Option.some.inj h1).symm
  · cases h

/-- What a byte costs, after the text asked. -/
theorem rent_ok (T : Tidy Γ.S) (F : Flat m) (r : Vault.rent.eval Γ.S fs (k + 1) d m = .ok m') : ∃ per, wd m' perByteAt = some per ∧ RentSaid Γ.S per := by
  obtain ⟨m1, r1, ra⟩ := all_ok r
  obtain ⟨m2, r2, rb⟩ := all_ok ra
  obtain ⟨m3, r3, rc⟩ := all_ok rb
  have K1 := foot_keeps T _ _ _ [(rentAt, 24)] (by decide +kernel) _ _ F r1
  obtain ⟨vs, hv, run⟩ := sys_ran r1
  have e : vs = [.ofNat rentAt] := (Option.some.inj hv).symm
  subst e
  obtain ⟨x, hx, w2, K2⟩ := put_word (by decide) K1.flat r2
  rw [at_val] at hx
  have e := need_same r3
  subst e
  rcases unless_ok (t := (eq (at_ (rentAt + 8)) (.lit 0x4000000000000000)).not) (s := put perByteAt (at_ perByteAt + at_ perByteAt)) rc with ⟨-, e⟩ | ⟨-, r4⟩
  · subst e; exact ⟨x, w2, m, m1, x, F, run, hx, .inl rfl⟩
  · obtain ⟨y, hy, w, -⟩ := put_word (p := perByteAt) (by decide) K2.flat r4
    obtain ⟨a, b, ha, hb, e⟩ := E.bin_some hy
    rw [at_val, w2] at ha hb
    cases ha; cases hb
    exact ⟨_, w, m, m1, x, F, run, hx, .inr e⟩

/-- The words that are xored together are the same when nothing is left. -/
theorem xors {a b c e : UInt64} (h : a ||| b ||| c ||| e = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have go : ∀ {x y : UInt64}, x ||| y = 0 → x = 0 ∧ y = 0 := fun h => UInt64.or_eq_zero_iff.mp h
  obtain ⟨h, h4⟩ := go h
  obtain ⟨h, h3⟩ := go h
  obtain ⟨h1, h2⟩ := go h
  exact ⟨h1, h2, h3, h4⟩

theorem names_ok (F : Fits P Γ) (C : Core P Γ s m) {r j q : Nat} (q8 : q + 8 ≤ cWhich ∨ cWhich + 8 ≤ q) (qi : q + 8 ≤ input) (ha : abs s (at_ q) = some (.ptr j 0)) (e : (identifyTokenProgram r (at_ q)).eval Γ.S fs (k + 1) d m = .ok m') :
    j < Γ.c ∧ Keeps [(cWhich, 8)] m m' ∧ ∃ key ∈ Crossing.tokenKeys, ∀ i, i < 4 → wd m (Γ.A j + (aKey + 8 * i)) = some (key.getD i 0) := by
  obtain ⟨m3, e, e4⟩ := Res.bind_ok (show ((identifyTokenProgram r (at_ q)).eval Γ.S fs (k + 1) d m) = _ from e)
  obtain ⟨m1, e1, e⟩ := Res.bind_ok e
  obtain ⟨m2, e2, e3⟩ := Res.bind_ok e
  obtain ⟨t4, rfl⟩ := must_ok e4
  obtain ⟨v, hv, w1, K1⟩ := put_word (by decide) C.flat e1
  cases hv
  let asks (key : List UInt64) : Test := ne (.bin .or (.bin .or (.bin .or (.bin .xor (w8 (at_ q) (aKey + 8 * 0)) (.lit (key.getD 0 0))) (.bin .xor (w8 (at_ q) (aKey + 8 * 1)) (.lit (key.getD 1 0))))
    (.bin .xor (w8 (at_ q) (aKey + 8 * 2)) (.lit (key.getD 2 0)))) (.bin .xor (w8 (at_ q) (aKey + 8 * 3)) (.lit (key.getD 3 0)))) 0
  -- The test finds a key.
  have found : ∀ {key : List UInt64} {u : GuestMem}, Keeps [(cWhich, 8)] m u → (asks key).val u = some false → j < Γ.c ∧ ∀ i, i < 4 → wd m (Γ.A j + (aKey + 8 * i)) = some (key.getD i 0) := fun {key u} K h => by
    obtain ⟨z, hz, h0⟩ := ne_false h
    cases h0
    obtain ⟨a, x3, hy, h3, e⟩ := E.bin_some hz
    obtain ⟨a', x2, hw, h2, e'⟩ := E.bin_some hy
    obtain ⟨x0, x1, h0, h1, e''⟩ := E.bin_some hw
    subst e' e''
    obtain ⟨z0, z1, z2, z3⟩ := xors e.symm
    have one : ∀ {i : Nat} {x : UInt64}, i < 4 → (E.bin .xor (w8 (at_ q) (aKey + 8 * i)) (.lit (key.getD i 0))).val u = some x → x = 0 → j < Γ.c ∧ wd m (Γ.A j + (aKey + 8 * i)) = some (key.getD i 0) := fun {i x} hi h x0 => by
      obtain ⟨y, b, hy, hb, rfl⟩ := E.bin_some h
      cases hb
      have a1 := aKey_eq
      obtain ⟨p, vp, hy⟩ := Option.bind_eq_some_iff.1 (show ((at_ q).val u).bind (fun a => u.load .b8 (a + off (.ofNat (aKey + 8 * i)))) = some y from hy)
      have same : (at_ q).val u = (at_ q).val m := by
        have := input_eq
        rw [at_val, at_val]
        exact K.wd C.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; exact q8.imp id id
      rw [same] at vp
      obtain ⟨hj, -, rfl⟩ := abs_ok F C ha vp
      rw [ofNat_off _ (by omega), Nat.add_zero] at hy
      refine ⟨hj, ?_⟩
      have eq : y = key.getD i 0 := UInt64.xor_eq_zero_iff.mp x0
      rw [← eq, ← hy]
      refine (K.wd C.flat (by have := F.small hj; omega) fun w hw => ?_).symm
      cases List.mem_singleton.1 hw
      have := F.low hj
      have : cWhich + 8 ≤ input := by decide
      exact .inr (by simp only; omega)
    have r0 := one (by decide) h0 z0
    refine ⟨r0.1, fun i hi => ?_⟩
    rcases quarter hi with rfl | rfl | rfl | rfl
    · exact r0.2
    · exact (one (by decide) h1 z1).2
    · exact (one (by decide) h2 z2).2
    · exact (one (by decide) h3 z3).2
  have step : ∀ {key : List UInt64} {n : UInt64} {u u' : GuestMem}, Keeps [(cWhich, 8)] m u → (Stm.unless (asks key) (put cWhich (.lit n))).eval Γ.S fs (k + 1) d u = .ok u' →
      Keeps [(cWhich, 8)] m u' ∧ ((u' = u) ∨ (j < Γ.c ∧ ∀ i, i < 4 → wd m (Γ.A j + (aKey + 8 * i)) = some (key.getD i 0))) := fun K h => by
    rcases unless_ok h with ⟨-, rfl⟩ | ⟨z, h⟩
    · exact ⟨K, .inl rfl⟩
    · obtain ⟨-, -, -, K'⟩ := put_word (by decide) K.flat h
      exact ⟨K.trans K', .inr (found K z)⟩
  obtain ⟨K2, a⟩ := step (key := Crossing.tokenKeys.getD 0 []) K1 e2
  obtain ⟨K3, b⟩ := step (key := Crossing.tokenKeys.getD 1 []) K2 e3
  rcases a with rfl | ⟨hj, a⟩
  · rcases b with rfl | ⟨hj, b⟩
    · obtain ⟨x, y, hx, hy, ne⟩ := ne_held t4
      rw [at_val, w1] at hx
      cases hx; cases hy
      exact absurd rfl ne
    · exact ⟨hj, K3, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), b⟩
  · exact ⟨hj, K3, _, List.mem_cons_self, a⟩

theorem whole_ok (F : Fits P Γ) (H : Calls Γ.S) (I : Inv P Γ s m) {b : Stm} {r : Option St} (h : whole P s b = some r) (e : b.eval Γ.S fs (k + 1) d m = .ok m') : Good P Γ m' r := by
  unfold whole at h
  split at h
  · rename_i j a
    cases h
    obtain ⟨rfl, ne⟩ := alien_ok F I a e
    exact other_ok F I ne
  · split at h
    · rename_i q
      subst q
      obtain ⟨s₁, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have I₁ := foot_ok F H I hs e
      obtain ⟨per, hp, R⟩ := rent_ok H.tidy.tidy I.core.flat e
      refine ⟨_, rfl, { I₁.core with cells := fun w p h' hm => ?_ }, fun on => ⟨(I₁.track on).res, (I₁.track on).lam, (I₁.track on).zero, (I₁.track on).covered⟩⟩
      rcases List.mem_cons.1 hm with q | hm
      · cases q; exact ⟨by decide, per, hp, R⟩
      · exact I₁.core.cells _ _ _ hm
    · split at h
      · cases h
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s₁, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      unfold namesToken at hj
      split at hj
      · obtain ⟨x, hx, hj⟩ := List.exists_of_findSome?_eq_some hj
        split at hj
        rotate_left
        · cases hj
        rename_i q1
        split at hj
        rotate_left
        · cases hj
        rename_i j' q2
        cases hj
        obtain ⟨p, rfl, p1, p2⟩ : ∃ p, x = at_ p ∧ (p + 8 ≤ cWhich ∨ cWhich + 8 ≤ p) ∧ p + 8 ≤ input := by
          simp only [tokenNames, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨table + 8 * 5, rfl, by decide, by decide⟩
          · exact ⟨table + 8 * 6, rfl, by decide, by decide⟩
          · exact ⟨table + 8 * 7, rfl, by decide, by decide⟩
          · exact ⟨cTokProg, rfl, by decide, by decide⟩
        rw [q1] at e
        obtain ⟨hc, K, key, mem, ks⟩ := names_ok F I.core p1 p2 q2 e
        have I₁ := (write_ok F I hs (fun _ _ _ hm => by cases hm) (const_heap rfl K)).1
        refine ⟨_, rfl, { I₁.core with toks := fun j' hm => ?_ }, fun on => ⟨(I₁.track on).res, (I₁.track on).lam, (I₁.track on).zero, (I₁.track on).covered⟩⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · refine ⟨hc, key, mem, fun i hi => ?_⟩
          rw [← ks i hi]
          have a1 := aKey_eq; have a2 := aOwner_eq
          refine (load_same F.flat I.core.flat I.core.rd fun z h1 h2 => I.core.head _ hc z ?_ ?_).symm
          · rw [F.nat hc (by omega)] at h1; omega
          · rw [F.nat hc (by omega)] at h2; simp only [size] at h2; omega
        · exact I₁.core.toks _ hm
      · cases hj

/-- **The scan of a statement is right about every run of it.** -/
theorem scan_ok (F : Fits P Γ) (H : Calls Γ.S) (O : P.ours = false → OwnersPay Γ.S) : ∀ (b : Stm) {s : St} {m m' : GuestMem} {r : Option St}, Inv P Γ s m → scan P b s = some r → b.eval Γ.S fs (k + 1) d m = .ok m' → Good P Γ m' r := by
  intro b
  induction b with
  | skip => intro s m m' r I h e; cases h; cases e; exact ⟨_, rfl, I⟩
  | refuse => intro s m m' r I h e; cases e
  | call | raw => intro s m m' r I h e; cases h
  | st w x o v =>
    intro s m m' r I h e
    obtain ⟨s', h', rfl⟩ := Option.map_eq_some_iff.1 (show (store P s w x o v).map some = some r from h)
    exact ⟨_, rfl, store_ok F I h' e⟩
  | sys name args =>
    intro s m m' r I h e
    obtain ⟨s', h', rfl⟩ := Option.map_eq_some_iff.1 (show (host P s name args).map some = some r from h)
    exact ⟨_, rfl, host_ok F H O I h' e⟩
  | ask name args out =>
    intro s m m' r I h e
    rw [scan] at h
    split at h
    · rename_i q
      obtain ⟨rfl, rfl, rfl⟩ := q
      obtain ⟨s', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, rfl, ask_ok_ F H I h' e⟩
    · cases h
  | loop b t =>
    intro s m m' r I h e
    obtain ⟨s', h', rfl⟩ := Option.map_eq_some_iff.1 (show ((Stm.loop b t).foot.bind fun W => write P s W []).map some = some r from h)
    exact ⟨_, rfl, foot_ok F H I h' e⟩
  | ite t a b iha ihb =>
    intro s m m' r I h e
    have h : ways P s t (scan P a) (scan P b) = some r := h
    change (match t.val m with
      | none => Res.no
      | some true => a.eval Γ.S fs (k + 1) d m
      | some false => b.eval Γ.S fs (k + 1) d m) = .ok m' at e
    split at e
    · cases e
    · rename_i v; exact ways_ok F I v h (fun _ _ _ I' h' => iha I' h' e) (fun h => by cases h)
    · rename_i v; exact ways_ok F I v h (fun h => by cases h) (fun _ _ _ I' h' => ihb I' h' e)
  | «unless» t b ih =>
    intro s m m' r I h e
    rw [scan] at h
    split at h
    · rename_i q; cases h; exact whole_ok F H I q e
    · rcases unless_ok e with ⟨v, rfl⟩ | ⟨v, e⟩
      · exact ways_ok F I v h (fun _ s' r' I' h' => by cases h'; exact ⟨_, rfl, I'⟩) (fun h => by cases h)
      · exact ways_ok F I v h (fun h => by cases h) (fun _ _ _ I' h' => ih I' h' e)
  | seq a b iha ihb =>
    intro s m m' r I h e
    obtain ⟨u, e1, e2⟩ := Res.bind_ok (show (a.eval Γ.S fs (k + 1) d m).bind (fun u => b.eval Γ.S fs (k + 1) d u) = .ok m' from e)
    have plain : on (scan P a s) (scan P b) = some r → Good P Γ m' r := fun h => by
      obtain ⟨r1, h1, h2⟩ := on_ok h
      obtain ⟨s1, rfl, I1⟩ := iha I h1 e1
      exact ihb I1 (h2 _ rfl) e2
    cases a with
    | «unless» t c =>
      rw [scan] at h
      split at h
      · rename_i q; cases h; exact whole_ok F H I q e
      · split at h
        · rename_i q
          have q : c = put createF.cMetas 1 := of_decide_eq_true q
          subst q
          rcases unless_ok e1 with ⟨v, rfl⟩ | ⟨v, e1⟩
          · exact ways_ok F I v h (fun _ _ _ I' h' => ihb I' h' e2) (fun h => by cases h)
          · refine ways_ok F I v h (fun h => by cases h) (fun _ s' r' I' h' => ?_)
            obtain ⟨r1, h1, h2⟩ := on_ok h'
            obtain ⟨s1, h3, rfl⟩ := Option.map_eq_some_iff.1 (show (store P s' .b8 (lit createF.cMetas) 0 1).map some = some r1 from h1)
            exact ihb (store_ok F I' h3 e1) (h2 _ rfl) e2
        · exact plain h
    | _ =>
      rw [scan] at h
      · split at h
        · rename_i q; cases h; exact whole_ok F H I q e
        · exact plain h
      · intro _ _ h; cases h
end

/-! ## A whole handler -/

theorem begins_ok (F : Fits P Γ) : Inv P Γ (begins P) Γ.g := by
  have w := F.walk
  have few : Γ.c ≤ 32 := w.few
  have ch : heap = 12884901888 := rfl
  have ct : table = heap + 32 := rfl
  have ci := input_eq
  refine ⟨⟨F.flat, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun j hj x hx => ?_, fun _ _ _ _ _ => rfl, fun w' p h hm => ?_, fun _ _ _ hm => (by cases hm), fun t b hm => F.held _ hm, fun _ _ _ hm => (by cases hm),
    fun j o hm => ?_, F.no, fun _ _ hm => (by cases hm), fun _ hm => (by cases hm)⟩, fun _ => ⟨rfl, rfl, fun h => (by cases h), fun h => (by cases h)⟩⟩
  · rw [w.walk.len j hj] at hx
    cases hx
    exact Nat.le_trans (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _) (Nat.le_add_right _ _)
  · simp only [begins, List.mem_cons, List.mem_map, List.mem_range] at hm
    rcases hm with e | e | e | ⟨j, hj, e⟩ <;> cases e
    · exact ⟨by decide, _, w.count, by show _ = UInt64.ofNat P.c; rw [F.count]⟩
    · exact ⟨by decide, _, w.data, Nat.zero_le _, rfl⟩
    · exact ⟨by decide, _, w.prog, rfl⟩
    · rw [F.count] at hj
      exact ⟨by simp only [size]; omega, _, w.walk.table j hj, hj, Nat.zero_le _, rfl⟩
  · have sd := F.sound
    simp only [Asked.sound, Bool.and_eq_true] at sd
    have := List.all_eq_true.mp sd.2 _ hm
    simp only [Bool.and_eq_true] at this
    exact ⟨by rw [← F.count]; exact Nat.blt_eq.mp this.1, Nat.le_of_ble_eq_true this.2, rfl⟩

/-- **From the walk of the accounts to the end of a handler**: the state that the scan comes to is what the handler leaves. -/
theorem ends_ok (H : Calls Γ.S) (O : P.ours = false → OwnersPay Γ.S) {fs : List Stm} {body : Stm} {ok : St → Bool} (h : ends P fs body ok = true) (F : P.sound = true → Fits P Γ) {k d : Nat}
    (e : body.eval Γ.S fs (k + 1) d Γ.g = .ok m') : ∃ s, ok s = true ∧ Inv P Γ s m' := by
  unfold ends at h
  rw [Bool.and_eq_true] at h
  have F := F h.1
  have h := h.2
  split at h
  · rename_i s hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
    have e := inl_ok (keep := fun _ => false) (fs' := fs) (fun _ e => by cases e) (k + 1) 2 body hb (Nat.le_refl _) e
    obtain ⟨s', rfl', I⟩ := scan_ok F H O b (begins_ok F) hs e
    cases rfl'
    exact ⟨s, h, I⟩
  · rename_i hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
    have e := inl_ok (keep := fun _ => false) (fs' := fs) (fun _ e => by cases e) (k + 1) 2 body hb (Nat.le_refl _) e
    obtain ⟨s', rfl', -⟩ := scan_ok F H O b (begins_ok F) hs e
    cases rfl'
  · cases h

#assert_std_axioms ends_ok

end SolanaLift.Vault.AccountScan
