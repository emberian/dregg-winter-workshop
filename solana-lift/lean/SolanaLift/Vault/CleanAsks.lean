-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanReserve

/-!
# Every invocation of the custody program is laid out

`Runtime.where_ S G` refuses the invocations of which `G` does not hold. `asked_same`: a statement that the scan of `AccountScan` goes through runs under it as it does under `S`, when `G` holds of each invocation that the scan has
found laid out (`Laid`): the accounts are named by the pointers that the walk of the accounts left, the instruction has data, and no account is given to be written that the scan watches, but one that pays an amount that is not zero.
So whatever is proved of a runtime with `G` is proved of the run that there was, and nothing is asked of `S` where `G` fails. `clean_asks` has it for the program.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## Statements without an invocation -/

/-- Nobody is invoked, and no function called. -/
def Stm.asksNobody : Stm → Bool
  | .sys name _ | .ask name _ _ => name != sysInvoke
  | .seq a b | .ite _ a b => a.asksNobody && b.asksNobody
  | .unless _ s | .loop s _ => s.asksNobody
  | .call _ => false
  | .skip | .refuse _ | .st .. | .raw _ => true

theorem quiet_same {S S' : Runtime} (e : ∀ name, name ≠ sysInvoke → S name = S' name) (fs : List Stm) (n d : Nat) (s : Stm) (hp : s.asksNobody = true) : s.eval S fs n d = s.eval S' fs n d := by
  induction n generalizing d s with
  | zero => rfl
  | succ n again =>
    change s.evalWith S fs (Stm.eval S fs n) d = s.evalWith S' fs (Stm.eval S' fs n) d
    induction s with
    | skip | refuse | st | raw => funext g; rfl
    | call => cases hp
    | sys name | ask name =>
      have := e name (bne_iff_ne.1 hp)
      funext g
      simp only [Stm.evalWith, this]
    | seq a b ia ib | ite _ a b ia ib =>
      simp only [Stm.asksNobody, Bool.and_eq_true] at hp
      funext g
      simp only [Stm.evalWith, ia hp.1, ib hp.2]
    | «unless» t s ih =>
      funext g
      simp only [Stm.evalWith, ih hp]
    | loop s t ih =>
      funext g
      simp only [Stm.evalWith, ih hp, again d (.loop s t) hp]

theorem foot_quiet : ∀ (s : Stm) {W : List (Nat × Nat)}, s.foot = some W → s.asksNobody = true := by
  intro s
  induction s with
  | skip | refuse | st => intro _ _; rfl
  | call | raw | ask => intro _ h; cases h
  | sys name args =>
    intro W h
    refine bne_iff_ne.2 fun e => ?_
    subst e
    simp only [Stm.foot, show outArgs sysInvoke = none from by decide, Option.bind_none] at h
    cases h
  | seq a b ia ib | ite _ a b ia ib =>
    intro W h
    simp only [Stm.foot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, -⟩ := h
    simp only [Stm.asksNobody, ia hx, ib hy, Bool.and_self]
  | «unless» _ _ ih | loop _ _ ih => intro W h; exact ih h

/-! ## The functions that are written out, called again -/

def Stm.free : Stm → Bool
  | .seq a b | .ite _ a b => a.free && b.free
  | .unless _ s | .loop s _ => s.free
  | .call _ => false
  | _ => true

section
variable {S : Runtime} {fs : List Stm}

/-- What calls no function runs the same at any depth. -/
theorem free_depth (d' n d : Nat) (s : Stm) (hp : s.free = true) : s.eval S fs n d = s.eval S fs n d' := by
  induction n generalizing s with
  | zero => rfl
  | succ n again =>
    change s.evalWith S fs (Stm.eval S fs n) d = s.evalWith S fs (Stm.eval S fs n) d'
    induction s with
    | skip | refuse | st | raw | sys | ask => funext g; rfl
    | call => cases hp
    | seq a b ia ib | ite _ a b ia ib =>
      simp only [Stm.free, Bool.and_eq_true] at hp
      funext g
      simp only [Stm.evalWith, ia hp.1, ib hp.2]
    | «unless» t s ih =>
      funext g
      simp only [Stm.evalWith, ih hp]
    | loop s t ih =>
      funext g
      simp only [Stm.evalWith, ih hp, again (.loop s t) hp]

theorem inl_free : ∀ (k : Nat) (s : Stm) {s' : Stm}, s.inl (fun _ => false) fs k = some s' → s'.free = true := by
  intro k
  induction k with
  | zero =>
    intro s
    induction s with
    | skip | refuse | st | raw | sys | ask => intro s' h; cases h; rfl
    | call f => intro s' h; rw [inl_none] at h; cases h
    | seq a b ia ib => intro s' h; simp only [inl_seq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; simp only [Stm.free, ia hx, ib hy, Bool.and_self]
    | ite _ a b ia ib => intro s' h; simp only [inl_ite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; simp only [Stm.free, ia hx, ib hy, Bool.and_self]
    | «unless» _ _ ih => intro s' h; simp only [inl_unless, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; show x.free = true; exact ih hx
    | loop _ _ ih => intro s' h; simp only [inl_loop, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; show x.free = true; exact ih hx
  | succ k again =>
    intro s
    induction s with
    | skip | refuse | st | raw | sys | ask => intro s' h; cases h; rfl
    | call f =>
      intro s' h
      simp only [inl_call, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
      obtain ⟨b, -, h⟩ := h
      exact again b h
    | seq a b ia ib => intro s' h; simp only [inl_seq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; simp only [Stm.free, ia hx, ib hy, Bool.and_self]
    | ite _ a b ia ib => intro s' h; simp only [inl_ite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; simp only [Stm.free, ia hx, ib hy, Bool.and_self]
    | «unless» _ _ ih => intro s' h; simp only [inl_unless, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; show x.free = true; exact ih hx
    | loop _ _ ih => intro s' h; simp only [inl_loop, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; show x.free = true; exact ih hx

/-- **What a statement leaves without the calls, it leaves with them**, in as many more rounds as functions are one in another. -/
theorem inl_back : ∀ (k n : Nat) {d : Nat} (s : Stm) {s' : Stm} {g g' : GuestMem}, s.inl (fun _ => false) fs k = some s' → d + k < 63 → s'.eval S fs n d g = .ok g' → s.eval S fs (n + k) d g = .ok g' := by
  intro k
  induction k with
  | zero =>
    intro n d s s' g g' h _ e
    have : ∀ (s : Stm) {s' : Stm}, s.inl (fun _ => false) fs 0 = some s' → s' = s := by
      intro s
      induction s with
      | skip | refuse | st | raw | sys | ask => intro s' h; cases h; rfl
      | call f => intro s' h; rw [inl_none] at h; cases h
      | seq a b ia ib => intro s' h; simp only [inl_seq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; rw [ia hx, ib hy]
      | ite _ a b ia ib => intro s' h; simp only [inl_ite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h; rw [ia hx, ib hy]
      | «unless» _ _ ih => intro s' h; simp only [inl_unless, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; rw [ih hx]
      | loop _ _ ih => intro s' h; simp only [inl_loop, Option.map_eq_some_iff] at h; obtain ⟨x, hx, rfl⟩ := h; rw [ih hx]
    rw [this s h] at e; exact e
  | succ k deeper =>
    intro n
    induction n with
    | zero => intro d s s' g g' _ _ e; cases e
    | succ n again =>
      intro d s
      rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 from by omega]
      induction s with
      | skip | refuse | st | raw | sys | ask => intro s' g g' h _ e; cases h; exact e
      | seq a b ia ib =>
        intro s' g g' h hd e
        simp only [inl_seq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        obtain ⟨m, h1, h2⟩ := Res.bind_ok e
        show (a.eval S fs (n + (k + 1) + 1) d g).bind _ = _
        rw [ia hx hd h1]; exact ib hy hd h2
      | «unless» t s ih =>
        intro s' g g' h hd e
        simp only [inl_unless, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        show (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + (k + 1) + 1) d g) = _
        rcases unless_ok e with ⟨v, rfl⟩ | ⟨v, e⟩
        · rw [v]
        · rw [v]; exact ih hx hd e
      | ite t a b ia ib =>
        intro s' g g' h hd e
        simp only [inl_ite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        change (match t.val g with | none => Res.no | some true => x.eval S fs (n + 1) d g | some false => y.eval S fs (n + 1) d g) = _ at e
        show (match t.val g with | none => Res.no | some true => a.eval S fs (n + (k + 1) + 1) d g | some false => b.eval S fs (n + (k + 1) + 1) d g) = _
        cases v : t.val g with
        | none => rw [v] at e; cases e
        | some q => cases q <;> rw [v] at e
                    · exact ib hy hd e
                    · exact ia hx hd e
      | loop s t ih =>
        intro s' g g' h hd e
        have h0 := h
        simp only [inl_loop, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨m, h1, h2⟩ := Res.bind_ok e
        show (s.eval S fs (n + (k + 1) + 1) d g).bind _ = _
        rw [ih hx hd h1]
        show (match t.val m with | none => Res.no | some true => (Stm.loop s t).eval S fs (n + (k + 1)) d m | some false => .ok m) = _
        cases v : t.val m with
        | none => rw [v] at h2; cases h2
        | some q => cases q <;> rw [v] at h2
                    · exact h2
                    · exact again _ h0 hd h2
      | call f =>
        intro s' g g' h hd e
        simp only [inl_call, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
        obtain ⟨b, hb, h⟩ := h
        show (if d < 63 then match fs[f]? with | some b => b.eval S fs (n + (k + 1)) (d + 1) g | none => Res.no else .no) = _
        rw [ite_eq_left (by omega), hb, show n + (k + 1) = (n + 1) + k from by omega]
        refine deeper (n + 1) b h (by omega) ?_
        rw [free_depth d _ (d + 1) _ (inl_free k b h)]; exact e
end

/-! ## A runtime that refuses some invocations -/

/-- `S`, but that it refuses an invocation of which `G` does not hold. -/
noncomputable def Runtime.where_ (S : Runtime) (G : List UInt64 → GuestMem → Prop) : Runtime := fun name vs g =>
  open Classical in if name = sysInvoke ∧ ¬ G vs g then none else S name vs g

section
variable {S : Runtime} {G : List UInt64 → GuestMem → Prop} {name : UInt32} {vs : List UInt64} {g : GuestMem} {x : UInt64 × GuestMem}

theorem Runtime.where_some (h : S.where_ G name vs g = some x) : S name vs g = some x ∧ (name = sysInvoke → G vs g) := by
  unfold Runtime.where_ at h
  split at h
  · cases h
  · rename_i no
    exact ⟨h, fun e => Classical.byContradiction fun k => no ⟨e, k⟩⟩

theorem Runtime.where_other (h : name ≠ sysInvoke) : S.where_ G name = S name := by
  funext vs g
  unfold Runtime.where_
  rw [ite_eq_right fun k => h k.1]

theorem Runtime.where_same (h : G vs g) : S.where_ G sysInvoke vs g = S sysInvoke vs g := by
  unfold Runtime.where_
  rw [ite_eq_right fun k => k.2 h]
end

namespace AccountScan
open Clean

/-! ## What the scan knows of an invocation -/

/-- Account `i` of the instruction pays an amount that is not zero, by a transfer of the System program or for an account that this makes. -/
structure Pays (m : GuestMem) (i : Nat) : Prop where
  program : ∃ q, Says m .b8 ixAt (.ofNat q) ∧ ∀ j, j < 4 → Says m .b8 (q + 8 * j) 0
  data : Says m .b8 (ixAt + 24) (.ofNat ixData)
  amount : ∃ n : UInt64, n ≠ 0 ∧ Says m .b8 (ixData + 4) n
  tag : i = 0 ∧ Says m .b4 ixData 2 ∧ Says m .b8 (ixAt + 32) 12 ∨ i = 1 ∧ Says m .b4 ixData 13 ∧ Says m .b8 (ixAt + 32) 52

/-- An invocation as the scan has it. -/
def Laid (Γ : Ctx) (m : GuestMem) (vs : List UInt64) : Prop :=
  ∃ (N : Nat) (j : Nat → Nat) (w : Nat → Bool) (len sg k : UInt64), N ≤ 4 ∧ vs = [.ofNat ixAt, .ofNat infosAt, .ofNat N, sg, k] ∧ Says m .b8 (ixAt + 8) (.ofNat metasAt) ∧ Says m .b8 (ixAt + 16) (.ofNat N) ∧
    Says m .b8 (ixAt + 32) len ∧ len ≠ 0 ∧ ∀ i, i < N → LaidOut Γ m i (j i) ∧ Says m .b1 (metasAt + 16 * i + 8) (if w i then 1 else 0) ∧ (w i = true → Γ.on → Γ.A (j i) ≠ Γ.A Γ.i ∨ Pays m i ∧ (i = 1 → Γ.A (j 0) ≠ Γ.A Γ.i))

variable {Γ : Ctx} {P : Asked} {s s' : St} {m m' : GuestMem}

/-- How a test came out, by the two words. -/
theorem test_out {t : Test} {b : Bool} (h : t.val m = some b) : ∃ x y, t.a.val m = some x ∧ t.b.val m = some y ∧ evalJcc64 t.op x y = b := by
  simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, h⟩

theorem owing_ok (C : Core P Γ s m) (h : owing s = true) : ∃ n : UInt64, n ≠ 0 ∧ Says m .b8 (ixData + 4) n := by
  obtain ⟨e, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, y, hx, hy, eq⟩ := test_out (C.held _ _ h1)
  have hx : m.load .b8 (UInt64.ofNat ixData + off (.ofNat 4)) = some x := hx
  have hy : e.val m = some y := hy
  have eq : x = y := by simpa [evalJcc64] using eq
  subst eq
  refine ⟨x, fun z => ?_, fun v hv => ?_⟩
  · subst z
    rcases h2 with h2 | h2
    · obtain ⟨u, v, hu, hv, k⟩ := test_out (C.held _ _ h2)
      have hu : e.val m = some u := hu
      have hv : some (0 : UInt64) = some v := hv
      rw [hy] at hu; cases hu; cases hv
      exact absurd (show evalJcc64 .eq 0 0 = false from k) (by decide)
    · obtain ⟨u, v, hu, hv, k⟩ := test_out (C.held _ _ h2)
      have hu : e.val m = some u := hu
      have hv : some (0 : UInt64) = some v := hv
      rw [hy] at hu; cases hu; cases hv
      exact absurd (show evalJcc64 .ne 0 0 = true from k) (by decide)
  · rw [ofNat_off _ (by decide), show m.load .b8 _ = some v from hv] at hx
    exact Option.some.inj hx

theorem invoked_laid (F : Fits P Γ) (I : Inv P Γ s m) (self : P.self = none) (dat : (aData, none) ∈ P.fixed) {args : List E} (h : invoked_ P s args = some s') {vs : List UInt64} (hv : vals m args = some vs) : Laid Γ m vs := by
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
  have w0 : Says m .b8 ixAt (.ofNat q.toNat) := by rw [UInt64.ofNat_toNat]; exact C.says e2
  have w1 := C.says c1
  have w2 := C.says c2
  have w3 := C.says c3
  have byte1 : ∀ {p : Nat}, flag s p 1 = true → Says m .b1 p 1 := fun f => by have := flag_says C f; rwa [low_byte1] at this
  have byte0 : ∀ {p : Nat}, flag s p 0 = true → Says m .b1 p 0 := fun f => by have := flag_says C f; rwa [low_byte0] at this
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
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at f
      obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := f
      have lp := named_ok C hp'
      have lt := named_ok C ht'
      have nt : t ∈ s.no := by
        split at h
        · rename_i k; exact List.contains_iff_mem.1 k
        · split at h
          · rename_i k; rw [self] at k; cases k.1
          · cases h
      refine ⟨2, fun i => if i = 0 then p else t, fun _ => true, 12, sg', kk', by decide, rfl, w1, w2, C.says t3, by decide, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨lp, byte1 f1, fun _ on => ?_⟩
        rcases f6 with f6 | f6
        · exact .inl (C.no on _ f6 lp.lt)
        · exact .inr ⟨⟨⟨_, w0, wk⟩, w3, owing_ok C f6.2, .inl ⟨rfl, fun x l => (C.cell t2 l).trans low_tag2, C.says t3⟩⟩, fun h => (by cases h)⟩
      · exact ⟨lt, byte1 f3, fun _ on => .inl (C.no on _ nt lt.lt)⟩
    · split at h
      rotate_left
      · cases h
      rename_i t2
      obtain ⟨t2, t3⟩ := t2
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, ht', B, ⟨z, hz, hB⟩, h⟩ := h
      split at h
      rotate_left
      · cases h
      rename_i f
      simp only [Bool.and_eq_true, List.contains_iff_mem] at f
      obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := f
      have lt := named_ok C ht'
      split at h
      · rename_i N1
        subst N1
        refine ⟨1, fun _ => t, fun _ => true, 52, sg', kk', by decide, rfl, w1, w2, C.says t3, by decide, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        exact ⟨lt, byte1 f1, fun _ on => .inl (C.no on _ f3 lt.lt)⟩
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
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at g
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, ms⟩ := g
        have lp := named_ok C hp'
        refine ⟨2, fun i => if i = 0 then t else p, fun _ => true, 52, sg', kk', by decide, rfl, w1, w2, C.says t3, by decide, fun i hi => ?_⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact ⟨lt, byte1 f1, fun _ on => .inl (C.no on _ f3 lt.lt)⟩
        · refine ⟨lp, byte1 g1, fun _ on => ?_⟩
          rcases g4 with g4 | g4
          · exact .inl (C.no on _ g4 lp.lt)
          · exact .inr ⟨⟨⟨_, w0, wk⟩, w3, owing_ok C g4.2, .inr ⟨rfl, fun x l => (C.cell t2 l).trans low_tag13, C.says t3⟩⟩, fun _ => C.no on _ f3 lt.lt⟩
  · split at h
    rotate_left
    · cases h
    rename_i ky
    simp only [Bool.and_eq_true] at ky
    obtain ⟨-, len⟩ := ky
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, sv, v0⟩ : ∃ v : UInt64, Says m .b8 (ixAt + 32) v ∧ v ≠ 0 := by
      unfold hasData at len
      split at len
      · rename_i v k; exact ⟨v, C.says k, of_decide_eq_true len⟩
      · cases len
    have en : UInt64.ofNat N.toNat = N := UInt64.ofNat_toNat
    have each : ∀ i, ∃ x : Nat × Bool, i < N.toNat → LaidOut Γ m i x.1 ∧ Says m .b1 (metasAt + 16 * i + 8) (if x.2 then 1 else 0) ∧ (x.2 = true → Γ.on → Γ.A x.1 ≠ Γ.A Γ.i) := fun i => by
      by_cases hi : i < N.toNat
      · obtain ⟨out, ho, e⟩ := mapM_each hl i (List.mem_range.2 hi)
        unfold tokenPart at e
        obtain ⟨j, hj, e⟩ := Option.bind_eq_some_iff.1 e
        have L := named_ok C hj
        split at e
        · rename_i f
          cases e
          refine ⟨(j, true), fun _ => ⟨L, byte1 f, fun _ on => ?_⟩⟩
          unfold write at h
          split at h
          rotate_left
          · cases h
          rename_i k
          simp only [Bool.and_eq_true] at k
          obtain ⟨-, -, o⟩ := misses_ok k.1.1.2 (List.mem_flatten.2 ⟨_, ho, List.mem_cons_of_mem _ (List.mem_singleton_self (j, aData, none))⟩)
          rcases o with o | o
          · exact C.no on _ o L.lt
          · exact absurd (o _ dat) (by decide)
        · split at e
          · rename_i f
            cases e
            exact ⟨(j, false), fun _ => ⟨L, byte0 f, fun h => by cases h⟩⟩
          · cases e
      · exact ⟨(0, false), fun h => absurd h hi⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
    exact ⟨N.toNat, fun i => (f i).1, fun i => (f i).2, v, sg', kk', c4, by rw [en], w1, by rw [en]; exact w2, sv, v0, fun i hi => ⟨(hf i hi).1, (hf i hi).2.1, fun a b => .inl ((hf i hi).2.2 a b)⟩⟩

/-! ## The same run -/

theorem alien_quiet {b : Stm} {j : Nat} (h : alien P s b = some j) : b.asksNobody = true := by
  unfold alien at h
  split at h
  · split at h
    · cases h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i e; rw [e]; rfl
    · cases h
  · split at h
    · cases h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i e; rw [e]; rfl
    · cases h
  · split at h
    · obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h
      split at h'
      · rename_i e; rw [e.1]; rfl
      · cases h'
    · cases h
  · cases h

theorem whole_quiet {b : Stm} {r : Option St} (h : whole P s b = some r) : b.asksNobody = true := by
  unfold whole at h
  split at h
  · rename_i a; exact alien_quiet a
  · split at h
    · rename_i q; subst q; rfl
    · split at h
      · cases h
      obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h
      unfold namesToken at hj
      split at hj
      · obtain ⟨x, -, hj⟩ := List.exists_of_findSome?_eq_some hj
        split at hj
        · rename_i q; rw [q]; rfl
        · cases hj
      · cases hj

section
variable {K : Ctx → Prop} {S S' : Runtime} {fs : List Stm} {k d : Nat}

theorem ways_case (ne : ∃ Γ, K Γ) (F : ∀ Γ, K Γ → Fits P Γ) (I : ∀ Γ, K Γ → Inv P Γ s m) {tt : Test} {b : Bool} {f g : St → Option (Option St)} {r : Option St} (v : tt.val m = some b) (h : ways P s tt f g = some r) :
    ∃ s' r', (∀ Γ, K Γ → Inv P Γ s' m) ∧ (if b then f s' else g s') = some r' := by
  obtain ⟨Γ₀, k₀⟩ := ne
  unfold ways at h
  split at h
  · rename_i e; exact ⟨s, r, I, by rw [← truth_ok (F _ k₀) (I _ k₀) v e]; exact h⟩
  · rename_i e; exact ⟨s, r, I, by rw [← truth_ok (F _ k₀) (I _ k₀) v e]; exact h⟩
  · have some_ : ∀ {x y : Option (Option St)}, meet x y = some r → (∃ a, x = some a) ∧ ∃ a, y = some a := fun h => by
      unfold meet at h
      split at h
      · exact ⟨⟨_, rfl⟩, _, h⟩
      · exact ⟨⟨_, h⟩, _, rfl⟩
      · exact ⟨⟨_, rfl⟩, _, rfl⟩
      · cases h
    obtain ⟨⟨a, ha⟩, c, hc⟩ := some_ h
    obtain ⟨s', e, -⟩ := learn_ok (F _ k₀) (I _ k₀) v
    have I' : ∀ Γ, K Γ → Inv P Γ s' m := fun Γ hk => by
      obtain ⟨s₂, e₂, J⟩ := learn_ok (F _ hk) (I _ hk) v
      cases e.symm.trans e₂; exact J
    cases b with
    | true => obtain ⟨r', e1, go⟩ := on_ok ha; cases e1; exact ⟨s', a, I', go _ e⟩
    | false => obtain ⟨r', e1, go⟩ := on_ok hc; cases e1; exact ⟨s', c, I', go _ e⟩

/-- **A statement that the scan goes through leaves under `S` what it leaves under `S'`**, of which `S` has the answers to all that is not an invocation, and to every invocation that the scan went through. -/
theorem asked_same (ne : ∃ Γ, K Γ) (hS : ∀ Γ, K Γ → Γ.S = S) (F : ∀ Γ, K Γ → Fits P Γ) (H : Calls S) (O : P.ours = false → OwnersPay S) (other : ∀ name, name ≠ sysInvoke → S name = S' name)
    (site : ∀ {s s' : St} {args : List E} {vs : List UInt64} {m m' : GuestMem}, (∀ Γ, K Γ → Inv P Γ s m) → invoked_ P s args = some s' → vals m args = some vs → S' sysInvoke vs m = some (0, m') → S sysInvoke vs m = some (0, m')) :
    ∀ (b : Stm) {s : St} {m m' : GuestMem} {r : Option St}, (∀ Γ, K Γ → Inv P Γ s m) → scan P b s = some r → b.eval S' fs (k + 1) d m = .ok m' → b.eval S fs (k + 1) d m = .ok m' := by
  have quiet : ∀ {b : Stm} {m m' : GuestMem}, b.asksNobody = true → b.eval S' fs (k + 1) d m = .ok m' → b.eval S fs (k + 1) d m = .ok m' := fun q e => by rw [quiet_same other fs _ _ _ q]; exact e
  have next : ∀ {b : Stm} {s : St} {m m' : GuestMem} {r : Option St}, (∀ Γ, K Γ → Inv P Γ s m) → scan P b s = some r → b.eval S fs (k + 1) d m = .ok m' → ∃ s', r = some s' ∧ ∀ Γ, K Γ → Inv P Γ s' m' := fun {b s m m' r} I h e => by
    have one : ∀ Γ, K Γ → Good P Γ m' r := fun Γ hk => scan_ok (F Γ hk) (by rw [hS _ hk]; exact H) (by rw [hS _ hk]; exact O) b (I Γ hk) h (by rw [hS _ hk]; exact e)
    obtain ⟨Γ₀, k₀⟩ := ne
    obtain ⟨s', e', -⟩ := one Γ₀ k₀
    refine ⟨s', e', fun Γ hk => ?_⟩
    obtain ⟨s₂, e₂, J⟩ := one Γ hk
    cases e'.symm.trans e₂; exact J
  intro b
  induction b with
  | skip | refuse | st => intro s m m' r I h e; exact quiet rfl e
  | call | raw => intro s m m' r I h e; cases h
  | sys name args =>
    intro s m m' r I h e
    by_cases nm : name = sysInvoke
    · subst nm
      obtain ⟨s', h', -⟩ := Option.map_eq_some_iff.1 (show (host P s sysInvoke args).map some = some r from h)
      unfold host at h'
      rw [ite_eq_left rfl] at h'
      obtain ⟨vs, hv, run⟩ := sys_ran e
      show Res.of ((vals m args).bind fun vs => (S sysInvoke vs m).bind fun (r, g') => if r = 0 then some g' else none) = _
      rw [hv, Option.bind_some, site I h' hv run]; rfl
    · exact quiet (bne_iff_ne.2 nm) e
  | ask name args out =>
    intro s m m' r I h e
    rw [scan] at h
    split at h
    · rename_i q; obtain ⟨rfl, -, -⟩ := q; exact quiet (show (sysGetReturnData != sysInvoke) = true by decide) e
    · cases h
  | loop b t =>
    intro s m m' r I h e
    obtain ⟨s', h', -⟩ := Option.map_eq_some_iff.1 (show ((Stm.loop b t).foot.bind fun W => write P s W []).map some = some r from h)
    obtain ⟨W, hW, -⟩ := Option.bind_eq_some_iff.1 h'
    exact quiet (foot_quiet _ hW) e
  | ite t a b iha ihb =>
    intro s m m' r I h e
    have h : ways P s t (scan P a) (scan P b) = some r := h
    change (match t.val m with | none => Res.no | some true => a.eval S' fs (k + 1) d m | some false => b.eval S' fs (k + 1) d m) = .ok m' at e
    show (match t.val m with | none => Res.no | some true => a.eval S fs (k + 1) d m | some false => b.eval S fs (k + 1) d m) = .ok m'
    cases v : t.val m with
    | none => rw [v] at e; cases e
    | some x =>
      obtain ⟨s₁, r₁, I₁, h₁⟩ := ways_case ne F I v h
      cases x <;> rw [v] at e
      · exact ihb I₁ h₁ e
      · exact iha I₁ h₁ e
  | «unless» t b ih =>
    intro s m m' r I h e
    rw [scan] at h
    split at h
    · rename_i q; exact quiet (whole_quiet q) e
    · show (match t.val m with | none => Res.no | some true => .ok m | some false => b.eval S fs (k + 1) d m) = .ok m'
      rcases unless_ok e with ⟨v, rfl⟩ | ⟨v, e⟩
      · rw [v]
      · obtain ⟨s₁, r₁, I₁, h₁⟩ := ways_case ne F I v h
        rw [v]; exact ih I₁ h₁ e
  | seq a b iha ihb =>
    intro s m m' r I h e
    obtain ⟨u, e1, e2⟩ := Res.bind_ok (show (a.eval S' fs (k + 1) d m).bind (fun u => b.eval S' fs (k + 1) d u) = .ok m' from e)
    have fin : a.eval S fs (k + 1) d m = .ok u → b.eval S fs (k + 1) d u = .ok m' → (Stm.seq a b).eval S fs (k + 1) d m = .ok m' := fun x y => by
      show (a.eval S fs (k + 1) d m).bind _ = _; rw [x]; exact y
    have plain : on (scan P a s) (scan P b) = some r → (Stm.seq a b).eval S fs (k + 1) d m = .ok m' := fun h => by
      obtain ⟨r1, h1, h2⟩ := on_ok h
      have a1 := iha I h1 e1
      obtain ⟨s1, rfl, I1⟩ := next I h1 a1
      exact fin a1 (ihb I1 (h2 _ rfl) e2)
    cases a with
    | «unless» t c =>
      rw [scan] at h
      split at h
      · rename_i q; exact quiet (whole_quiet q) e
      · split at h
        · rename_i q
          have q : c = put createF.cMetas 1 := of_decide_eq_true q
          subst q
          have a1 := quiet (b := .unless t (put createF.cMetas 1)) rfl e1
          rcases unless_ok e1 with ⟨v, rfl⟩ | ⟨v, e1⟩
          · obtain ⟨s₁, r₁, I₁, h₁⟩ := ways_case ne F I v h
            exact fin a1 (ihb I₁ h₁ e2)
          · obtain ⟨s₁, r₁, I₁, h₁⟩ := ways_case ne F I v h
            obtain ⟨r2, h2, h3⟩ := on_ok (show on (scan P (put createF.cMetas 1) s₁) (scan P b) = some r₁ from h₁)
            obtain ⟨s2, rfl, I2⟩ := next I₁ h2 (quiet rfl e1)
            exact fin a1 (ihb I2 (h3 _ rfl) e2)
        · exact plain h
    | _ =>
      rw [scan] at h
      · split at h
        · rename_i q; exact quiet (whole_quiet q) e
        · exact plain h
      · intro _ _ h; cases h

/-- And a handler does, whose functions the scan has written out. -/
theorem ends_same (ne : ∃ Γ, K Γ) (hS : ∀ Γ, K Γ → Γ.S = S) (F : ∀ Γ, K Γ → Fits P Γ) (H : Calls S) (O : P.ours = false → OwnersPay S) (other : ∀ name, name ≠ sysInvoke → S name = S' name)
    (site : ∀ {s s' : St} {args : List E} {vs : List UInt64} {m m' : GuestMem}, (∀ Γ, K Γ → Inv P Γ s m) → invoked_ P s args = some s' → vals m args = some vs → S' sysInvoke vs m = some (0, m') → S sysInvoke vs m = some (0, m'))
    {body : Stm} {ok : St → Bool} (h : ends P fs body ok = true) (deep : d + 2 < 63) {g : GuestMem} (hg : ∀ Γ, K Γ → Γ.g = g) (e : body.eval S' fs (k + 1) d g = .ok m') : body.eval S fs (k + 1 + 2) d g = .ok m' := by
  unfold ends at h
  rw [Bool.and_eq_true] at h
  have h := h.2
  have go : ∀ {r : Option St}, ((body.inl (fun _ => false) fs 2).bind fun b => scan P b (begins P)) = some r → body.eval S fs (k + 1 + 2) d g = .ok m' := fun hs => by
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
    have e := inl_ok (keep := fun _ => false) (fs' := fs) (fun _ e => by cases e) (k + 1) 2 body hb (Nat.le_refl _) e
    exact inl_back 2 (k + 1) body hb deep (asked_same ne hS F H O other site b (fun Γ hk => by rw [← hg Γ hk]; exact begins_ok (F Γ hk)) hs e)
  split at h
  · rename_i hs; exact go hs
  · rename_i hs; exact go hs
  · cases h
end
#assert_std_axioms inl_back invoked_laid asked_same ends_same
end AccountScan
end SolanaLift.Vault
