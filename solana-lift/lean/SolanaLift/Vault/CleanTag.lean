-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanLife
import SolanaLift.Vault.Inline

/-! # The seven handlers preserve the opcode word

The account walk bounds the pointers in the table. The checker below follows
the copies of these pointers in handler scratch, the seed count in `createF`,
and the byte index in `claimExit`. Thus even stores with nonconstant addresses
are known to miss the dispatch word. -/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

namespace Tag

def scratch : List Nat :=
  [cVault, cOutbox, cDest, cOpener, cReserve, cByteOff, cSeeds, createF.cMetas]
def words : List Nat := [tagAt, countAt, table + 8 * 6] ++
  ((List.range 5).map (fun i => table + 8 * i)) ++ scratch

def Kept (g m : GuestMem) : Prop := ∀ p ∈ words, p ∉ scratch → wd m p = wd g p

theorem Kept.refl (g : GuestMem) : Kept g g := fun _ _ _ => rfl

theorem Kept.trans {g m u : GuestMem} (a : Kept g m) (b : Kept m u) : Kept g u :=
  fun p hp np => (b p hp np).trans (a p hp np)

def Same (g m : GuestMem) : Prop := Flat m ∧ ∀ p ∈ words, wd m p = wd g p

end Tag

/-- Besides the footprints of the ordinary syscalls, CPI at the program's
instruction and account-info buffers and reading the return data into its
own buffer leave the dispatch word and the separate pointer slots alone. -/
structure Frames (S : Runtime) : Prop where
  tidy : Tidy' S
  invoke : ∀ {g m : GuestMem} {n b k : UInt64}, Flat g → n.toNat ≤ 4 →
    S sysInvoke [.ofNat ixAt, .ofNat infosAt, n, b, k] g = some (0, m) → Tag.Same g m
  result : ∀ {g m : GuestMem} {r : UInt64}, Flat g →
    S sysGetReturnData [.ofNat cRetBuf, 8, .ofNat cRetProg] g = some (r, m) → Tag.Same g m

namespace Tag
variable {S : Runtime} {g m u : GuestMem} {n d p : Nat} {x y : UInt64}
  {N M : List Nat} {a v : E} {fs : List Stm}

def Pt (x : UInt64) : Prop := input ≤ x.toNat ∧ x.toNat < 2 ^ 40

def Valid (p : Nat) (x : UInt64) : Prop :=
  if p = cSeeds then x = 3 else if p = createF.cMetas then x.toNat ≤ 4
  else if p = cByteOff then x.toNat < 2 ^ 62 else Pt x

/-- N records the slots initialized along this path. The one additional
table entry used as a store destination in the SPL enqueue branch becomes
available at that branch's count check. -/
structure Ready (g : GuestMem) (N : List Nat) : Prop where
  flat : Flat g
  extra : wd g countAt = some 8 → ∀ x, wd g (table + 8 * 6) = some x → Pt x
  slots : ∀ p ∈ N, p ∈ words ∧ ∀ x, wd g p = some x → Valid p x

theorem small : ∀ p ∈ words, p + 8 ≤ input := by decide +kernel

theorem Ready.sub (R : Ready g N) (h : ∀ p ∈ M, p ∈ N) : Ready g M :=
  ⟨R.flat, R.extra, fun p hp => R.slots p (h p hp)⟩

theorem Ready.same (R : Ready g N) (e : Same g m) : Ready m N ∧ Kept g m := by
  refine ⟨⟨e.1, ?_, fun p hp => ⟨(R.slots p hp).1, ?_⟩⟩, fun p hp _ => e.2 p hp⟩
  · rw [e.2 countAt (by decide), e.2 (table + 8 * 6) (by decide)]
    exact R.extra
  · rw [e.2 p (R.slots p hp).1]
    exact (R.slots p hp).2

theorem kept {W : List (Nat × Nat)} (F : Flat g) (K : Keeps W g m)
    (h : ∀ p ∈ words, Off W p 8) : Same g m := by
  refine ⟨K.flat, fun p hp => K.wd F ?_ (h p hp)⟩
  have := small p hp
  unfold input at this
  omega

def ptr (N : List Nat) (a : E) : Bool :=
  N.any fun p => p != cByteOff && p != cSeeds && p != createF.cMetas && decide (a = at_ p)

theorem ptr_ok (R : Ready g N) (h : ptr N a = true) (l : a.val g = some x) : Pt x := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rw [h.2, at_val] at l
  simpa only [Valid, h.1.1.1, h.1.1.2, h.1.2, ↓reduceIte] using (R.slots p hp).2 _ l

def index : E := lit (aData + obBitmap) + .bin .rsh (w8 ixd cxExitIdx) 3

def init (N : List Nat) (p : Nat) (v : E) : Bool :=
  if p = cSeeds then decide (v = 3) else if p = createF.cMetas then decide (v = 1 ∨ v = 2)
  else if p = cByteOff then decide (v = index) else ptr N v

theorem init_ok (R : Ready g N) (h : init N p v = true) (l : v.val g = some x) : Valid p x := by
  unfold init at h
  unfold Valid
  split at h
  · rename_i e
    rw [ite_eq_left e]
    rw [of_decide_eq_true h] at l
    cases l; rfl
  · rename_i e
    rw [ite_eq_right e]
    by_cases q : p = createF.cMetas
    · rw [ite_eq_left q] at h ⊢
      rcases of_decide_eq_true h with rfl | rfl <;> cases l <;> decide
    rw [ite_eq_right q] at h ⊢
    split at h
    · rename_i e'
      rw [ite_eq_left e']
      rw [of_decide_eq_true h] at l
      obtain ⟨y, z, h1, h2, rfl⟩ := E.bin_some l
      obtain ⟨b, c, _, hb, rfl⟩ := E.bin_some h2
      cases h1; cases hb
      show (UInt64.ofNat (aData + obBitmap) + (b >>> ((3 : UInt64) &&& 63))).toNat < _
      rw [UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show ((3 : UInt64) &&& 63).toNat % 64 = 3 by decide,
        show (UInt64.ofNat (aData + obBitmap)).toNat = 176 by decide]
      have := b.toNat_lt
      omega
    · rw [ite_eq_right (by assumption)]
      exact ptr_ok R h l

def seedAt : E := lit slices + .bin .lsh (at_ cSeeds) 4
def bitAt : E := at_ cOutbox + at_ cByteOff

/-- The destination is an input address, or one of the two extra seed
slice words. Even before using the bounds check, shifting an arbitrary
64-bit exit index by three leaves plenty of room to add the outbox base. -/
def indirect (N : List Nat) (a : E) (o : Nat) : Bool :=
  decide (o < 32768) &&
    (ptr N a ||
      (decide (a = bitAt) && N.contains cOutbox && N.contains cByteOff) ||
      (decide (a = seedAt) && N.contains cSeeds && decide (o = 0 ∨ o = 8)))

theorem indirect_ok {o : Nat} (R : Ready g N) (h : indirect N a o = true) (l : a.val g = some x)
    (w : MemWidth) : ∀ p ∈ words, Off [((x + off (.ofNat o)).toNat, size w)] p 8 := by
  simp only [indirect, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨ho, h⟩ := h
  have far : input ≤ x.toNat → x.toNat < 2 ^ 63 →
      ∀ p ∈ words, Off [((x + off (.ofNat o)).toNat, size w)] p 8 := by
    intro lo hi p hp q hq
    cases List.mem_singleton.mp hq
    left
    apply Nat.le_trans (small p hp)
    rw [off_nat ho, UInt64.toNat_add, lit_toNat (by omega)]
    omega
  rcases h with (h | ⟨⟨e, h1⟩, h2⟩) | ⟨⟨e, hs⟩, e'⟩
  · obtain ⟨lo, hi⟩ := ptr_ok R h l
    exact far lo (by omega)
  · subst a
    obtain ⟨b, c, hb, hc, rfl⟩ := E.bin_some l
    rw [at_val] at hb hc
    have hb : Pt b := (R.slots _ h1).2 _ hb
    have hc : c.toNat < 2 ^ 62 := (R.slots _ h2).2 _ hc
    obtain ⟨lo, hi⟩ := hb
    apply far
    · show input ≤ (b + c).toNat
      rw [UInt64.toNat_add]; omega
    · show (b + c).toNat < 2 ^ 63
      rw [UInt64.toNat_add]; omega
  · subst a
    obtain ⟨b, c, hb, hc, rfl⟩ := E.bin_some l
    obtain ⟨i, j, hi, hj, rfl⟩ := E.bin_some hc
    cases hb; cases hj
    rw [at_val] at hi
    have he : i = 3 := (R.slots _ hs).2 _ hi
    subst i
    rcases e' with rfl | rfl <;> cases w <;> decide +kernel

def fresh (N : List Nat) (p : Nat) (v : E) : List Nat :=
  let rest := N.filter (· != p)
  if init N p v then p :: rest else rest

theorem replace_ok (R : Ready g N) (hp : p ∈ scratch) (hv : v.val g = some y)
    (s : g.store .b8 (.ofNat p) y = some m) :
    Ready m (fresh N p v) ∧ Kept g m := by
  have K := store_keeps R.flat s
  have sep : ∀ p ∈ scratch, ∀ q ∈ words, q ≠ p → Off [(p, 8)] q 8 := by decide +kernel
  have pw : p ∈ words := List.mem_append_right _ hp
  have t : ∀ q ∈ words, q ≠ p → wd m q = wd g q := by
    intro q hq neq
    have a := small q hq; have b := small p pw
    simp only [input] at a b
    apply K.wd R.flat (by omega)
    rw [lit_toNat (by omega)]
    exact sep _ hp _ hq neq
  have dis : tagAt ≠ p ∧ countAt ≠ p ∧ table + 8 * 6 ≠ p :=
    (by decide +kernel : ∀ z ∈ scratch, tagAt ≠ z ∧ countAt ≠ z ∧ table + 8 * 6 ≠ z) p hp
  refine ⟨⟨K.flat, ?_, ?_⟩, fun q hq nq => t q hq (fun e => nq (e.symm ▸ hp))⟩
  · rw [t countAt (by decide) dis.2.1, t (table + 8 * 6) (by decide) dis.2.2]
    exact R.extra
  · intro q hq
    have old : q ∈ N.filter (· != p) → q ∈ words ∧ ∀ x, wd m q = some x → Valid q x := by
      intro keep
      obtain ⟨k, neq⟩ := List.mem_filter.mp keep
      rw [t q (R.slots q k).1 (bne_iff_ne.mp neq)]
      exact R.slots q k
    dsimp only [fresh] at hq
    split at hq
    · rename_i good
      rcases List.mem_cons.mp hq with rfl | h
      · refine ⟨pw, fun z ez => ?_⟩
        have h := store_load R.flat s
        cases h.symm.trans ez
        exact init_ok R good hv
      · exact old h
    · exact old hq

def clear (W : List (Nat × Nat)) : Bool := decide (∀ p ∈ words, Off W p 8)

def write (N : List Nat) (w : MemWidth) (a : E) (o : Nat) (v : E) : Option (List Nat) :=
  match a.const? with
  | some x =>
    let z := (x + off (.ofNat o)).toNat
    if clear [(z, size w)] then some N
    else if w = .b8 ∧ z ∈ scratch then some (fresh N z v) else none
  | none => if indirect N a o then some N else none

theorem write_ok {o : Nat} {w : MemWidth} (R : Ready g N) (h : write N w a o v = some M)
    (r : (Stm.st w a o v).eval S fs (n + 1) d g = .ok m) :
    Ready m M ∧ Kept g m := by
  have t := Res.of_ok r
  simp only [Option.bind_eq_some_iff] at t
  obtain ⟨x, hx, y, hy, s⟩ := t
  have K := store_keeps R.flat s
  unfold write at h
  split at h
  · rename_i z hz
    rw [E.const_val hz] at hx
    cases hx
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      exact R.same (kept R.flat K (of_decide_eq_true ok))
    · split at h
      · rename_i ok
        obtain ⟨rfl, hp⟩ := ok
        cases h
        apply replace_ok R hp hy
        rw [UInt64.ofNat_toNat]; exact s
      · cases h
  · split at h
    · rename_i ok
      cases h
      exact R.same (kept R.flat K (indirect_ok R ok hx w))
    · cases h

def moves (N : List Nat) (args : List E) : Bool :=
  match args with
  | [.bin .add a (.lit o), _, _] => ptr N a && decide (o.toNat < 32768)
  | _ => false

theorem args3 {a b c : E} {vs : List UInt64} (h : vals g [a, b, c] = some vs) :
    ∃ x y z, a.val g = some x ∧ vs = [x, y, z] := by
  obtain ⟨x, hx, r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨y, _, r⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨z, _, r⟩ := Option.bind_eq_some_iff.mp hc
  have e : cs = [z] := Option.some.inj r.symm
  exact ⟨x, y, z, hx, by rw [e]⟩

theorem moves_ok {args : List E} {vs : List UInt64} (R : Ready g N)
    (h : moves N args = true) (l : vals g args = some vs) :
    ∃ a b k, vs = [a, b, k] ∧ input ≤ a.toNat := by
  unfold moves at h
  split at h
  · obtain ⟨p, b, k, hp, rfl⟩ := args3 l
    obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hp
    cases hy
    simp only [Bool.and_eq_true] at h
    obtain ⟨ok, ho⟩ := h
    have ho := of_decide_eq_true ho
    obtain ⟨lo, hi⟩ := ptr_ok R ok hx
    refine ⟨_, b, k, rfl, ?_⟩
    unfold Bop.val
    rw [UInt64.toNat_add]; omega
  · cases h

def cpi (N : List Nat) (args : List E) : Bool :=
  match args with
  | [a, b, n, _, _] => decide (a = lit ixAt ∧ b = lit infosAt ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = at_ createF.cMetas ∧ createF.cMetas ∈ N))
  | _ => false

theorem cpi_ok {args : List E} {vs : List UInt64} (R : Ready g N) (h : cpi N args = true)
    (l : vals g args = some vs) :
    ∃ n b k, vs = [.ofNat ixAt, .ofNat infosAt, n, b, k] ∧ n.toNat ≤ 4 := by
  unfold cpi at h
  split at h
  · obtain ⟨rfl, rfl, cn⟩ := of_decide_eq_true h
    obtain ⟨x, hx, r⟩ := Option.bind_eq_some_iff.mp l
    cases hx
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨y, hy, r⟩ := Option.bind_eq_some_iff.mp hb
    cases hy
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨n, b, k, hn, rfl⟩ := args3 hc
    refine ⟨n, b, k, rfl, ?_⟩
    rcases cn with rfl | rfl | rfl | ⟨rfl, valid⟩
    · cases hn; decide
    · cases hn; decide
    · cases hn; decide
    · rw [at_val] at hn
      exact (R.slots _ valid).2 _ hn
  · cases h

def host (N : List Nat) (name : UInt32) (args : List E) : Bool :=
  if name = sysInvoke then cpi N args
  else if name = sysMemset ∨ name = sysMemcpy then moves N args
  else ((Stm.sys name args).foot.map clear).getD false

theorem host_ok {name : UInt32} {args : List E} (T : Frames S) (R : Ready g N)
    (h : host N name args = true) (r : (Stm.sys name args).eval S fs (n + 1) d g = .ok m) :
    Same g m := by
  have t := Res.of_ok r
  simp only [Option.bind_eq_some_iff] at t
  obtain ⟨vs, l, ⟨y, z⟩, e, t⟩ := t
  dsimp only at t
  split at t
  · rename_i h0
    cases t
    subst y
    unfold host at h
    split at h
    · rename_i hn
      subst name
      obtain ⟨n, b, k, rfl, le⟩ := cpi_ok R h l
      exact T.invoke R.flat le e
    · split at h
      · rename_i hn
        obtain ⟨a, b, k, rfl, lo⟩ := moves_ok R h l
        apply kept R.flat (T.tidy.moves _ _ _ _ _ _ _ hn R.flat e)
        intro p hp w hw
        cases List.mem_singleton.mp hw
        exact Or.inl (Nat.le_trans (small p hp) lo)
      · cases q : (Stm.sys name args).foot with
        | none => rw [q] at h; cases h
        | some W =>
          rw [q] at h
          exact kept R.flat (foot_keeps T.tidy.tidy _ _ _ _ q _ _ R.flat r) (of_decide_eq_true h)
  · cases t

theorem ask_ok (T : Frames S) (F : Flat g)
    (r : (Stm.ask sysGetReturnData [lit cRetBuf, 8, lit cRetProg] cRetLen).eval S fs (n + 1) d g =
      .ok m) : Same g m := by
  have t := Res.of_ok r
  obtain ⟨vs, l, t⟩ := Option.bind_eq_some_iff.mp t
  have v : vs = [.ofNat cRetBuf, 8, .ofNat cRetProg] := Option.some.inj l.symm
  subst vs
  obtain ⟨⟨y, z⟩, sy, st⟩ := Option.bind_eq_some_iff.mp t
  have H := T.result F sy
  have K := kept H.1 (store_keeps H.1 st) (by decide +kernel)
  exact ⟨K.1, fun p hp => (K.2 p hp).trans (H.2 p hp)⟩

def common (N M : List Nat) : List Nat := N.filter M.contains

theorem Ready.left (R : Ready g N) : Ready g (common N M) :=
  R.sub fun _ h => (List.mem_filter.mp h).1

theorem Ready.right (R : Ready g M) : Ready g (common N M) :=
  R.sub fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2

theorem Ready.eight (R : Ready g N) (r : (must 220 (eq (at_ countAt) 8)).eval S fs (n + 1) d g =
    .ok m) : Ready m ((table + 8 * 6) :: N) ∧ Kept g m := by
  obtain ⟨t, rfl⟩ := must_ok r
  obtain ⟨x, l, h⟩ := eq_held t
  cases h
  rw [at_val] at l
  refine ⟨⟨R.flat, R.extra, ?_⟩, Kept.refl _⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · exact ⟨by decide, R.extra l⟩
  · exact R.slots p h

/-- All control-flow paths are checked. A branch exports only facts common
to both arms, and a loop has to preserve the incoming facts. -/
def scan : Stm → List Nat → Option (List Nat)
  | .skip, N | .refuse _, N => some N
  | .call _, _ | .raw _, _ => none
  | .st w a o v, N => write N w a o v
  | .sys name args, N => if host N name args then some N else none
  | .ask name args out, N =>
    if name = sysGetReturnData ∧ args = [lit cRetBuf, 8, lit cRetProg] ∧ out = cRetLen then some N
    else none
  | .seq a b, N => (scan a N).bind (scan b)
  | .unless t s, N =>
    if t = eq (at_ countAt) 8 ∧ s = .refuse 220 then some ((table + 8 * 6) :: N)
    else (scan s N).map (common N)
  | .ite _ a b, N => (scan a N).bind fun M => (scan b N).map (common M)
  | .loop s _, N => if scan s N = some N then some N else none

theorem scan_ok (T : Frames S) : ∀ (k d : Nat) (s : Stm) {g m : GuestMem} {N M : List Nat},
    Ready g N → scan s N = some M → s.eval S fs k d g = .ok m → Ready m M ∧ Kept g m := by
  intro k
  induction k with
  | zero => intro d s g m N M R h r; cases r
  | succ n again =>
    intro d s
    induction s with
    | skip => intro g m N M R h r; cases h; cases r; exact ⟨R, Kept.refl _⟩
    | refuse => intro g m N M R h r; cases r
    | call | raw => intro g m N M R h r; cases h
    | st => intro g m N M R h r; exact write_ok R h r
    | sys name args =>
      intro g m N M R h r
      rw [scan] at h
      split at h
      · rename_i q
        cases h; exact R.same (host_ok T R q r)
      · cases h
    | ask name args out =>
      intro g m N M R h r
      rw [scan] at h
      split at h
      · rename_i q
        obtain ⟨rfl, rfl, rfl⟩ := q
        cases h; exact R.same (ask_ok T R.flat r)
      · cases h
    | seq a b ia ib =>
      intro g m N M R h r
      obtain ⟨P, ha, hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, ra, rb⟩ := Res.bind_ok r
      obtain ⟨U, ka⟩ := ia R ha ra
      obtain ⟨V, kb⟩ := ib U hb rb
      exact ⟨V, ka.trans kb⟩
    | «unless» t s ih =>
      intro g m N M R h r
      rw [scan] at h
      split at h
      · rename_i q
        obtain ⟨rfl, rfl⟩ := q
        cases h; exact R.eight r
      · obtain ⟨P, q, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases unless_ok r with ⟨_, rfl⟩ | ⟨_, r⟩
        · exact ⟨R.left, Kept.refl _⟩
        · obtain ⟨V, e⟩ := ih R q r
          exact ⟨V.right, e⟩
    | ite t a b ia ib =>
      intro g m N M R h r
      simp only [scan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P, ha, Q, hb, rfl⟩ := h
      change (match t.val g with
        | none => Res.no
        | some true => a.eval S fs (n + 1) d g
        | some false => b.eval S fs (n + 1) d g) = .ok m at r
      split at r
      · cases r
      · obtain ⟨V, e⟩ := ia R ha r
        exact ⟨V.left, e⟩
      · obtain ⟨V, e⟩ := ib R hb r
        exact ⟨V.right, e⟩
    | loop s t ih =>
      intro g m N M R h r
      have c := h
      rw [scan] at h
      split at h
      · rename_i q
        cases h
        obtain ⟨u, ra, rb⟩ := Res.bind_ok r
        obtain ⟨U, e⟩ := ih R q ra
        split at rb
        · cases rb
        · obtain ⟨V, f⟩ := again d _ U c rb
          exact ⟨V, e.trans f⟩
        · cases rb; exact ⟨U, e⟩
      · cases h

def checked (s : Stm) (N : List Nat) : Bool :=
  ((s.inl (fun _ => false) statements 1).bind (fun b => scan b N)).isSome

theorem checked_ok {s : Stm} (T : Frames S) (R : Ready g N) (h : checked s N = true)
    (r : s.eval S statements (n + 1) d g = .ok m) : Flat m ∧ Kept g m := by
  simp only [checked, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨M, b, hb, h⟩ := h
  have sh : Shares (fun _ => false) statements statements := fun _ e => by cases e
  have e := inl_ok sh _ _ _ hb (Nat.le_refl _) r
  obtain ⟨V, k⟩ := scan_ok T _ _ _ R h e
  exact ⟨V.flat, k⟩

def pointers (j : Nat) : List Nat := (List.range j).map (fun i => table + 8 * i)

theorem start {g₀ : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g₀ g c A L D l)
    {j : Nat} (hj : j ≤ c) (sm : j ≤ 5) : Ready g (pointers j) := by
  have pt : ∀ i, i < c → ∀ x, wd g (table + 8 * i) = some x → Pt x := by
    intro i hi x hx
    rw [B.walked.walk.table i hi] at hx
    cases hx
    have a := B.walked.walk.low i hi
    have z := B.walked.walk.top i hi
    have := B.walked.high
    unfold Pt
    rw [lit_toNat (by omega)]
    constructor <;> omega
  refine ⟨B.flat, ?_, ?_⟩
  · intro e
    rw [B.walked.count] at e
    have few := B.walked.few
    have h := congrArg UInt64.toNat (Option.some.inj e)
    rw [lit_toNat (by omega), show (8 : UInt64).toNat = 8 by decide] at h
    exact pt 6 (by omega)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    have e : table + 8 * i ∈ words ∧ table + 8 * i ≠ cSeeds ∧ table + 8 * i ≠ cByteOff ∧
        table + 8 * i ≠ createF.cMetas :=
      (by decide +kernel : ∀ q ∈ List.range 5, table + 8 * q ∈ words ∧ table + 8 * q ≠ cSeeds ∧
        table + 8 * q ≠ cByteOff ∧ table + 8 * q ≠ createF.cMetas) i (List.mem_range.mpr (by omega))
    refine ⟨e.1, ?_⟩
    simp only [Valid, e.2.1, e.2.2.1, e.2.2.2, ↓reduceIte]
    exact pt i (by omega)

theorem init_checked : checked initVault (pointers 3) = true := by decide +kernel
theorem enqueue_checked : checked enqueue (pointers 3) = true := by decide +kernel
theorem settle_checked : checked settle (pointers 4) = true := by decide +kernel
theorem claim_checked : checked claimExit (pointers 4) = true := by decide +kernel
theorem close_checked : checked closeConsumedInbox (pointers 4) = true := by decide +kernel
theorem reclaim_checked : checked reclaimUnconsumedInbox (pointers 3) = true := by decide +kernel
theorem escape_checked : checked escapeFrozen (pointers 5) = true := by decide +kernel

end Tag

open Tag in
/-- The seven actual statement bodies preserve the dispatch table's tag. -/
theorem Dispatched.tag {S : Runtime} {g₀ g m : GuestMem} {op c D l : Nat} {A L : Nat → Nat}
    (h : Dispatched S g m op) (B : Began g₀ g c A L D l) (T : Frames S)
    (count : 3 ≤ c ∧ (op = opClaimExit → 4 ≤ c) ∧ (op = opSettle → 7 ≤ c) ∧
      (op = opEscapeFrozen → 6 ≤ c) ∧ (op = opEnqueue → 4 ≤ c)) :
    wd m tagAt = wd g tagAt := by
  have counts := h.counts B
  have intro3 := Tag.start B count.1 (by decide)
  have done_ : Flat m ∧ Tag.Kept g m := by
    cases h with
    | initVault r => exact checked_ok T intro3 init_checked r
    | enqueue r => exact checked_ok T intro3 enqueue_checked r
    | settle r =>
      have := count.2.2.1 rfl
      exact checked_ok T (Tag.start B (j := 4) (by omega) (by decide)) settle_checked r
    | claimExit r =>
      exact checked_ok T (Tag.start B (count.2.1 rfl) (by decide)) claim_checked r
    | closeConsumedInbox r =>
      have : c = 4 := List.mem_singleton.mp counts
      exact checked_ok T (Tag.start B (j := 4) (by omega) (by decide)) close_checked r
    | reclaimUnconsumedInbox r => exact checked_ok T intro3 reclaim_checked r
    | escapeFrozen r =>
      have := count.2.2.2.1 rfl
      exact checked_ok T (Tag.start B (j := 5) (by omega) (by decide)) escape_checked r
  exact done_.2 _ (by decide) (by decide)

#assert_std_axioms Tag.checked_ok Tag.start Dispatched.tag
end SolanaLift.Vault.Clean
