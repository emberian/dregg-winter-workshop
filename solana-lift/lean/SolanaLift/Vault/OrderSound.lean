-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Checks
import SolanaLift.Vault.OrderFill

/-!
# What a filled order was

`fill_accepts`: when the handler of `FILL` goes through, what it was given is an order of this vault, filled by the deposit it names, in time and for somebody (`Filled`). Of the vault: it is
this program's and not frozen, and the terms' scope is the hash of this program, the cluster and this vault, so an order of another vault, program or cluster is none here. Of the invoice: it
has the terms' scope and lamports and somebody who has them back, and its hash is in both fields of the terms that name it. These are the checks that `PanZk.Zkvm.SolanaSquaredBook.OrderFill`
asks of a fill (`Reads`, `Names`, `Orders.fill`). `expire_accepts` is the same of `EXPIRE`, after the order's time.

All of it is said of the memory the handler began with: the instruction's data at `D`, the vault's account at `V`, the program's address at `I`.
-/

namespace SolanaLift.Vault.OrderFill
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- Every load of an expression is of what the handler was given. -/
def Sees (g : GuestMem) : E → Prop
  | .lit _ => True
  | .ld w a o => Sees g a ∧ ∀ x, a.val g = some x → Given (x + off (.ofNat o)) (size w)
  | .bin _ a b => Sees g a ∧ Sees g b

theorem sees_val {g m : GuestMem} (f : Found g m) (F : Flat g) : ∀ {e : E}, Sees g e → e.val m = e.val g
  | .lit _, _ => rfl
  | .ld w a o, h => by
    simp only [E.val, sees_val f F h.1]
    cases e : a.val g with
    | none => rfl
    | some x => exact f.load F (h.2 x e)
  | .bin op a b, h => by simp only [E.val_bin, sees_val f F h.1, sees_val f F h.2]

/-- A pointer that a table has, into the input. -/
structure Points (g : GuestMem) (p : Nat) (D : UInt64) : Prop where
  table : heap ≤ p ∧ p + 8 ≤ heap + 288
  is : g.load .b8 (.ofNat p) = some D
  far : input ≤ D.toNat ∧ D.toNat < 2 ^ 40

theorem Points.num {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) : (UInt64.ofNat p).toNat = p := lit_toNat (by have := P.table; simp only [heap] at this; omega)

theorem Points.val {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) : (at_ p).val g = some D := by
  show (some (UInt64.ofNat p)).bind (fun a => g.load .b8 (a + off (.ofNat 0))) = _
  rw [show off (.ofNat 0) = 0 from by decide]; simpa using P.is

theorem Points.sees {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) : Sees g (at_ p) := by
  refine ⟨trivial, fun x e => ?_⟩
  cases e
  rw [show off (.ofNat 0) = 0 from by decide, UInt64.add_zero]
  exact .inr ⟨by rw [P.num]; exact P.table.1, by rw [P.num]; exact P.table.2⟩

theorem Points.sees_ld {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) (w : MemWidth) {o : Nat} (ho : o < 32768) : Sees g (.ld w (at_ p) o) := by
  refine ⟨P.sees, fun x e => ?_⟩
  rw [P.val] at e; cases e
  exact .inl (by rw [far_add P.far ho]; have := P.far.1; omega)

theorem Points.ld {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) (w : MemWidth) (o : Nat) : (E.ld w (at_ p) o).val g = g.load w (D + off (.ofNat o)) := by
  simp only [E.val, P.val, Option.bind_some]

theorem Points.sees_be {g : GuestMem} {p : Nat} {D : UInt64} (P : Points g p D) {o : Nat} (ho : o + 8 < 32768) : Sees g (be64 (at_ p) o) := by
  have b : ∀ k, k < 8 → Sees g (w1 (at_ p) (o + k)) := fun k hk => P.sees_ld .b1 (by omega)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b 0 (by omega), trivial⟩, b 1 (by omega)⟩, trivial⟩, b 2 (by omega)⟩, trivial⟩, b 3 (by omega)⟩, trivial⟩, b 4 (by omega)⟩, trivial⟩, b 5 (by omega)⟩, trivial⟩,
    b 6 (by omega)⟩, trivial⟩, b 7 (by omega)⟩

/-- The word at an offset from an address. -/
def at8 (g : GuestMem) (a : UInt64) (o : Nat) : Option UInt64 := g.load .b8 (a + off (.ofNat o))

/-- Bytes of the input are as they were. -/
theorem Found.bytes {g m : GuestMem} (f : Found g m) {a : UInt64} {n : Nat} (h : input ≤ a.toNat ∧ a.toNat + n < 2 ^ 41) : bytesAt m a n = bytesAt g a n := by
  obtain ⟨W, q, K⟩ := f
  refine List.map_congr_left fun i hi => K.byte _ fun ⟨w, hw, a1, a2⟩ => ?_
  have hi := List.mem_range.1 hi
  have := q w hw
  rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at a1 a2
  simp only [heap, input] at *; omega

theorem Found.trans {g m k : GuestMem} (a : Found g m) (b : Found m k) : Found g k := by
  obtain ⟨W, q, K⟩ := a
  obtain ⟨W', q', K'⟩ := b
  exact ⟨W ++ W', fun w hw => (List.mem_append.1 hw).elim (q w) (q' w), (K.mono fun w hw => List.mem_append_left _ hw).trans (K'.mono fun w hw => List.mem_append_right _ hw)⟩

theorem slices_found {g m : GuestMem} (K : Keeps [(slices, 192)] g m) : Found g m := ⟨_, fun w hw => by cases List.mem_singleton.1 hw; simp only [show slices = 12884902192 from rfl, show heap = 12884901888 from rfl]; omega, K⟩

theorem lit_val (g : GuestMem) (n : Nat) : (lit n).val g = some (.ofNat n) := rfl

/-! ## What was filled -/

/-- The scope of the terms at `D` is this vault's: `tag` is the seventeen bytes of its name. -/
def Scoped (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D V I : UInt64) : Prop :=
  ∃ tag : List UInt8, tag.length = 17 ∧ ∀ i, i < 4 →
    at8 g D (term 32 + 8 * i) = some (K (tag ++ bytesAt g I 32 ++ bytesAt g (D + 1) 32 ++ bytesAt g (V + .ofNat aKey) 32) i)

/-- The account at `V` is a vault of the program whose address is at `I`. -/
structure Ours (g : GuestMem) (V I : UInt64) : Prop where
  owner : ∀ i, i < 4 → ∃ x, at8 g V (aOwner + 8 * i) = some x ∧ at8 g I (0 + 8 * i) = some x
  size : at8 g V aLen = some (.ofNat vaultLen)
  name : at8 g V aData = some (.ofNat 0 + Kit.word "SSQVAULT")

structure Filled (S : Runtime) (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D V I : UInt64) : Prop where
  ours : Ours g V I
  live : g.load .b1 (V + off (.ofNat (aData + vFrozen))) = some 0
  scope : Scoped K g D V I
  /-- The invoice is for the vault of the terms, and of the terms' lamports, which are some. -/
  same_scope : ∀ i, i < 4 → ∃ x, at8 g D (tI + 8 + 8 * i) = some x ∧ at8 g D (term 32 + 8 * i) = some x
  amount : ∃ n, at8 g D (tI + 40) = some n ∧ (be64 ixd (term 184)).val g = some n
  /-- Somebody has them back from a frozen vault. -/
  back : ∃ w o x, (w, o) ∈ pieces 32 ∧ g.load w (D + off (.ofNat (tI + 98 + o))) = some x ∧ x ≠ 0
  /-- Both fields of the terms are the hash of the invoice that is shown. -/
  pin : ∀ i, i < 4 → at8 g D (term 192 + 8 * i) = some (K (bytesAt g (D + .ofNat tI) invoiceLen) i)
  commitment : ∀ i, i < 4 → at8 g D (term 256 + 8 * i) = some (K (bytesAt g (D + .ofNat tI) invoiceLen) i)
  payee : ∃ w o x, (w, o) ∈ pieces payeeLen ∧ g.load w (D + off (.ofNat (tP + o))) = some x ∧ x ≠ 0
  /-- By the clock that the runtime told. -/
  time : ∃ m m' t e, S sysClock [.ofNat clockAt] m = some (0, m') ∧ m'.load .b8 (.ofNat (clockAt + 32)) = some t ∧ expiry.val g = some e ∧ t ≤ e

theorem fillChecks_quiet : fillChecks.quiet = true := by decide +kernel
theorem expireChecks_quiet : expireChecks.quiet = true := by decide +kernel

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {fs : List Stm} {n d : Nat} {g : GuestMem} {D V I : UInt64}

/-- Words that `same` compared, read where the handler began. -/
theorem same_given (T : Tidy S) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r oa ob pa pb : Nat} {A B : UInt64}
    (PA : Points g pa A) (PB : Points g pb B) (ha : oa < 32000) (hb : ob < 32000) (mem : same r 32 (at_ pa) (at_ pb) oa ob ∈ s.atoms) :
    ∀ i, i < 4 → ∃ x, at8 g A (oa + 8 * i) = some x ∧ at8 g B (ob + 8 * i) = some x := by
  obtain ⟨m, m', f, -, e⟩ := atoms_held T q F h mem
  intro i hi
  obtain ⟨x, h1, h2⟩ := (same_words e).2 i hi
  rw [w8, sees_val f F (PA.sees_ld .b8 (by omega)), PA.ld] at h1
  rw [w8, sees_val f F (PB.sees_ld .b8 (by omega)), PB.ld] at h2
  exact ⟨x, h1, h2⟩

theorem nonzero_given (T : Tidy S) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r k oa pa : Nat} {A : UInt64}
    (PA : Points g pa A) (ha : oa + k < 32000) (hp : ∀ x ∈ pieces k, x.2 ≤ k) (mem : nonzero r k (at_ pa) oa ∈ s.atoms) :
    ∃ w o x, (w, o) ∈ pieces k ∧ g.load w (A + off (.ofNat (oa + o))) = some x ∧ x ≠ 0 := by
  obtain ⟨m, m', f, -, e⟩ := atoms_held T q F h mem
  obtain ⟨w, o, x, hw, hx, ne⟩ := nonzero_held e
  have := hp _ hw
  rw [sees_val f F (PA.sees_ld w (by simp only at this; omega)), PA.ld] at hx
  exact ⟨w, o, x, hw, hx, ne⟩

theorem must_given (T : Tidy S) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r : Nat} {t : Test}
    (sa : Sees g t.a) (sb : Sees g t.b) (mem : must r t ∈ s.atoms) : t.val g = some true := by
  obtain ⟨m, m', f, -, e⟩ := atoms_held T q F h mem
  have := must_held e
  simp only [Test.val, sees_val f F sa, sees_val f F sb] at this
  simpa only [Test.val] using this

/-- What `pinned` says: the terms' field is the hash of the invoice. -/
theorem pinned_given (T : Tidy S) (H : Hashes S K) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') (PD : Points g dataAt D)
    (mem : pinned ∈ s.atoms) : ∀ i, i < 4 → at8 g D (term 192 + 8 * i) = some (K (bytesAt g (D + .ofNat tI) invoiceLen) i) := by
  obtain ⟨m, m', f, Fm, e⟩ := atoms_held T q F h mem
  obtain ⟨p, h1, h2⟩ := Res.bind_ok (show ((hash (lit oPin) [(ixd + lit tI, lit invoiceLen)]).eval S fs (n + 1) d m).bind (fun g => (same 64 32 (lit oPin) ixd 0 (term 192)).eval S fs (n + 1) d g) = .ok m' from e)
  have k := foot_keeps T (n + 1) d _ _ (show (hash (lit oPin) [(ixd + lit tI, lit invoiceLen)]).foot = some _ from rfl) m p Fm h1
  have fp : Found m p := ⟨_, by decide +kernel, k⟩
  obtain ⟨m1, k1, e1⟩ := hash_ok H Fm (V := [(D + .ofNat tI, .ofNat invoiceLen)]) rfl (by decide) (fun j x y hx hy u ku => by
    cases j with
    | zero =>
      cases hx; cases hy
      refine ⟨?_, rfl⟩
      have fu := Found.trans f (slices_found ku)
      show ((at_ dataAt).val u).bind (fun a => ((lit tI).val u).map (a + ·)) = _
      rw [sees_val fu F PD.sees, PD.val]; rfl
    | succ j => simp at hx) h1
  intro i hi
  obtain ⟨x, a1, a2⟩ := (same_words h2).2 i hi
  rw [w8, show ixd = at_ dataAt from rfl, sees_val (Found.trans f fp) F (PD.sees_ld .b8 (by simp only [term, tT]; omega)), PD.ld] at a2
  have a1 : p.load .b8 (.ofNat oPin + .ofNat (8 * i)) = some x := by
    have : (w8 (lit oPin) (0 + 8 * i)).val p = p.load .b8 (.ofNat oPin + off (.ofNat (0 + 8 * i))) := rfl
    rwa [this, Nat.zero_add, off_nat (by omega)] at a1
  rw [e1 i hi] at a1
  rw [at8, a2, ← a1]
  have big : (UInt64.ofNat invoiceLen).toNat = invoiceLen := lit_toNat (by decide)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, big]
  rw [Found.bytes (Found.trans f (slices_found k1))]
  rw [UInt64.toNat_add, lit_toNat (show tI < 2 ^ 64 by decide)]
  have := PD.far; simp only [tI, tT, termsLen, invoiceLen, input] at *; omega

theorem scoped_given (T : Tidy S) (H : Hashes S K) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') (PD : Points g dataAt D)
    (PV : Points g (table + 8) V) (PI : Points g idAt I) (mem : ofScope ∈ s.atoms) : Scoped K g D V I := by
  obtain ⟨m, m', f, Fm, e⟩ := atoms_held T q F h mem
  obtain ⟨p, h1, h2⟩ := Res.bind_ok (show ((hash (lit oScope) [(lit oText, 17), (pid, 32), (genesis, 32), (acct 1 + lit aKey, 32)]).eval S fs (n + 1) d m).bind
    (fun g => (same 42 32 (lit oScope) ixd 0 (term 32)).eval S fs (n + 1) d g) = .ok m' from e)
  have k := foot_keeps T (n + 1) d _ _ (show (hash (lit oScope) [(lit oText, 17), (pid, 32), (genesis, 32), (acct 1 + lit aKey, 32)]).foot = some _ from rfl) m p Fm h1
  have fp : Found m p := ⟨_, by decide +kernel, k⟩
  obtain ⟨m1, k1, e1⟩ := hash_ok H Fm (V := [(.ofNat oText, 17), (I, 32), (D + 1, 32), (V + .ofNat aKey, 32)]) rfl (by decide) (fun j x y hx hy u ku => by
    have fu := Found.trans f (slices_found ku)
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 1, hx, hy => cases hx; cases hy; exact ⟨(sees_val fu F PI.sees).trans PI.val, rfl⟩
    | 2, hx, hy =>
      cases hx; cases hy; refine ⟨?_, rfl⟩
      show ((at_ dataAt).val u).bind (fun a => some (a + 1)) = _
      rw [sees_val fu F PD.sees, PD.val]; rfl
    | 3, hx, hy =>
      cases hx; cases hy; refine ⟨?_, rfl⟩
      show ((at_ (table + 8)).val u).bind (fun a => some (a + .ofNat aKey)) = _
      rw [sees_val fu F PV.sees, PV.val]; rfl
    | j + 4, hx, hy => simp at hx) h1
  have fm := Found.trans f (slices_found k1)
  refine ⟨bytesAt m1 (.ofNat oText) 17, by simp [bytesAt], fun i hi => ?_⟩
  obtain ⟨x, a1, a2⟩ := (same_words h2).2 i hi
  rw [w8, show ixd = at_ dataAt from rfl, sees_val (Found.trans f fp) F (PD.sees_ld .b8 (by simp only [term, tT]; omega)), PD.ld] at a2
  have a1 : p.load .b8 (.ofNat oScope + .ofNat (8 * i)) = some x := by
    have : (w8 (lit oScope) (0 + 8 * i)).val p = p.load .b8 (.ofNat oScope + off (.ofNat (0 + 8 * i))) := rfl
    rwa [this, Nat.zero_add, off_nat (by omega)] at a1
  rw [e1 i hi] at a1
  rw [at8, a2, ← a1]
  have l32 : (32 : UInt64).toNat = 32 := rfl
  have l17 : (17 : UInt64).toNat = 17 := rfl
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, l32, l17, List.append_assoc]
  have fD := PD.far; have fV := PV.far; have fI := PI.far
  rw [Found.bytes (a := I) fm (by simp only [input] at *; omega),
    Found.bytes (a := D + 1) fm (by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; simp only [input] at *; omega),
    Found.bytes (a := V + .ofNat aKey) fm (by rw [UInt64.toNat_add, lit_toNat (show aKey < 2 ^ 64 by decide)]; simp only [input, aKey] at *; omega)]

/-- What `timed` says of a bound that the handler was given. -/
theorem timed_given (T : Tidy S) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {t : Test} (mem : timed t ∈ s.atoms) :
    ∃ m m', S sysClock [.ofNat clockAt] m = some (0, m') ∧ Found g m' ∧ t.val m' = some true := by
  obtain ⟨m, m2, f, Fm, e⟩ := atoms_held T q F h mem
  obtain ⟨p, h1, h2⟩ := Res.bind_ok (show (clock.eval S fs (n + 1) d m).bind (fun g => (Stm.all [must 73 ⟨.sge, timeNow, 0⟩, must 74 t]).eval S fs (n + 1) d g) = .ok m2 from e)
  obtain ⟨u, h3, h4⟩ := Res.bind_ok (show ((must 73 ⟨.sge, timeNow, 0⟩).eval S fs (n + 1) d p).bind (fun g => (must 74 t).eval S fs (n + 1) d g) = .ok m2 from h2)
  have eu : u = p := by
    have k := must_held h3
    change (match Test.val p ⟨.sge, timeNow, 0⟩ with | none => Res.no | some true => .ok p | some false => .no) = _ at h3
    rw [k] at h3; cases h3; rfl
  subst eu
  have k := foot_keeps T (n + 1) d _ _ (show clock.foot = some _ from rfl) m u Fm h1
  have fu : Found m u := ⟨_, by decide +kernel, k⟩
  have h1 := Res.of_ok h1
  simp only [vals, E.val, lit, Option.bind_some, Option.map_some, Option.bind_eq_some_iff] at h1
  obtain ⟨⟨r, x⟩, hs, h1⟩ := h1
  dsimp only at h1
  split at h1
  · rename_i z; cases h1; subst z
    exact ⟨m, _, hs, Found.trans f fu, must_held h4⟩
  · cases h1

theorem ours_given (T : Tidy S) {s : Stm} (q : s.quiet = true) {g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') (PV : Points g (table + 8) V) (PI : Points g idAt I)
    (m1 : owned 10 (acct 1) ∈ s.atoms) (m2 : must 11 (eq (w8 (acct 1) aLen) (lit vaultLen)) ∈ s.atoms) (m3 : must 12 (eq (w8 (acct 1) aData) (.lit (Kit.word "SSQVAULT"))) ∈ s.atoms) :
    Ours g V I := by
  refine ⟨same_given T q F h PV PI (by decide) (by decide) m1, ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := eq_held (must_given T q F h (r := 11) (t := eq (w8 (acct 1) aLen) (lit vaultLen)) (PV.sees_ld .b8 (by decide)) trivial m2)
    cases h2; exact (PV.ld .b8 aLen).symm.trans h1
  · obtain ⟨x, h1, h2⟩ := eq_held (must_given T q F h (r := 12) (t := eq (w8 (acct 1) aData) (.lit (Kit.word "SSQVAULT"))) (PV.sees_ld .b8 (by decide)) trivial m3)
    cases h2
    rw [show UInt64.ofNat 0 + Kit.word "SSQVAULT" = Kit.word "SSQVAULT" from by simp]
    exact (PV.ld .b8 aData).symm.trans h1

/-- **A fill that goes through is of an order of this vault, by the deposit it names, in time.** -/
theorem fill_accepts (T : Tidy S) (H : Hashes S K) (F : Flat g) (PD : Points g dataAt D) (PV : Points g (table + 8) V) (PI : Points g idAt I) {g' : GuestMem}
    (h : fill.eval S fs (n + 1) d g = .ok g') : Filled S K g D V I := by
  obtain ⟨m, h, -⟩ := Res.bind_ok (show (fillChecks.eval S fs (n + 1) d g).bind (fun g => (record ++ deposit).eval S fs (n + 1) d g) = .ok g' from h)
  have q := fillChecks_quiet
  have pin := pinned_given T H q F h PD (by decide +kernel)
  refine ⟨ours_given T q F h PV PI (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_, scoped_given T H q F h PD PV PI (by decide +kernel), ?_, ?_, ?_, pin, ?_, ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := eq_held (must_given T q F h (r := 13) (t := eq (w1 (acct 1) (aData + vFrozen)) 0) (PV.sees_ld .b1 (by decide)) trivial (by decide +kernel))
    cases h2; exact (PV.ld .b1 _).symm.trans h1
  · exact same_given T q F h (r := 61) PD PD (by decide) (by decide) (by decide +kernel)
  · obtain ⟨x, h1, h2⟩ := eq_held (must_given T q F h (r := 62) (t := eq (w8 ixd (tI + 40)) (be64 ixd (term 184))) (PD.sees_ld .b8 (by decide)) (PD.sees_be (by decide)) (by decide +kernel))
    exact ⟨x, (PD.ld .b8 _).symm.trans h1, h2⟩
  · exact nonzero_given T q F h (r := 63) PD (by decide) (by decide) (by decide +kernel)
  · intro i hi
    obtain ⟨x, h1, h2⟩ := same_given T q F h (r := 65) (oa := term 256) (ob := term 192) PD PD (by decide) (by decide) (by decide +kernel) i hi
    rw [h1, ← h2]; exact pin i hi
  · have := nonzero_given T q F h (r := 76) (k := payeeLen) (oa := tP) PD (by decide) (by decide) (by decide +kernel)
    exact this
  · obtain ⟨m0, m1, e, f, t⟩ := timed_given T q F h (t := le timeNow expiry) (by decide +kernel)
    obtain ⟨x, y, h1, h2, l⟩ := Test.held t
    refine ⟨m0, m1, x, y, e, ?_, ?_, by simpa [evalJcc64, le] using l⟩
    · have : timeNow.val m1 = m1.load .b8 (.ofNat (clockAt + 32) + off (.ofNat 0)) := rfl
      change timeNow.val m1 = some x at h1
      rw [this, show off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at h1
      exact h1
    · exact (sees_val f F (PD.sees_be (by decide))).symm.trans h2

/-- An order that expires is one of this vault, frozen or not, and its time is over. -/
structure Expired (S : Runtime) (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D V I : UInt64) : Prop where
  ours : Ours g V I
  scope : Scoped K g D V I
  time : ∃ m m' t e, S sysClock [.ofNat clockAt] m = some (0, m') ∧ m'.load .b8 (.ofNat (clockAt + 32)) = some t ∧ expiry.val g = some e ∧ e < t

/-- **An order expires after its time alone.** -/
theorem expire_accepts (T : Tidy S) (H : Hashes S K) (F : Flat g) (PD : Points g dataAt D) (PV : Points g (table + 8) V) (PI : Points g idAt I) {g' : GuestMem}
    (h : expire.eval S fs (n + 1) d g = .ok g') : Expired S K g D V I := by
  obtain ⟨m, h, -⟩ := Res.bind_ok (show (expireChecks.eval S fs (n + 1) d g).bind (fun g => record.eval S fs (n + 1) d g) = .ok g' from h)
  have q := expireChecks_quiet
  refine ⟨ours_given T q F h PV PI (by decide +kernel) (by decide +kernel) (by decide +kernel), scoped_given T H q F h PD PV PI (by decide +kernel), ?_⟩
  obtain ⟨m0, m1, e, f, t⟩ := timed_given T q F h (t := lt expiry timeNow) (by decide +kernel)
  obtain ⟨y, x, h2, h1, l⟩ := Test.held t
  refine ⟨m0, m1, x, y, e, ?_, ?_, by simpa [evalJcc64, lt] using l⟩
  · have : timeNow.val m1 = m1.load .b8 (.ofNat (clockAt + 32) + off (.ofNat 0)) := rfl
    change timeNow.val m1 = some x at h1
    rw [this, show off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at h1
    exact h1
  · exact (sees_val f F (PD.sees_be (by decide))).symm.trans h2

/-- **No order is both filled and expired at one time.** The two ask the clock for the two sides of the one bound. -/
theorem not_both {t e : UInt64} (a : t ≤ e) (b : e < t) : False := by
  have := UInt64.le_iff_toNat_le.mp a; have := UInt64.lt_iff_toNat_lt.mp b; omega

#assert_std_axioms fill_accepts expire_accepts

end
end SolanaLift.Vault.OrderFill
