-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeReady

/-!
# What the System program does for the vault is what the specification does

`system_does`: the invocations of one run, as the specification answered them, are what the vault's proofs take of a runtime (`Vault.SystemDoes`): a transfer, `CreateAccountAllowPrefund` with one that pays and without, `Assign`, and the four
instructions of the token programs. Of the token programs, whose files are on the chain, `Course.Tokens` is assumed; the System program is the specification's (`Svm.System.execute`). The run's invocations have to be careful (`Course.Careful`).
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

variable {c : Course}

/-! ## Words -/

theorem words_eq {x y : ByteArray} (hx : x.size = 32) (hy : y.size = 32) (h : ∀ j, j < 4 → loadLE x (8 * j) 8 = loadLE y (8 * j) 8) : x = y := by
  refine Cpi.ba_ext (by omega) fun i hi => ?_
  have e := h (i / 8) (by omega)
  have a := Bytes.le_loadLE x (8 * (i / 8)) 8 (by omega)
  have b := Bytes.le_loadLE y (8 * (i / 8)) 8 (by omega)
  rw [e, b] at a
  have : (y.extract (8 * (i / 8)) (8 * (i / 8) + 8)).get! (i % 8) = (x.extract (8 * (i / 8)) (8 * (i / 8) + 8)).get! (i % 8) := congrArg (fun b : ByteArray => b.get! (i % 8)) a
  rw [Cpi.get_extract _ _ _ _ (by omega), Cpi.get_extract _ _ _ _ (by omega), show 8 * (i / 8) + i % 8 = i by omega] at this
  exact this.symm

theorem of_word {v : Nat} {x : UInt64} (h : UInt64.ofNat v = x) (lt : v < 2 ^ 64) : v = x.toNat := by rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]

section
variable {g g' : Sbpf.GuestMem} {ix infos n : Nat} {a : Nat → Nat} {w : Nat → Bool} {ci : CpiInstr} {callee : InstrInfo} {U V : TxnCtx} {I : Nat → Nat} {m m' : Memory}

/-- The instruction is one of the System program, with these bytes of data. -/
theorem to_system (R : Ready c g g' ix infos n a w ci callee U V I m m') {metas data : Nat} {k len : UInt64} (T : ToSystem g ix metas data k len) : ci.programId = Pubkey.systemProgram ∧ ci.data.size = len.toNat ∧ Has m data ci.data := by
  obtain ⟨⟨p, p1, p2⟩, ⟨d, d1, d2⟩, l1, l2, -⟩ := R.words
  obtain ⟨s, s1, s2⟩ := T.program
  refine ⟨key_eq (words_eq (Pubkey.size_eq _) (Pubkey.size_eq _) fun j hj => ?_), of_word (T.len _ l1) l2, Has.at d1 (T.data _ d2)⟩
  have h := Has.at p1 (s1 _ p2)
  have z := h.word R.one (k := 8 * j) (by rw [Pubkey.size_eq]; omega)
  have := s2 j hj _ (by rw [R.before]; exact z)
  have := of_word this (loadLE8_lt _ _)
  rw [this]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide

/-- What is said of the data is so. -/
theorem data_word (R : Ready c g g' ix infos n a w ci callee U V I m m') {data o : Nat} {v : UInt64} (h : Has m data ci.data) (s : Says g .b8 (data + o) v) (fit : o + 8 ≤ ci.data.size) : loadLE callee.data o 8 = v.toNat := by
  rw [R.data]
  exact of_word (s _ (by rw [R.before]; exact h.word R.one fit)) (loadLE8_lt _ _)
theorem data_tag (R : Ready c g g' ix infos n a w ci callee U V I m m') {data : Nat} {v : UInt64} (h : Has m data ci.data) (s : Says g .b4 data v) (fit : 4 ≤ ci.data.size) : loadLE callee.data 0 4 = v.toNat := by
  rw [R.data]
  have lt := loadLE_lt ci.data 0 4
  exact of_word (s _ (by rw [R.before]; exact h.half R.one (k := 0) (by omega))) (Nat.lt_of_lt_of_le lt (by decide))

/-- The System program ran on the accounts that it was given. -/
theorem ran_system (R : Ready c g g' ix infos n a w ci callee U V I m m') (p : ci.programId = Pubkey.systemProgram) : ∃ (senv : System.Env) (T₁ : TxnCtx) (s' : TxnCtx × InstrInfo), (System.execute senv callee.data).run.run (T₁, callee) = (.ok (), s') ∧ V.accounts = s'.1.accounts ∧
    ∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) → T₁.accounts[I i]? = U.accounts[I i]? := by
  obtain ⟨u, hV, ok, -⟩ := R.out
  obtain ⟨senv, T₁, s', h1, h2, h3⟩ := system_outcome (by rw [← p]; exact R.prog) R.native ok
  exact ⟨senv, T₁, s', h1, by rw [hV]; exact h2, fun i hi wi => h3 _ (R.given_ i hi wi).2.1⟩

theorem lam_word (o : One m) {h k : Nat} {y : Account} (A : Agrees m h k y) : wd (guest m) (h + 72) = some (.ofNat y.lamports) := word_le o A.lam.2 A.lam.1

theorem sub_word {x : Nat} {k : UInt64} (h : k.toNat ≤ x) (lt : x < 2 ^ 64) : UInt64.ofNat (x - k.toNat) = UInt64.ofNat x - k := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  have := k.toNat_lt; omega
theorem add_word {x : Nat} {k : UInt64} : UInt64.ofNat (x + k.toNat) = UInt64.ofNat x + k := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  have := k.toNat_lt; omega
end

theorem cov_in {W : List (Nat × Nat)} {b k a n : Nat} (h : (b, k) ∈ W) (l : b ≤ a) (r : a + n ≤ b + k) : Cov W a n := ⟨_, h, l, r⟩

/-! ## Who is named -/

/-- Two accounts at the addresses `x` and `y`. -/
def pair (x y : Nat) (i : Nat) : Nat := if i = 0 then x else y

theorem points_two {g : Sbpf.GuestMem} {ix infos metas data a b : Nat} {len s1 s2 : UInt64} (T : ToSystem g ix metas data 2 len) (A : Named g metas infos 0 a s1) (B : Named g metas infos 1 b s2) : Points g ix infos metas 2 (pair a b) fun _ => true := by
  have two : ∀ i, i < 2 → i = 0 ∨ i = 1 := fun i h => by omega
  refine ⟨T.metas, T.count, by decide, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  all_goals rcases two i hi with rfl | rfl
  · exact A.place.2
  · exact B.place.2
  · exact A.key
  · exact B.key
  · exact A.writable
  · exact B.writable
  · exact A.info.1
  · exact B.info.1

theorem points_one {g : Sbpf.GuestMem} {ix infos metas data a : Nat} {len s1 : UInt64} (T : ToSystem g ix metas data 1 len) (A : Named g metas infos 0 a s1) : Points g ix infos metas 1 (fun _ => a) fun _ => true := by
  refine ⟨T.metas, T.count, by decide, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  all_goals obtain rfl : i = 0 := by omega
  · exact A.place.2
  · exact A.key
  · exact A.writable
  · exact A.info.1

section
variable {g g' : Sbpf.GuestMem} {ix infos metas data : Nat} {signers k : UInt64} {S : Vault.Runtime}

/-- **A transfer.** -/
theorem does_transfer (o : c.Older) (l : c.Clean) (hashed : c.Hashed) {a b : Nat} {n : UInt64} (f : c.CarefulAt [.ofNat ix, .ofNat infos, 2, signers, k] g) (hi : heap ≤ infos ∧ infos + 112 ≤ input) (T : ToSystem g ix metas data 2 12) (A : Named g metas infos 0 a 1) (B : Named g metas infos 1 b 0) (ap : Apart a b)
    (t : Says g .b4 data 2) (hn : Says g .b8 (data + 4) n) (h : c.recorded [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g')) : Moved g g' a b n ∧ Keeps [(infos, 112), (a + aLamports, 8), (b + aLamports, 8)] g g' := by
  have iR : input = 0x400000000 := rfl
  obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o l hashed f (n := 2) h (points_two T A B) (by omega)
  obtain ⟨p, sz, hd⟩ := to_system R T
  have sz : ci.data.size = 12 := sz
  obtain ⟨senv, T₁, s', ran, acc, same⟩ := ran_system R p
  have amount := data_word R hd hn (by omega)
  have go := run_transfer (by rw [R.data]; exact sz) (data_tag R hd t (by omega)) ran
  rw [amount] at go
  obtain ⟨Tt, Q⟩ := R.is
  have w0 : ∃ j, j < 2 ∧ (fun _ => true) j = true ∧ pair a b j = pair a b 0 := ⟨0, by decide, rfl, rfl⟩
  have w1 : ∃ j, j < 2 ∧ (fun _ => true) j = true ∧ pair a b j = pair a b 1 := ⟨1, by decide, rfl, rfl⟩
  have ne : I 0 ≠ I 1 := fun e => by
    have : a = b := (Q.same 0 1 (by decide) (by decide)).1 e
    unfold Apart at ap; have : aData = 88 := rfl; omega
  have i0 := Q.idx 0 (by decide); have i1 := Q.idx 1 (by decide)
  obtain ⟨U₁, x, y, rfl, hx, hy, -, le, fit, -, vx, vy⟩ := sys_transfer (by rw [i0, i1]; exact ne) go
  rw [i0, same 0 (by decide) w0] at hx
  rw [i1, same 1 (by decide) w1] at hy
  rw [i0] at vx; rw [i1] at vy
  dsimp only at acc
  rw [← acc] at vx vy
  obtain ⟨a1, -, -, x', x1, Ax, -⟩ := R.given_ 0 (by decide) w0
  obtain ⟨b1, -, -, y', y1, Ay, -⟩ := R.given_ 1 (by decide) w1
  rw [hx] at x1; cases x1
  rw [hy] at y1; cases y1
  have Ax : Agrees m a x.data.size x := Ax
  have Ay : Agrees m b y.data.size y := Ay
  obtain ⟨X, sw⟩ := R.back [(infos, 112), (a + aLamports, 8), (b + aLamports, 8)] fun i hi' wi z hz Az _ => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [hx] at hz; cases hz
      exact ⟨_, vx, .inl (cov_in (b := a + aLamports) (k := 8) (by simp) (Nat.le_refl _) (Nat.le_refl _)), .inr Ax.own, .inr ⟨rfl, Ax.data.1⟩, .inl rfl⟩
    · rw [hy] at hz; cases hz
      exact ⟨_, vy, .inl (cov_in (b := b + aLamports) (k := 8) (by simp) (Nat.le_refl _) (Nat.le_refl _)), .inr Ay.own, .inr ⟨rfl, Ay.data.1⟩, .inl rfl⟩
  have sx := (sw 0 (by decide) w0 _ _ hx vx).lam
  have sy := (sw 1 (by decide) w1 _ _ hy vy).lam
  have lx := Ax.lam.2; have ly := Ay.lam.2
  rw [R.before, R.now]
  refine ⟨⟨_, _, lam_word R.one Ax, lam_word R.one Ay, ?_, ?_, ?_, ?_⟩, X.keeps⟩
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lx]; exact le
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ly]; exact fit
  · rw [← sub_word le lx]; exact word_le X.one (by omega) sx
  · rw [← add_word]; exact word_le X.one fit sy

/-- **`Assign`.** -/
theorem does_assign (o : c.Older) (l : c.Clean) (hashed : c.Hashed) {a : Nat} (f : c.CarefulAt [.ofNat ix, .ofNat infos, 1, signers, k] g) (hi : heap ≤ infos ∧ infos + 56 ≤ input) (T : ToSystem g ix metas data 1 36) (A : Named g metas infos 0 a 1) (t : Says g .b4 data 1)
    (h : c.recorded [.ofNat ix, .ofNat infos, 1, signers, k] g = some (0, g')) : wd g' (a + aLen) = wd g (a + aLen) ∧ Keeps [(infos, 56), (a + aOwner, 48)] g g' := by
  have iR : input = 0x400000000 := rfl
  obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o l hashed f (n := 1) h (points_one T A) (by omega)
  obtain ⟨p, sz, hd⟩ := to_system R T
  have sz : ci.data.size = 36 := sz
  obtain ⟨senv, T₁, s', ran, acc, same⟩ := ran_system R p
  obtain ⟨Tt, Q⟩ := R.is
  have w0 : ∃ j, j < 1 ∧ (fun _ => true) j = true ∧ (fun _ => a) j = (fun _ => a) 0 := ⟨0, by decide, rfl, rfl⟩
  have i0 := Q.idx 0 (by decide)
  obtain ⟨U₁, x, y, rfl, hx, -, vy, el, ed⟩ := run_assign (by rw [R.data]; exact sz) (data_tag R hd t (by omega)) ran
  rw [i0, same 0 (by decide) w0] at hx
  rw [i0] at vy
  dsimp only at acc
  rw [← acc] at vy
  have al : ∀ W, Cov W (a + 40) 32 → ∀ i, i < 1 → (∃ j, j < 1 ∧ (fun _ => true) j = true ∧ (fun _ => a) j = (fun _ => a) i) → ∀ y, U.accounts[I i]? = some y → Agrees m ((fun _ => a) i) y.data.size y → (∃ j, j < 1 ∧ (fun _ => a) j = (fun _ => a) i ∧ wd g (infos + 56 * j + 16) = some (.ofNat y.data.size)) →
      ∃ v, V.accounts[I i]? = some v ∧ Allows W m infos 1 ((fun _ => a) i) y.data.size v := fun W cv i hi' wi z hz Az _ => by
    obtain rfl : i = 0 := by omega
    rw [hx] at hz; cases hz
    exact ⟨y, vy, .inr (by rw [el]; exact Az.lam.1), .inl cv, .inr ⟨by rw [ed], by rw [ed]; exact Az.data.1⟩, .inl (by rw [ed])⟩
  have X1 := (R.back [(a + 40, 32)] (al _ (cov_in (b := a + 40) (k := 32) (by simp) (Nat.le_refl _) (Nat.le_refl _)))).1
  have X2 := (R.back [(infos, 56), (a + aOwner, 48)] (al _ (cov_in (b := a + aOwner) (k := 48) (by simp) (Nat.le_refl _) (by show a + 40 + 32 ≤ a + 40 + 48; omega)))).1
  rw [R.before, R.now]
  have pl := A.place
  refine ⟨X1.keeps.load (guest_flat R.one) fun w hw => ?_, X2.keeps⟩
  obtain rfl := List.mem_singleton.1 hw
  have : aLen = 80 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  right; dsimp only; omega

/-- **`CreateAccountAllowPrefund`**, of the account at `t`: what it is afterwards. -/
theorem fresh_shown {t : Nat} {sp : UInt64} {o : Nat → UInt64} {m' : Memory} (o' : One m') {v : Account} (sh : Shown_ m' t 0 v) (hz : v.data = Bytes.zeros sp.toNat) (ho : ∀ j, j < 4 → UInt64.ofNat (loadLE v.owner.bytes (8 * j) 8) = o j)
    (hl : sp.toNat = 0 → wd (guest m') (t + aLen) = some 0) : Fresh (guest m') t sp o := by
  have zs : v.data.size = sp.toNat := by rw [hz]; exact Path.zeros_size _
  refine ⟨fun j hj => ?_, ?_, fun i hi => ?_⟩
  · rw [← ho j hj]
    have := sh.own.word o' (k := 8 * j) (by rw [Pubkey.size_eq]; omega)
    rw [Nat.add_assoc] at this; exact this
  · by_cases z : sp.toNat = 0
    · rw [hl z]; congr 1; exact (UInt64.toNat_inj.mp z).symm
    · have := word_le o' (by rw [zs]; exact sp.toNat_lt) (sh.len (by omega))
      rw [zs, UInt64.ofNat_toNat] at this; exact this
  · have := (sh.data i (by omega)).2
    rw [hz, Cpi.get_zeros] at this; exact this

/-- The owner that an instruction of 52 bytes says, by words. -/
theorem owner_words {k : Pubkey} {d : ByteArray} (sz : d.size = 52) (hk : k.bytes = d.extract 20 52) {o : Nat → UInt64} (ho : ∀ j, j < 4 → UInt64.ofNat (loadLE d (20 + 8 * j) 8) = o j) (j : Nat) (hj : j < 4) : UInt64.ofNat (loadLE k.bytes (8 * j) 8) = o j := by
  rw [hk, loadLE_extract _ _ _ _ _ (by rw [ByteArray.size_extract]; omega)]; exact ho j hj

/-- The word of a header's length, when the caller says that there is nothing. -/
theorem len_word {ci : CpiInstr} {callee : InstrInfo} {U V : TxnCtx} {I : Nat → Nat} {m m' : Memory} {n : Nat} {a : Nat → Nat} {w : Nat → Bool} (R : Ready c g g' ix infos n a w ci callee U V I m m') {i t : Nat} {v x : UInt64} (hi : i < n) (wi : ∃ j, j < n ∧ w j = true ∧ a j = a i) (et : a i = t)
    (sv : ∀ j, j < n → a j = t → Says g .b8 (infos + 56 * j + 16) v) (sh : Says g .b8 (t + aLen) v) (hx : ∀ y, U.accounts[I i]? = some y → UInt64.ofNat y.data.size = x) : wd g (t + aLen) = some x := by
  obtain ⟨-, -, rd, y, y1, -, j, j1, j2, j3⟩ := R.given_ i hi wi
  have ev := sv j j1 (j2.trans et) _ j3
  rw [et] at rd
  have r : Readable g (.ofNat (t + aLen)) (size .b8) := fun q hq => by
    rw [ofNat_plus, Nat.add_assoc]
    exact rd (aLen + q) (by show 80 + q < 88; simp only [size] at hq; omega)
  have F : Flat g := by rw [R.before]; exact guest_flat R.one
  have ld := load_word F r
  have := sh _ ld
  unfold wd; rw [ld, this, ← ev, hx y y1]

/-- **`CreateAccountAllowPrefund` with an account that pays.** -/
theorem does_create (o' : c.Older) (l : c.Clean) (hashed : c.Hashed) {t p : Nat} {n sp : UInt64} {o : Nat → UInt64} (f : c.CarefulAt [.ofNat ix, .ofNat infos, 2, signers, k] g) (hi : heap ≤ infos ∧ infos + 112 ≤ input) (T : ToSystem g ix metas data 2 52) (A : Named g metas infos 0 t 1) (B : Named g metas infos 1 p 1) (ap : Apart p t)
    (tg : Says g .b4 data 13) (hn : Says g .b8 (data + 4) n) (hsp : Says g .b8 (data + 12) sp) (ho : ∀ j, j < 4 → Says g .b8 (data + (20 + 8 * j)) (o j)) (h : c.recorded [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g')) :
    Moved g g' p t n ∧ Fresh g' t sp o ∧ Keeps [(infos, 112), (t + aOwner, 48 + sp.toNat), (p + aLamports, 8)] g g' := by
  have iR : input = 0x400000000 := rfl
  obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o' l hashed f (n := 2) h (points_two T A B) (by omega)
  obtain ⟨pr, sz, hd⟩ := to_system R T
  have sz : ci.data.size = 52 := sz
  obtain ⟨senv, T₁, s', ran, acc, same⟩ := ran_system R pr
  have amount := data_word R hd hn (by omega)
  have space := data_word R hd hsp (by omega)
  obtain ⟨Tt, Q⟩ := R.is
  have w0 : ∃ j, j < 2 ∧ (fun _ => true) j = true ∧ pair t p j = pair t p 0 := ⟨0, by decide, rfl, rfl⟩
  have w1 : ∃ j, j < 2 ∧ (fun _ => true) j = true ∧ pair t p j = pair t p 1 := ⟨1, by decide, rfl, rfl⟩
  have away : p ≠ t := fun e => by unfold Apart at ap; have : aData = 88 := rfl; omega
  have ne : I 0 ≠ I 1 := fun e => away ((Q.same 0 1 (by decide) (by decide)).1 e).symm
  have i0 := Q.idx 0 (by decide); have i1 := Q.idx 1 (by decide)
  obtain ⟨U₁, x, kk, hx, d0, hk, bt, vx, next⟩ := run_create (by rw [R.data]; exact sz) (data_tag R hd tg (by omega)) ran
  rw [i0, same 0 (by decide) w0] at hx
  rw [i0] at vx bt
  rw [space] at vx
  rw [amount] at next
  obtain ⟨t1, -, -, x', x1, Ax, -⟩ := R.given_ 0 (by decide) w0
  obtain ⟨p1, -, -, y, y1, Ay, -⟩ := R.given_ 1 (by decide) w1
  rw [hx] at x1; cases x1
  have Ax : Agrees m t x.data.size x := Ax
  have Ay : Agrees m p y.data.size y := Ay
  have lx := Ax.lam.2; have ly := Ay.lam.2
  have hy₁ : U₁.accounts[I 1]? = some y := by rw [bt.rest _ ne.symm, same 1 (by decide) w1]; exact y1
  -- After it.
  obtain ⟨vx, vy, le, fit⟩ : V.accounts[I 0]? = some { x with data := Bytes.zeros sp.toNat, owner := kk, lamports := x.lamports + n.toNat } ∧ V.accounts[I 1]? = some { y with lamports := y.lamports - n.toNat } ∧ n.toNat ≤ y.lamports ∧ x.lamports + n.toNat < 2 ^ 64 := by
    rw [acc]
    rcases next with ⟨z, rfl⟩ | ⟨-, -, go⟩
    · rw [z]; exact ⟨vx, hy₁, by omega, lx⟩
    · obtain ⟨U₂, x2, y2, rfl, hx2, hy2, -, le, fit, -, vx2, vy2⟩ := sys_transfer (by rw [i0, i1]; exact ne.symm) go
      rw [i1, hy₁] at hx2; cases hx2
      rw [i0, vx] at hy2; cases hy2
      rw [i1] at vx2; rw [i0] at vy2
      exact ⟨vy2, vx2, le, fit⟩
  have zs : (Bytes.zeros sp.toNat).size = sp.toNat := Path.zeros_size _
  have al : ∀ W, Cov W (t + 40) 40 → Cov W (t + 88) sp.toNat → (sp.toNat = 0 ∨ (Cov W infos 112 ∧ Cov W (t + 80) 8)) → Cov W (p + 72) 8 → ∀ i, i < 2 → (∃ j, j < 2 ∧ (fun _ => true) j = true ∧ pair t p j = pair t p i) → ∀ y, U.accounts[I i]? = some y → Agrees m (pair t p i) y.data.size y →
      (∃ j, j < 2 ∧ pair t p j = pair t p i ∧ wd g (infos + 56 * j + 16) = some (.ofNat y.data.size)) → ∃ v, V.accounts[I i]? = some v ∧ Allows W m infos 2 (pair t p i) y.data.size v := fun W c1 c2 c3 c4 i hi' wi z hz Az _ => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [hx] at hz; cases hz
      refine ⟨_, vx, .inl (c1.less (a' := t + 72) (by omega) (by omega)), .inl (c1.less (a' := t + 40) (by omega) (by omega)), .inl ?_, ?_⟩
      · rw [d0, zs, Nat.zero_max]; exact c2
      · rw [d0, zs]; exact c3.imp_left Eq.symm
    · rw [y1] at hz; cases hz
      exact ⟨_, vy, .inl c4, .inr Ay.own, .inr ⟨rfl, Ay.data.1⟩, .inl rfl⟩
  have aO : aOwner = 40 := rfl
  have aL : aLamports = 72 := rfl
  have aN : aLen = 80 := rfl
  have aD : aData = 88 := rfl
  obtain ⟨X, sw⟩ := R.back [(infos, 112), (t + aOwner, 48 + sp.toNat), (p + aLamports, 8)] (al _ (cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega)) (cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega))
    (.inr ⟨cov_in (b := infos) (k := 112) (by simp) (Nat.le_refl _) (Nat.le_refl _), cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega)⟩) (cov_in (b := p + aLamports) (k := 8) (by simp) (by omega) (by omega)))
  have sx := sw 0 (by decide) w0 _ _ hx vx
  have sy := (sw 1 (by decide) w1 _ _ y1 vy).lam
  have own := owner_words sz (by rw [← R.data]; exact hk) (o := o) fun j hj => ho j hj _ (by rw [R.before]; exact hd.word R.one (by omega))
  refine ⟨?_, ?_, by rw [R.before, R.now]; exact X.keeps⟩
  · rw [R.before, R.now]
    refine ⟨_, _, lam_word R.one Ay, lam_word R.one Ax, ?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ly]; exact le
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lx]; exact fit
    · rw [← sub_word le ly]; exact word_le X.one (by omega) sy
    · rw [← add_word]; exact word_le X.one fit sx.lam
  · rw [R.now]
    rw [d0] at sx
    refine fresh_shown X.one sx rfl own fun z => ?_
    -- Nothing was written there.
    have X2 := (R.back [(t + 40, 40), (p + 72, 8), (t + 88, 0)] (al _ (cov_in (b := t + 40) (k := 40) (by simp) (Nat.le_refl _) (Nat.le_refl _)) (by rw [z]; exact cov_in (b := t + 88) (k := 0) (by simp) (Nat.le_refl _) (Nat.le_refl _)) (.inl z) (cov_in (b := p + 72) (k := 8) (by simp) (Nat.le_refl _) (Nat.le_refl _)))).1
    obtain ⟨v, v1, v2⟩ := A.len
    have was := len_word (t := t) R (i := 0) (by decide) w0 rfl (v := v) (x := 0) (fun j hj e => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact v1
      · exact absurd e away) v2 fun y hy => by rw [hx] at hy; cases hy; rw [d0]; rfl
    rw [R.before] at was
    have pt := A.place; have pp := B.place
    refine (X2.keeps.load (guest_flat R.one) fun w hw => ?_).trans was
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold Apart at ap
    have s8 : size .b8 = 8 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega

/-- **And without one.** -/
theorem does_create_free (o' : c.Older) (l : c.Clean) (hashed : c.Hashed) {t : Nat} {n sp : UInt64} {o : Nat → UInt64} (f : c.CarefulAt [.ofNat ix, .ofNat infos, 1, signers, k] g) (hi : heap ≤ infos ∧ infos + 112 ≤ input) (T : ToSystem g ix metas data 1 52) (A : Named g metas infos 0 t 1)
    (tg : Says g .b4 data 13) (hn : Says g .b8 (data + 4) n) (hsp : Says g .b8 (data + 12) sp) (ho : ∀ j, j < 4 → Says g .b8 (data + (20 + 8 * j)) (o j)) (h : c.recorded [.ofNat ix, .ofNat infos, 1, signers, k] g = some (0, g')) :
    (∃ y, wd g (t + aLamports) = some y ∧ wd g' (t + aLamports) = some y) ∧ Fresh g' t sp o ∧ Keeps [(infos, 112), (t + aOwner, 48 + sp.toNat)] g g' := by
  have iR : input = 0x400000000 := rfl
  obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o' l hashed f (n := 1) h (points_one T A) (by omega)
  obtain ⟨pr, sz, hd⟩ := to_system R T
  have sz : ci.data.size = 52 := sz
  obtain ⟨senv, T₁, s', ran, acc, same⟩ := ran_system R pr
  have space := data_word R hd hsp (by omega)
  obtain ⟨Tt, Q⟩ := R.is
  have w0 : ∃ j, j < 1 ∧ (fun _ => true) j = true ∧ (fun _ => t) j = (fun _ => t) 0 := ⟨0, by decide, rfl, rfl⟩
  have i0 := Q.idx 0 (by decide)
  obtain ⟨U₁, x, kk, hx, d0, hk, bt, vx, next⟩ := run_create (by rw [R.data]; exact sz) (data_tag R hd tg (by omega)) ran
  rw [i0, same 0 (by decide) w0] at hx
  rw [i0] at vx bt
  rw [space] at vx
  have vx : V.accounts[I 0]? = some { x with data := Bytes.zeros sp.toNat, owner := kk } := by
    rcases next with ⟨z, rfl⟩ | ⟨-, two, -⟩
    · rw [acc]; exact vx
    · rw [Q.size] at two; omega
  obtain ⟨t1, -, -, x', x1, Ax, -⟩ := R.given_ 0 (by decide) w0
  rw [hx] at x1; cases x1
  have Ax : Agrees m t x.data.size x := Ax
  have lx := Ax.lam.2
  have zs : (Bytes.zeros sp.toNat).size = sp.toNat := Path.zeros_size _
  have al : ∀ W, Cov W (t + 40) 40 → Cov W (t + 88) sp.toNat → (sp.toNat = 0 ∨ (Cov W infos 56 ∧ Cov W (t + 80) 8)) → ∀ i, i < 1 → (∃ j, j < 1 ∧ (fun _ => true) j = true ∧ (fun _ => t) j = (fun _ => t) i) → ∀ y, U.accounts[I i]? = some y → Agrees m ((fun _ => t) i) y.data.size y →
      (∃ j, j < 1 ∧ (fun _ => t) j = (fun _ => t) i ∧ wd g (infos + 56 * j + 16) = some (.ofNat y.data.size)) → ∃ v, V.accounts[I i]? = some v ∧ Allows W m infos 1 ((fun _ => t) i) y.data.size v := fun W c1 c2 c3 i hi' wi z hz Az _ => by
    obtain rfl : i = 0 := by omega
    rw [hx] at hz; cases hz
    refine ⟨_, vx, .inl (c1.less (a' := t + 72) (by omega) (by omega)), .inl (c1.less (a' := t + 40) (by omega) (by omega)), .inl ?_, ?_⟩
    · rw [d0, zs, Nat.zero_max]; exact c2
    · rw [d0, zs]; exact c3.imp_left Eq.symm
  have aO : aOwner = 40 := rfl
  have aN : aLen = 80 := rfl
  obtain ⟨X, sw⟩ := R.back [(infos, 112), (t + aOwner, 48 + sp.toNat)] (al _ (cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega)) (cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega))
    (.inr ⟨cov_in (b := infos) (k := 112) (by simp) (Nat.le_refl _) (by omega), cov_in (b := t + aOwner) (k := 48 + sp.toNat) (by simp) (by omega) (by omega)⟩))
  have sx := sw 0 (by decide) w0 _ _ hx vx
  have own := owner_words sz (by rw [← R.data]; exact hk) (o := o) fun j hj => ho j hj _ (by rw [R.before]; exact hd.word R.one (by omega))
  refine ⟨?_, ?_, by rw [R.before, R.now]; exact X.keeps⟩
  · rw [R.before, R.now]
    exact ⟨_, lam_word R.one Ax, word_le X.one lx sx.lam⟩
  · rw [R.now]
    rw [d0] at sx
    refine fresh_shown X.one sx rfl own fun z => ?_
    have X2 := (R.back [(t + 40, 40), (t + 88, 0)] (al _ (cov_in (b := t + 40) (k := 40) (by simp) (Nat.le_refl _) (Nat.le_refl _)) (by rw [z]; exact cov_in (b := t + 88) (k := 0) (by simp) (Nat.le_refl _) (Nat.le_refl _)) (.inl z))).1
    obtain ⟨v, v1, v2⟩ := A.len
    have was := len_word (t := t) R (i := 0) (by decide) w0 rfl (v := v) (x := 0) (fun j hj e => by
      obtain rfl : j = 0 := by omega
      exact v1) v2 fun y hy => by rw [hx] at hy; cases hy; rw [d0]; rfl
    rw [R.before] at was
    have pt := A.place
    refine (X2.keeps.load (guest_flat R.one) fun w hw => ?_).trans was
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have s8 : size .b8 = 8 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega

/-- No region goes so far. -/
theorem far_away {m : Memory} (o : One m) {x : UInt64} (h : 2 ^ 43 ≤ x.toNat) : ¬ (memOf (guest m)).rd x := by
  have s1 := o.roSize; have s2 : m.stack.size = 262144 := o.stackSize; have s3 := o.heapSize; have s4 := o.inputSize
  show ¬ ((_ ∧ _ < 0x200000000 + m.stack.size) ∨ (_ ∧ _ < 0x400000000 + (inputOf_ m).size) ∨ (_ ∧ _ < 0x300000000 + m.heap.size) ∨ _ < m.rodata.size)
  omega

/-- The callee leaves as many accounts as there were. -/
theorem as_many {n : Nat} {env : ExecEnv} {U : TxnCtx} {callee : InstrInfo} {u : Nat} : (executeInstrN n env U callee u).txn.accounts.size = U.accounts.size :=
  (executeInstrN_keeps env (G := fun t => t.accounts.size = U.accounts.size) ⟨fun t i a _ _ h => by simpa [TxnCtx.setAccount] using h, fun t t' h _ k => by rw [h]; exact k⟩ n U.stack U callee u ⟨rfl, rfl⟩).1

/-- **The token programs.** -/
theorem does_token (o : c.Older) (l : c.Clean) (tk : c.Tokens) (hashed : c.Hashed) {n : Nat} {t : UInt64} {key : List UInt64} {a L : Nat → Nat} {w : Nat → Bool} (f : c.CarefulAt [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g) (hi : heap ≤ infos ∧ infos + 56 * n ≤ input) (hk : key ∈ Crossing.tokenKeys)
    (pr : ∃ s, Says g .b8 ix (.ofNat s) ∧ ∀ j, j < 4 → Says g .b8 (s + 8 * j) (key.getD j 0)) (h1 : Says g .b8 (ix + 8) (.ofNat metas)) (h2 : Says g .b8 (ix + 16) (.ofNat n)) (h3 : Says g .b8 (ix + 24) (.ofNat data))
    (ht : Says g .b1 data t) (tt : t ∈ Course.invokedTags) (each : ∀ i, i < n → Listed g metas infos i (a i) (w i) (L i)) (h : c.recorded [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g = some (0, g')) :
    Keeps ((infos, 56 * n) :: (List.range n).flatMap fun i => if w i then [(a i + aLamports, 8), (a i + aData, L i)] else []) g g' := by
  have iR : input = 0x400000000 := rfl
  obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o l hashed f h ⟨h1, h2, by omega, fun i hi => (each i hi).place.2, fun i hi => (each i hi).key, fun i hi => (each i hi).writable, fun i hi => (each i hi).info.1⟩ (by omega)
  obtain ⟨⟨p, p1, p2⟩, ⟨d, d1, d2⟩, -, -, pos⟩ := R.words
  obtain ⟨u, hV, ok, s, e, cm, asks⟩ := R.out
  -- It is a token program, by one of its four instructions.
  have key4 : ∀ q ∈ Crossing.tokenKeys, q.length = 4 := by decide
  have keys : (List.range 4).map (wordAt ci.programId.bytes) ∈ Crossing.tokenKeys := by
    obtain ⟨z, z1, z2⟩ := pr
    have hp := Has.at p1 (z1 _ p2)
    have : (List.range 4).map (wordAt ci.programId.bytes) = key := by
      refine List.ext_getElem (by rw [key4 key hk]; simp) fun j j1 j2 => ?_
      have j4 : j < 4 := by simpa using j1
      have := z2 j j4 _ (by rw [R.before]; exact hp.word R.one (k := 8 * j) (by rw [Pubkey.size_eq]; omega))
      rw [List.getElem_map, List.getElem_range, wordAt, loadLE64, this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j2]; rfl
    rw [this]; exact hk
  have tag : (callee.data.get! 0).toUInt64 ∈ Course.invokedTags := by
    have hd := Has.at d1 (h3 _ d2)
    have := ht _ (by rw [R.before]; exact hd.one R.one (k := 0) pos)
    rw [R.data, this]; exact tt
  have still := fun i a a' h1 h2 => (tk s e callee U u ci.programId cm asks R.prog keys ok i a a' h1 h2).2.2 tag
  have aL : aLamports = 72 := rfl
  have aD : aData = 88 := rfl
  have aN : aLen = 80 := rfl
  refine (?_ : Keeps _ g g')
  have X := (R.back ((infos, 56 * n) :: (List.range n).flatMap fun i => if w i then [(a i + aLamports, 8), (a i + aData, L i)] else []) fun i hi' ⟨j, hj, wj, aj⟩ y hy Ay ⟨q, hq, aq, len⟩ => ?_).1
  · rw [R.before, R.now]; exact X.keeps
  · have sz : I i < V.accounts.size := by rw [hV, as_many]; exact (Array.getElem?_eq_some_iff.1 hy).1
    have hv := Array.getElem?_eq_getElem sz
    obtain ⟨g1, g2⟩ := still (I i) y V.accounts[I i] hy (by rw [← hV]; exact hv)
    have mem : ∀ x, x ∈ [(a j + aLamports, 8), (a j + aData, L j)] → x ∈ (infos, 56 * n) :: (List.range n).flatMap fun i => if w i then [(a i + aLamports, 8), (a i + aData, L i)] else [] := fun x hx =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by rw [wj]; exact hx⟩)
    -- The length that is said of it in place `j` is the account's.
    have le : y.data.size ≤ L j := by
      have e1 := (each q hq).len.1 _ len
      obtain ⟨-, -, rd, -⟩ := R.given_ i hi' ⟨j, hj, wj, aj⟩
      have r : Readable g (.ofNat (a i + aLen)) (size .b8) := fun q hq => by
        rw [ofNat_plus, Nat.add_assoc]
        exact rd (aLen + q) (by show 80 + q < 88; simp only [size] at hq; omega)
      have ld := load_word (show Flat g by rw [R.before]; exact guest_flat R.one) r
      have e2 := (each q hq).len.2 _ (by rw [aq]; exact ld)
      have e3 := (each j hj).len.2 _ (by rw [aj]; exact ld)
      have small : y.data.size < 2 ^ 64 := by
        refine Classical.byContradiction fun big => ?_
        have pl := (each i hi').place.2
        have rd := (Ay.data.1 (2 ^ 43 - (a i + 88)) (by omega)).1
        exact far_away R.one (x := .ofNat (a i + 88 + (2 ^ 43 - (a i + 88)))) (by rw [UInt64.toNat_ofNat']; omega) rd
      have := congrArg UInt64.toNat (e1.trans (e2.symm.trans e3))
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
      rw [this]; exact Nat.mod_le _ _
    refine ⟨_, hv, .inl (cov_in (mem _ (by simp : (a j + aLamports, 8) ∈ _)) (by omega) (by omega)), .inr (by rw [g1]; exact Ay.own), .inl ?_, .inl g2.symm⟩
    rw [g2, Nat.max_self]
    exact cov_in (mem _ (by simp : (a j + aData, L j) ∈ _)) (by omega) (by omega)
end

/-- **What the careful invocations of this run left is what the vault's proofs ask of the System program and of the token programs.** `S` answers an invocation as the specification did in the run, or not at all. -/
theorem careful_does (c : Course) (o : c.Older) (l : c.Clean) (t : c.Tokens) (z : c.Hashed) {S : Vault.Runtime} (h : ∀ {vs g x}, S sysInvoke vs g = some x → c.recorded vs g = some x ∧ c.CarefulAt vs g) : SystemDoes S where
  transfer := fun _ hi T A B ap tg hn ran => does_transfer o l z (h ran).2 hi T A B ap tg hn (h ran).1
  create := fun _ hi T A B ap tg hn hs ho ran => does_create o l z (h ran).2 hi T A B ap tg hn hs ho (h ran).1
  createFree := fun _ hi T A tg hn hs ho ran => does_create_free o l z (h ran).2 hi T A tg hn hs ho (h ran).1
  assign := fun _ hi T A tg ran => does_assign o l z (h ran).2 hi T A tg (h ran).1
  token := fun _ hi hk pr h1 h2 h3 ht tt each ran => does_token o l t z (h ran).2 hi hk pr h1 h2 h3 ht (List.mem_append_left _ tt) each (h ran).1

theorem system_does (c : Course) (o : c.Older) (l : c.Clean) (t : c.Tokens) (f : c.Careful) {S : Vault.Runtime} (h : ∀ vs g, S sysInvoke vs g = c.recorded vs g) : SystemDoes S :=
  careful_does c o l t f.hashed fun ran => by rw [h] at ran; exact ⟨ran, f.one ran⟩

#assert_std_axioms careful_does system_does
end SolanaLift.Ran
