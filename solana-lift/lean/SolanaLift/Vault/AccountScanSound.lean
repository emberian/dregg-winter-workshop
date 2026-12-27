-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScan
import SolanaLift.Vault.CleanDispatch

/-!
# What the scan of a handler says holds of its runs

`Calls` is what is asked of the runtime. `Inv` is the meaning of a state of the scan: the watched ranges of the account are byte for byte what they were
(`Core.fixed`), and its lamports and `sol_reserve` are as the state says (`Track`). `scan_ok` carries it through a handler, and `ends_ok` from the walk of the
accounts to the handler's end.
-/

namespace SolanaLift.Vault.AccountScan
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## The runtime -/

/-- What is asked of the runtime. Its functions of memory write where they are told (`Tidy'`), the System program does what it does (`SystemDoes`), and two things that the vault before this one had no need of.

An invocation changes in the caller's memory only the lamports and the data of the accounts that the instruction gives as writable, and what the caller's description of an account says of it.
`SystemDoes.token` says so of a token program's `Transfer`, `SetAuthority`, `Burn` and `InitializeAccount3`; `token` says it of `TransferChecked` and `GetAccountDataSize`. Neither gives an account another
owner or another length.

`sol_get_return_data` writes the bytes it is asked for and the 32 of a program's address. -/
structure Calls (S : Runtime) : Prop where
  tidy : Tidy' S
  system : SystemDoes S
  token : ∀ {g g' : GuestMem} {ix infos metas data n : Nat} {signers k t : UInt64} {key : List UInt64} {a L : Nat → Nat} {w : Nat → Bool}, Flat g → heap ≤ infos ∧ infos + 56 * n ≤ input → key ∈ Crossing.tokenKeys →
    (∃ s, Says g .b8 ix (.ofNat s) ∧ ∀ j, j < 4 → Says g .b8 (s + 8 * j) (key.getD j 0)) → Says g .b8 (ix + 8) (.ofNat metas) → Says g .b8 (ix + 16) (.ofNat n) → Says g .b8 (ix + 24) (.ofNat data) →
    Says g .b1 data t → t ∈ [(12 : UInt64), 21] → (∀ i, i < n → Listed g metas infos i (a i) (w i) (L i)) → S sysInvoke [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g = some (0, g') →
    Keeps ((infos, 56 * n) :: (List.range n).flatMap fun i => if w i then [(a i + aLamports, 8), (a i + aData, L i)] else []) g g'
  result : ∀ {g g' : GuestMem} {r : UInt64}, Flat g → S sysGetReturnData [.ofNat cRetBuf, 8, .ofNat cRetProg] g = some (r, g') → Keeps [(cRetBuf, 8), (cRetProg, 32)] g g'

/-- The System program takes lamports only from an account that it owns, as every program does (`ExternalAccountLamportSpend`): who pays for an account that is made, and who sends lamports, is the System program's, if it pays anything. -/
structure OwnersPay (S : Runtime) : Prop where
  create : ∀ {g g' : GuestMem} {ix infos metas data t p : Nat} {signers k n : UInt64}, Flat g → heap ≤ infos ∧ infos + 112 ≤ input → ToSystem g ix metas data 2 52 →
    Named g metas infos 0 t 1 → Named g metas infos 1 p 1 → Apart p t → Says g .b4 data 13 → Says g .b8 (data + 4) n → S sysInvoke [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g') →
    n ≠ 0 → ∀ j, j < 4 → wd g (p + (aOwner + 8 * j)) = some 0
  transfer : ∀ {g g' : GuestMem} {ix infos metas data a b : Nat} {signers k n : UInt64}, Flat g → heap ≤ infos ∧ infos + 112 ≤ input → ToSystem g ix metas data 2 12 →
    Named g metas infos 0 a 1 → Named g metas infos 1 b 0 → Apart a b → Says g .b4 data 2 → Says g .b8 (data + 4) n → S sysInvoke [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g') →
    n ≠ 0 → ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0

/-- What the rent sysvar told this run a byte costs, by either of the two thresholds. -/
def RentSaid (S : Runtime) (per : UInt64) : Prop :=
  ∃ u u' x, Flat u ∧ S sysRent [.ofNat rentAt] u = some (0, u') ∧ wd u' rentAt = some x ∧ (per = x ∨ per = x + x)

/-! ## The setting -/

/-- A run of a handler: the runtime, the memory it begins with, where its accounts are (`Walked`), which one is watched and the amount.
Without `on` none is watched, and what the scan says is of the heap and of the accounts alone. -/
structure Ctx where
  S : Runtime
  g : GuestMem
  c : Nat
  A : Nat → Nat
  L : Nat → Nat
  D : Nat
  l : Nat
  i : Nat
  n : UInt64
  /-- Used only by a scan resumed with explicitly established saved words. -/
  snapshot : GuestMem
  on : Prop

variable {Γ : Ctx} {P : Asked} {s s' t : St} {m m' : GuestMem}

def HV.ok (Γ : Ctx) (m : GuestMem) : HV → UInt64 → Prop
  | .lit v, x => x = v
  | .ptr j o, x => j < Γ.c ∧ o ≤ farthest ∧ x = .ofNat (Γ.A j + o)
  | .near j o n, x => j < Γ.c ∧ Γ.A j + o ≤ x.toNat ∧ x.toNat ≤ Γ.A j + o + n ∧ o + n ≤ farthest
  | .data o, x => o ≤ farthest ∧ x = .ofNat (Γ.D + o)
  | .prog, x => x = .ofNat (Γ.D + Γ.l)
  | .old j o, x => wd Γ.g (Γ.A j + o) = some x
  | .succ j o, x => ∃ y, wd Γ.g (Γ.A j + o) = some y ∧ x = y + 1
  | .ix o, x => wd Γ.g (Γ.D + o) = some x
  | .len j, x => j < Γ.c ∧ wd m (Γ.A j + aLen) = some x
  | .most n, x => x.toNat ≤ n
  | .between lo n, x => lo ≤ x.toNat ∧ x.toNat ≤ lo + n
  | .rent, x => RentSaid Γ.S x
  | .low w v, x => x = lowOf w v
  | .saved j o, x => wd Γ.snapshot (match j with | none => o | some i => Γ.A i + o) = some x

structure Fits (P : Asked) (Γ : Ctx) : Prop where
  flat : Flat Γ.g
  walk : Walked Γ.g Γ.c Γ.A Γ.L Γ.D Γ.l
  count : P.c = Γ.c
  here : Γ.i < Γ.c
  self : ∀ v, P.self = some v → Γ.on ∧ v < Γ.c ∧ Γ.A v = Γ.A Γ.i
  no : Γ.on → ∀ j ∈ P.no, j < Γ.c → Γ.A j ≠ Γ.A Γ.i
  ours : P.ours = true → ∀ j, j < 4 → wd Γ.g (Γ.A Γ.i + (aOwner + 8 * j)) = wd Γ.g (Γ.D + Γ.l + 8 * j)
  alien : P.ours = false → Γ.on → (¬ ∀ j, j < 4 → ∃ x, wd Γ.g (Γ.A Γ.i + (aOwner + 8 * j)) = some x ∧ wd Γ.g (Γ.D + Γ.l + 8 * j) = some x) ∧
    ∀ k ∈ [0, 0, 0, 0] :: Crossing.tokenKeys, ¬ ∀ j, j < 4 → wd Γ.g (Γ.A Γ.i + (aOwner + 8 * j)) = some (k.getD j 0)
  known : ∀ x ∈ P.known, wd Γ.g (Γ.A Γ.i + x.1) = some x.2
  held : ∀ x ∈ P.held, x.1.val Γ.g = some x.2
  amt : ∀ x, P.amt.ok Γ Γ.g x → x = Γ.n
  sound : P.sound = true

/-- Where some bytes of an account are. -/
def place (Γ : Ctx) (p : Part) : Nat × Nat := (Γ.A p.1 + p.2.1, match p.2.2 with | some k => k | none => span (Γ.L p.1) - p.2.1)

structure Core (P : Asked) (Γ : Ctx) (s : St) (m : GuestMem) : Prop where
  flat : Flat m
  rd : (memOf m).rd = (memOf Γ.g).rd
  head : ∀ j, j < Γ.c → ∀ x : UInt64, Γ.A j ≤ x.toNat → x.toNat < Γ.A j + aOwner → (memOf m).byte x = (memOf Γ.g).byte x
  inst : ∀ x : UInt64, Γ.D ≤ x.toNat → (memOf m).byte x = (memOf Γ.g).byte x
  ext : ∀ j, j < Γ.c → ∀ x, wd m (Γ.A j + aLen) = some x → x.toNat ≤ Γ.L j + growth
  fixed : Γ.on → ∀ p ∈ P.fixed, ∀ x : UInt64, In [place Γ (Γ.i, p)] x.toNat → (memOf m).byte x = (memOf Γ.g).byte x
  cells : ∀ w p h, (w, p, h) ∈ s.cells → p + size w ≤ input ∧ ∃ x, m.load w (.ofNat p) = some x ∧ h.ok Γ m x
  puts : ∀ j o h, (j, o, h) ∈ s.puts → j < Γ.c ∧ o + 8 ≤ least_ ∧ h.stable = true ∧ ∃ x, wd m (Γ.A j + o) = some x ∧ h.ok Γ m x
  held : ∀ t b, (t, b) ∈ s.held → t.val m = some b
  facts : ∀ op x y, (op, x, y) ∈ s.facts → x.stable = true ∧ y.stable = true ∧ ∃ u v, x.ok Γ m u ∧ y.ok Γ m v ∧ evalJcc64 op u v = true
  fresh : ∀ j o, (j, o) ∈ s.fresh → j < Γ.c ∧ o + 8 ≤ least_ ∧ wd m (Γ.A j + o) = wd Γ.g (Γ.A j + o)
  no : Γ.on → ∀ j ∈ s.no, j < Γ.c → Γ.A j ≠ Γ.A Γ.i
  apart : ∀ j k, (j, k) ∈ s.apart → Γ.A j ≠ Γ.A k
  toks : ∀ j ∈ s.toks, j < Γ.c ∧ ∃ k ∈ Crossing.tokenKeys, ∀ i, i < 4 → wd Γ.g (Γ.A j + (aKey + 8 * i)) = some (k.getD i 0)

/-- A word as a number, zero where nothing can be read. -/
def num (g : GuestMem) (p : Nat) : Nat := ((wd g p).getD 0).toNat

def Q.rel (n old new : Nat) : Q → Prop
  | .same => new = old
  | .plus => new = old + n
  | .minus => new + n = old
  | .up => old ≤ new

/-- The lamports are no less than the vault rent, as this run was told it, and the reserve. -/
def Covered (S : Runtime) (m : GuestMem) (a : Nat) : Prop :=
  ∃ per, RentSaid S per ∧ ((.ofNat vaultV3Len + 128) * per).toNat + num m (a + resAt) ≤ num m (a + aLamports)

structure Track (Γ : Ctx) (s : St) (m : GuestMem) : Prop where
  res : s.res.rel Γ.n.toNat (num Γ.g (Γ.A Γ.i + resAt)) (num m (Γ.A Γ.i + resAt))
  lam : s.lam.rel Γ.n.toNat (num Γ.g (Γ.A Γ.i + aLamports)) (num m (Γ.A Γ.i + aLamports))
  zero : s.zero = true → Γ.n = 0
  covered : s.covered = true → Γ.n = 0 ∨ Covered Γ.S m (Γ.A Γ.i)

structure Inv (P : Asked) (Γ : Ctx) (s : St) (m : GuestMem) : Prop where
  core : Core P Γ s m
  track : Γ.on → Track Γ s m

/-! ## Numbers and places -/

theorem least_eq : least_ = 10328 := rfl
theorem far_eq : farthest = 32000 := rfl
theorem resAt_eq : resAt = 488 := rfl
theorem input_eq : input = 17179869184 := rfl
theorem aData_eq : aData = 88 := rfl
theorem aLen_eq : aLen = 80 := rfl
theorem aLam_eq : aLamports = 72 := rfl
theorem aOwner_eq : aOwner = 40 := rfl
theorem aKey_eq : aKey = 8 := rfl
theorem growth_eq : growth = 10240 := rfl

theorem span_ge (n : Nat) : least_ ≤ span n := by unfold least_ span; omega

namespace Fits
variable (F : Fits P Γ)
include F
/-- The instruction and program address are below the walk limit. Even
adding both an abstract pointer offset and a load offset cannot wrap
any address up to that endpoint in a machine word. -/
theorem high : Γ.D + Γ.l < 2 ^ 40 ∧
    ∀ a ≤ Γ.D + Γ.l + 2 * farthest, (UInt64.ofNat a).toNat = a := by
  have upper := F.walk.high
  refine ⟨upper, fun a ha => lit_toNat ?_⟩
  rw [far_eq] at ha
  omega
theorem low {j : Nat} (h : j < Γ.c) : input + 8 ≤ Γ.A j := F.walk.walk.low j h
theorem top {j : Nat} (h : j < Γ.c) : Γ.A j + span (Γ.L j) + 8 ≤ Γ.D := by
  have := F.walk.walk.top j h; have := F.walk.low; have := F.walk.walk.low j h; omega
theorem small {j : Nat} (h : j < Γ.c) : Γ.A j + 10328 < 2 ^ 40 := by
  have := F.top h; have := F.high.1; have := span_ge (Γ.L j); rw [least_eq] at this; omega
theorem nat {j o : Nat} (h : j < Γ.c) (ho : o ≤ 100000) : (UInt64.ofNat (Γ.A j + o)).toNat = Γ.A j + o := lit_toNat (by have := F.small h; omega)
end Fits

/-- A load by bytes that are the same. -/
theorem load_same {g m : GuestMem} (F : Flat g) (F' : Flat m) (rd : (memOf m).rd = (memOf g).rd) {a : UInt64} {w : MemWidth}
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + size w → (memOf m).byte x = (memOf g).byte x) : m.load w a = g.load w a := by
  have same : Readable m a (size w) ↔ Readable g a (size w) := by unfold Readable; rw [rd]
  by_cases r : Readable g a (size w)
  · rw [load_word F r, load_word F' (same.2 r)]
    refine congrArg _ (wordOf_congr fun k hk => ?_)
    have e := (region_cases F (size_pos w).1 (size_pos w).2 r).1 k hk
    exact h _ (by omega) (by omega)
  · rw [load_none F r, load_none F' fun q => r (same.1 q)]

theorem sep_ok {o o' : Nat} {n n' : Option Nat} (h : sep o n o' n' = true) : (∃ k, n = some k ∧ o + k ≤ o') ∨ ∃ k, n' = some k ∧ o' + k ≤ o := by
  unfold sep at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · cases n with
    | none => cases h
    | some k => exact .inl ⟨k, rfl, Nat.le_of_ble_eq_true h⟩
  · cases n' with
    | none => cases h
    | some k => exact .inr ⟨k, rfl, Nat.le_of_ble_eq_true h⟩

/-- A part lies in the room of its account. -/
theorem place_in {j o : Nat} {n : Option Nat} (h : fitsIn o n = true) : Γ.A j ≤ (place Γ (j, o, n)).1 ∧ (place Γ (j, o, n)).1 + (place Γ (j, o, n)).2 ≤ Γ.A j + span (Γ.L j) := by
  have := span_ge (Γ.L j)
  cases n with
  | none => have := Nat.le_of_ble_eq_true h; simp only [place]; omega
  | some k => have := Nat.le_of_ble_eq_true h; simp only [place]; omega

/-- Two parts have no byte in common, when they are of two accounts, or apart in one. -/
theorem parts_off (F : Fits P Γ) {j k o o' : Nat} {n n' : Option Nat} (hj : j < Γ.c) (hk : k < Γ.c) (f : fitsIn o n = true) (f' : fitsIn o' n' = true)
    (h : Γ.A j ≠ Γ.A k ∨ sep o n o' n' = true) : (place Γ (j, o, n)).1 + (place Γ (j, o, n)).2 ≤ (place Γ (k, o', n')).1 ∨ (place Γ (k, o', n')).1 + (place Γ (k, o', n')).2 ≤ (place Γ (j, o, n)).1 := by
  have a := place_in (Γ := Γ) (j := j) f; have b := place_in (Γ := Γ) (j := k) f'
  rcases F.walk.walk.apart j k hj hk with ⟨e, -⟩ | e | e
  · rcases h with h | h
    · exact absurd e h
    · rcases sep_ok h with ⟨x, rfl, h⟩ | ⟨x, rfl, h⟩
      · left; simp only [place] at a b ⊢; omega
      · right; simp only [place] at a b ⊢; omega
  · omega
  · omega

/-! ## Words that are known -/

theorem cellAt_mem {l : List (MemWidth × Nat × HV)} {w : MemWidth} {p : Nat} {h : HV} (e : cellAt l w p = some h) : (w, p, h) ∈ l := by
  unfold cellAt at e
  obtain ⟨⟨w', p', h'⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  have := List.find?_some hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨a, rfl⟩ := this
  obtain rfl := Nat.eq_of_beq_eq_true a
  exact List.mem_of_find?_eq_some hx

/-- A word that does not depend on the memory. -/
theorem HV.ok_stable {h : HV} {x : UInt64} (st : h.stable = true) (o : h.ok Γ m x) : h.ok Γ m' x := by cases h <;> first | exact o | cases st

theorem HV.ok_len {h : HV} {x : UInt64} (o : h.ok Γ m x) (e : ∀ j, h = .len j → wd m' (Γ.A j + aLen) = wd m (Γ.A j + aLen)) : h.ok Γ m' x := by
  cases h <;> first | exact o | (exact ⟨o.1, (e _ rfl).trans o.2⟩)

theorem at_addr {p : UInt64} {o : Nat} {w : MemWidth} : m.load w (.ofNat (addr p o)) = m.load w (p + off (.ofNat o)) := by unfold addr; rw [UInt64.ofNat_toNat]

section
variable (F : Fits P Γ) (C : Core P Γ s m)
include C

theorem Core.cell {w : MemWidth} {p : Nat} {h : HV} (e : cellAt s.cells w p = some h) {x : UInt64} (l : m.load w (.ofNat p) = some x) : h.ok Γ m x := by
  obtain ⟨-, y, hy, o⟩ := C.cells _ _ _ (cellAt_mem e)
  rw [l] at hy; cases hy; exact o

theorem Core.cell_there {w : MemWidth} {p : Nat} {h : HV} (e : cellAt s.cells w p = some h) : ∃ x, m.load w (.ofNat p) = some x := by
  obtain ⟨-, y, hy, -⟩ := C.cells _ _ _ (cellAt_mem e)
  exact ⟨y, hy⟩

theorem Core.says {w : MemWidth} {p : Nat} {v : UInt64} (e : cellAt s.cells w p = some (.lit v)) : Says m w p v := fun _ l => C.cell e l

theorem lessThan_ok {e : E} {a : UInt64} (v : e.val m = some a) : ∀ (l : List (Test × Bool)) {n : Nat}, (∀ x ∈ l, x ∈ s.held) → lessThan s e l = some n → a.toNat ≤ n
  | [], _, _, h => by cases h
  | (⟨op, x, y⟩, r) :: l, n, sub, h => by
    have again := fun h => lessThan_ok v l (n := n) (fun x hx => sub x (List.mem_cons_of_mem _ hx)) h
    unfold lessThan at h
    split at h
    · rename_i q
      obtain ⟨rfl, rfl, rfl⟩ := q
      split at h
      · split at h
        · rename_i p o _ _ q
          cases h
          have hd := C.held _ _ (sub _ List.mem_cons_self)
          obtain ⟨u, z, hu, hz, lt⟩ := lt_held (show (Kit.lt x (.ld .b8 (.lit p) o)).val m = some true from hd)
          rw [v] at hu; cases hu
          have hz : m.load .b8 (p + off (.ofNat o)) = some z := hz
          have := C.cell q (by rw [at_addr]; exact hz)
          exact Nat.le_trans (Nat.le_of_lt lt) this
        · exact again h
      · exact again h
    · exact again h

theorem bound_ok {e : E} {h : Option HV} {a : UInt64} {n : Nat} (v : e.val m = some a) (k : ∀ x, h = some x → x.ok Γ m a) (b : bound s e h = some n) : a.toNat ≤ n := by
  unfold bound at b
  split at b
  · cases b; rw [show a = _ from k _ rfl]; exact Nat.le_refl _
  · cases b; exact k _ rfl
  · cases b; exact (k _ rfl).2
  · exact lessThan_ok C v s.held (fun _ h => h) b

include F in
theorem combine_ok {op : Bop} {x y : E} {hx hy : Option HV} {a b : UInt64} {h : HV} (va : x.val m = some a) (vb : y.val m = some b) (ka : ∀ h, hx = some h → h.ok Γ m a) (kb : ∀ h, hy = some h → h.ok Γ m b)
    (e : combine s op x y hx hy = some h) : h.ok Γ m (op.val a b) := by
  have fa := far_eq
  unfold combine at e
  split at e
  · split at e
    · cases e; rw [show a = _ from ka _ rfl, show b = _ from kb _ rfl]; rfl
    · rename_i j o k
      split at e
      · rename_i le
        cases e
        obtain ⟨hj, -, rfl⟩ := ka _ rfl
        have := Nat.le_of_ble_eq_true le
        refine ⟨hj, this, ?_⟩
        obtain rfl : b = k := kb _ rfl
        show UInt64.ofNat _ + b = _
        conv => lhs; rw [← UInt64.ofNat_toNat (x := b)]
        rw [ofNat_add, Nat.add_assoc]
      · cases e
    · rename_i j o lo n
      split at e
      · rename_i le
        cases e
        obtain ⟨hj, -, rfl⟩ := ka _ rfl
        obtain ⟨h1, h2⟩ := kb _ rfl
        have := Nat.le_of_ble_eq_true le
        have sm := F.small hj
        have e : (Bop.val .add (UInt64.ofNat (Γ.A j + o)) b).toNat = Γ.A j + o + b.toNat := by
          show (UInt64.ofNat _ + b).toNat = _
          rw [UInt64.toNat_add, lit_toNat (by omega)]; omega
        exact ⟨hj, by omega, by omega, by omega⟩
      · cases e
    · rename_i j o _ _
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨n, hn, e⟩ := e
      split at e
      · rename_i le
        cases e
        obtain ⟨hj, -, rfl⟩ := ka _ rfl
        have bn := bound_ok C vb kb hn
        have := Nat.le_of_ble_eq_true le
        have sm := F.small hj
        have e : (Bop.val .add (UInt64.ofNat (Γ.A j + o)) b).toNat = Γ.A j + o + b.toNat := by
          show (UInt64.ofNat _ + b).toNat = _
          rw [UInt64.toNat_add, lit_toNat (by omega)]; omega
        exact ⟨hj, by omega, by omega, by omega⟩
      · cases e
    · rename_i o k
      split at e
      · rename_i le
        cases e
        obtain ⟨-, rfl⟩ := ka _ rfl
        refine ⟨Nat.le_of_ble_eq_true le, ?_⟩
        obtain rfl : b = k := kb _ rfl
        show UInt64.ofNat _ + b = _
        conv => lhs; rw [← UInt64.ofNat_toNat (x := b)]
        rw [ofNat_add, Nat.add_assoc]
      · cases e
    · split at e
      · rename_i k1
        cases e
        subst k1
        obtain rfl : b = 1 := kb _ rfl
        exact ⟨a, ka _ rfl, rfl⟩
      · cases e
    · rename_i u _ _
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨n, hn, e⟩ := e
      split at e
      · rename_i le
        cases e
        obtain rfl := ka _ rfl
        have bn := bound_ok C vb kb hn
        have := Nat.le_of_ble_eq_true le
        have e : (Bop.val .add a b).toNat = a.toNat + b.toNat := by
          show (a + b).toNat = _
          rw [UInt64.toNat_add]; omega
        exact ⟨by omega, by omega⟩
      · cases e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨n, hn, k, hk, e⟩ := e
      split at e
      · rename_i le
        cases e
        have an := bound_ok C va ka hn
        have bn := bound_ok C vb kb hk
        have := Nat.le_of_ble_eq_true le
        show (a + b).toNat ≤ _
        rw [UInt64.toNat_add]; omega
      · cases e
  · split at e
    · rename_i k
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨n, hn, e⟩ := e
      split at e
      · rename_i hd
        cases e
        have an := bound_ok C va ka hn
        obtain rfl : b = k := kb _ rfl
        obtain ⟨u, z, hu, hz, le⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp hd))
        cases hu; rw [va] at hz; cases hz
        show (a - b).toNat ≤ _
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]; omega
      · cases e
    · cases e
  · split at e
    · cases e; rw [show a = _ from ka _ rfl, show b = _ from kb _ rfl]; rfl
    · cases e
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
    have an := bound_ok C va ka hn
    show (a >>> (b &&& 63)).toNat ≤ _
    rw [UInt64.toNat_shiftRight]
    exact Nat.le_trans (Nat.shiftRight_le _ _) an
  · cases e

include F in
theorem abs_ok : ∀ {e : E} {h : HV} {x : UInt64}, abs s e = some h → e.val m = some x → h.ok Γ m x
  | .lit _, _, _, e, v => by cases e; cases v; rfl
  | .ld w x o, h, y, e, v => by
    obtain ⟨a, va, v⟩ := Option.bind_eq_some_iff.1 (show (x.val m).bind (fun a => m.load w (a + off (.ofNat o))) = some y from v)
    have fa := far_eq
    unfold abs at e
    split at e
    · rename_i p q
      obtain rfl : a = p := abs_ok q va
      exact C.cell e (by rw [at_addr]; exact v)
    · rename_i j q k
      obtain ⟨hj, -, rfl⟩ := abs_ok k va
      split at e
      · rename_i c
        obtain ⟨rfl, c⟩ := c
        have c := Nat.le_of_ble_eq_true c
        rw [ofNat_off _ (by omega), Nat.add_assoc] at v
        split at e
        · rename_i fr
          cases e
          exact (C.fresh _ _ (List.contains_iff_mem.mp fr)).2.2.symm.trans v
        · split at e
          · rename_i ql
            cases e
            rw [ql] at v
            exact ⟨hj, v⟩
          · cases e
      · cases e
    · rename_i q k
      obtain ⟨hq, rfl⟩ := abs_ok k va
      split at e
      · rename_i c
        obtain ⟨rfl, c⟩ := c
        cases e
        have c := Nat.le_of_ble_eq_true c
        rw [ofNat_off _ (by omega), Nat.add_assoc] at v
        show wd Γ.g (Γ.D + (q + o)) = some y
        rw [← v]
        refine (load_same F.flat C.flat C.rd fun x h _ => C.inst x ?_).symm
        rw [F.high.2 _ (by omega)] at h; omega
      · cases e
    · cases e
  | .bin op x y, h, z, e, v => by
    obtain ⟨a, b, va, vb, rfl⟩ := E.bin_some v
    unfold abs at e
    exact combine_ok F C va vb (fun h k => abs_ok k va) (fun h k => abs_ok k vb) e

end

/-! ## Writes -/

theorem distinct_ok (F : Fits P Γ) (C : Core P Γ s m) {j k : Nat} (hj : j < Γ.c) (hk : k < Γ.c) (h : distinct P s j k = true) : Γ.A j ≠ Γ.A k := by
  simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with ((⟨a, b⟩ | ⟨a, b⟩) | h) | h
  · obtain ⟨on, -, e⟩ := F.self _ a; rw [e]; exact (C.no on _ b hk).symm
  · obtain ⟨on, -, e⟩ := F.self _ a; rw [e]; exact C.no on _ b hj
  · exact C.apart _ _ h
  · exact (C.apart _ _ h).symm

/-- The memory `m'` is `m` but at these places of the heap and of the accounts. -/
structure Writes (Γ : Ctx) (hw : List (Nat × Nat)) (aw : List Part) (m m' : GuestMem) : Prop where
  keeps : Keeps (hw ++ aw.map (place Γ)) m m'
  heap : inHeap_ hw = true
  parts : ∀ j o n, (j, o, n) ∈ aw → j < Γ.c ∧ aOwner ≤ o ∧ fitsIn o n = true

section
variable {hw : List (Nat × Nat)} {aw : List Part}

theorem Writes.low (W : Writes Γ hw aw m m') {q k : Nat} (h : (q, k) ∈ hw) : q + k ≤ input := Nat.le_of_ble_eq_true (List.all_eq_true.mp W.heap _ h)

theorem Writes.off_heap (F : Fits P Γ) (W : Writes Γ hw aw m m') {p n : Nat} (hp : p + n ≤ input) (h : hw.all (fun (q, k) => Nat.ble (p + n) q || Nat.ble (q + k) p) = true) : Off (hw ++ aw.map (place Γ)) p n := fun w hx => by
  rcases List.mem_append.1 hx with hx | hx
  · have := List.all_eq_true.mp h _ hx
    simp only [Bool.or_eq_true] at this
    exact this.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · obtain ⟨⟨j, o, k⟩, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, c⟩ := W.parts _ _ _ hy
    have := F.low a; have := place_in (Γ := Γ) (j := j) c
    exact .inl (by omega)

theorem Writes.off_part (F : Fits P Γ) (W : Writes Γ hw aw m m') {j o : Nat} {n : Option Nat} (hj : j < Γ.c) (f : fitsIn o n = true)
    (h : ∀ k o' n', (k, o', n') ∈ aw → Γ.A j ≠ Γ.A k ∨ sep o n o' n' = true) : Off (hw ++ aw.map (place Γ)) (place Γ (j, o, n)).1 (place Γ (j, o, n)).2 := fun w hx => by
  rcases List.mem_append.1 hx with hx | hx
  · have := W.low hx; have := F.low hj; have := place_in (Γ := Γ) (j := j) f
    exact .inr (by omega)
  · obtain ⟨⟨k, o', k'⟩, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, c⟩ := W.parts _ _ _ hy
    exact parts_off F hj a f c (h _ _ _ hy)

/-- A word of an account that the writes miss. -/
theorem Writes.word (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') {j o : Nat} (hj : j < Γ.c) (w : MemWidth) (f : o + size w ≤ least_)
    (h : ∀ k o' n', (k, o', n') ∈ aw → Γ.A j ≠ Γ.A k ∨ sep o (some (size w)) o' n' = true) : m'.load w (.ofNat (Γ.A j + o)) = m.load w (.ofNat (Γ.A j + o)) := by
  refine W.keeps.load C.flat ?_
  have := least_eq
  rw [F.nat hj (by omega)]
  exact W.off_part F (n := some (size w)) hj (Nat.ble_eq_true_of_le f) h

theorem Writes.byte_part (F : Fits P Γ) (W : Writes Γ hw aw m m') {j o : Nat} {n : Option Nat} (hj : j < Γ.c) (f : fitsIn o n = true)
    (h : ∀ k o' n', (k, o', n') ∈ aw → Γ.A j ≠ Γ.A k ∨ sep o n o' n' = true) {x : UInt64} (hx : In [place Γ (j, o, n)] x.toNat) : (memOf m').byte x = (memOf m).byte x := by
  refine W.keeps.byte x fun ⟨w, hw, a, b⟩ => ?_
  obtain ⟨y, hy, c, d⟩ := hx
  cases List.mem_singleton.1 hy
  have := W.off_part F hj f h w hw
  omega

theorem stays_ok (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') : ∀ {e : E}, stays P s hw aw e = true → e.val m' = e.val m
  | .lit _, _ => rfl
  | .bin op x y, h => by
    simp only [stays, Bool.and_eq_true] at h
    rw [E.val_bin, E.val_bin, stays_ok F C W h.1, stays_ok F C W h.2]
  | .ld w x o, h => by
    simp only [stays, Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    show (x.val m').bind _ = (x.val m).bind _
    rw [stays_ok F C W h1]
    cases va : x.val m with
    | none => rfl
    | some a =>
      show m'.load w (a + off (.ofNat o)) = m.load w (a + off (.ofNat o))
      have fa := far_eq
      split at h
      · rename_i p q
        obtain rfl : a = p := abs_ok F C q va
        simp only [Bool.and_eq_true] at h
        exact W.keeps.load C.flat (W.off_heap F (Nat.le_of_ble_eq_true h.1) h.2)
      · rename_i j q k
        obtain ⟨hj, -, rfl⟩ := abs_ok F C k va
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨ho, f⟩, h⟩ := h
        have ho := Nat.le_of_ble_eq_true ho
        rw [ofNat_off _ (by omega), Nat.add_assoc]
        refine W.word F C hj w (Nat.le_of_ble_eq_true f) fun k o' n' hk => ?_
        have := List.all_eq_true.mp h _ hk
        simp only [Bool.or_eq_true] at this
        exact this.imp (distinct_ok F C hj (W.parts _ _ _ hk).1) id
      · rename_i q k
        obtain ⟨hq, rfl⟩ := abs_ok F C k va
        have ho := Nat.le_of_ble_eq_true h
        rw [ofNat_off _ (by omega)]
        refine W.keeps.load C.flat fun w hx => ?_
        rw [F.high.2 _ (by omega)]
        rcases List.mem_append.1 hx with hx | hx
        · have := W.low hx; have := F.walk.low; exact .inr (by omega)
        · obtain ⟨⟨k, o', k'⟩, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨a, b, c⟩ := W.parts _ _ _ hy
          have := F.top a; have := place_in (Γ := Γ) (j := k) c
          exact .inr (by omega)
      · cases h

theorem lengths_stay (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') (h : lengthsStay aw = true) {j : Nat} (hj : j < Γ.c) : wd m' (Γ.A j + aLen) = wd m (Γ.A j + aLen) :=
  W.word F C hj .b8 (by decide) fun k o' n' hk => .inr (by
    have := List.all_eq_true.mp h _ hk
    rcases sep_ok this with ⟨x, rfl, e⟩ | ⟨x, y, e⟩
    · simp only [sep, Bool.or_eq_true]; exact .inr (Nat.ble_eq_true_of_le e)
    · cases y; simp only [sep, Bool.or_eq_true]; exact .inl (Nat.ble_eq_true_of_le e))

/-- **What is known after a write.** -/
theorem Core.after (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') (fix : Γ.on → ∀ j o n, (j, o, n) ∈ aw → Γ.A j ≠ Γ.A Γ.i ∨ ∀ p ∈ P.fixed, sep o n p.1 p.2 = true)
    (len : ∀ j, j < Γ.c → ∀ x, wd m' (Γ.A j + aLen) = some x → x.toNat ≤ Γ.L j + growth) : Core P Γ (s.after P hw aw) m' := by
  have sd := F.sound
  simp only [Asked.sound, Bool.and_eq_true] at sd
  have flip : ∀ {o n o' n'}, sep o n o' n' = true → sep o' n' o n = true := fun h => by unfold sep at h ⊢; rw [Bool.or_comm]; exact h
  have word : ∀ {j o : Nat}, j < Γ.c → o + 8 ≤ least_ → (aw.all fun (k, o', n) => distinct P s j k || sep o (some 8) o' n) = true → wd m' (Γ.A j + o) = wd m (Γ.A j + o) := fun hj f h =>
    W.word F C hj .b8 f fun k o' n' hk => by
      have := List.all_eq_true.mp h _ hk
      simp only [Bool.or_eq_true] at this
      exact this.imp (distinct_ok F C hj (W.parts _ _ _ hk).1) id
  refine ⟨W.keeps.flat, W.keeps.rd.trans C.rd, fun j hj x h1 h2 => ?_, fun x hx => ?_, len, fun on p hp x hx => ?_, fun w p h hc => ?_, fun j o h hc => ?_, fun t b hc => ?_, fun op x y hc => ?_, fun j o hc => ?_, C.no, C.apart, C.toks⟩
  · rw [← C.head j hj x h1 h2]
    refine W.byte_part F (o := 0) (n := some aOwner) hj rfl (fun k o' n' hk => .inr ?_) ⟨_, List.mem_singleton_self _, h1, h2⟩
    simp only [sep, Bool.or_eq_true]
    exact .inl (Nat.ble_eq_true_of_le (by have := (W.parts _ _ _ hk).2.1; omega))
  · rw [← C.inst x hx]
    refine W.keeps.byte x fun ⟨w, hw, a, b⟩ => ?_
    rcases List.mem_append.1 hw with hw | hw
    · have := W.low hw; have := F.walk.low; omega
    · obtain ⟨⟨k, o', k'⟩, hy, rfl⟩ := List.mem_map.1 hw
      obtain ⟨a', b', c⟩ := W.parts _ _ _ hy
      have := F.top a'; have := place_in (Γ := Γ) (j := k) c
      omega
  · rw [← C.fixed on p hp x hx]
    obtain ⟨o, n⟩ := p
    have fi := List.all_eq_true.mp sd.1.1.2 _ hp
    exact W.byte_part F F.here fi (fun k o' n' hk => (fix on _ _ _ hk).imp Ne.symm fun h => flip (h _ hp)) hx
  · obtain ⟨hc, k⟩ := List.mem_filter.1 hc
    simp only [Bool.and_eq_true] at k
    obtain ⟨a, x, hx, b⟩ := C.cells _ _ _ hc
    refine ⟨a, x, (W.keeps.load C.flat (by rw [lit_toNat (by rw [input_eq] at a; omega)]; exact W.off_heap F a k.1)).trans hx, HV.ok_len b fun j ej => ?_⟩
    subst ej
    exact lengths_stay F C W k.2 b.1
  · obtain ⟨hc, k⟩ := List.mem_filter.1 hc
    obtain ⟨a, b, c, x, hx, o⟩ := C.puts _ _ _ hc
    exact ⟨a, b, c, x, (word a b k).trans hx, HV.ok_stable c o⟩
  · obtain ⟨hc, k⟩ := List.mem_filter.1 hc
    simp only [Bool.and_eq_true] at k
    have := C.held _ _ hc
    unfold Test.val at this ⊢
    rw [stays_ok F C W k.1, stays_ok F C W k.2]; exact this
  · obtain ⟨a, b, u, v, c, d, e⟩ := C.facts _ _ _ hc
    exact ⟨a, b, u, v, HV.ok_stable a c, HV.ok_stable b d, e⟩
  · obtain ⟨hc, k⟩ := List.mem_filter.1 hc
    obtain ⟨a, b, c⟩ := C.fresh _ _ hc
    exact ⟨a, b, (word a b k).trans c⟩

theorem misses_ok (h : misses P s aw = true) {j o : Nat} {n : Option Nat} (hm : (j, o, n) ∈ aw) : aOwner ≤ o ∧ fitsIn o n = true ∧ (j ∈ s.no ∨ ∀ p ∈ P.fixed, sep o n p.1 p.2 = true) := by
  have := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
  exact ⟨Nat.le_of_ble_eq_true this.1.1, this.1.2, this.2.imp id fun h p hp => List.all_eq_true.mp h p hp⟩

theorem same_lengths (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') (h : lengthsStay aw = true) : ∀ j, j < Γ.c → ∀ x, wd m' (Γ.A j + aLen) = some x → x.toNat ≤ Γ.L j + growth := fun j hj x hx =>
  C.ext j hj x ((lengths_stay F C W h hj).symm.trans hx)

theorem Core.missed (F : Fits P Γ) (C : Core P Γ s m) (W : Writes Γ hw aw m m') (h : misses P s aw = true)
    (len : ∀ j, j < Γ.c → ∀ x, wd m' (Γ.A j + aLen) = some x → x.toNat ≤ Γ.L j + growth) : Core P Γ (s.after P hw aw) m' :=
  C.after F W (fun on _ _ _ hm => (misses_ok h hm).2.2.imp (fun k => C.no on _ k (W.parts _ _ _ hm).1) id) len

theorem Track.same (T : Track Γ s m) (e1 : wd m' (Γ.A Γ.i + resAt) = wd m (Γ.A Γ.i + resAt)) (e2 : wd m' (Γ.A Γ.i + aLamports) = wd m (Γ.A Γ.i + aLamports)) (a : s'.res = s.res) (b : s'.lam = s.lam)
    (c : s'.zero = s.zero) (d : s'.covered = s.covered) : Track Γ s' m' := by
  have n1 : num m' (Γ.A Γ.i + resAt) = num m (Γ.A Γ.i + resAt) := by unfold num; rw [e1]
  have n2 : num m' (Γ.A Γ.i + aLamports) = num m (Γ.A Γ.i + aLamports) := by unfold num; rw [e2]
  refine ⟨by rw [a, n1]; exact T.res, by rw [b, n2]; exact T.lam, by rw [c]; exact T.zero, fun h => (T.covered (d ▸ h)).imp id ?_⟩
  unfold Covered; rw [n1, n2]; exact id

theorem spares_ok (F : Fits P Γ) (C : Core P Γ s m) (on : Γ.on) (W : Writes Γ hw aw m m') (h : spares s aw = true) : wd m' (Γ.A Γ.i + resAt) = wd m (Γ.A Γ.i + resAt) ∧ wd m' (Γ.A Γ.i + aLamports) = wd m (Γ.A Γ.i + aLamports) := by
  have flip : ∀ {o n o' n'}, sep o n o' n' = true → sep o' n' o n = true := fun h => by unfold sep at h ⊢; rw [Bool.or_comm]; exact h
  have k : ∀ j o n, (j, o, n) ∈ aw → Γ.A Γ.i ≠ Γ.A j ∨ (sep o n aLamports (some 8) = true ∧ sep o n resAt (some 8) = true) := fun j o n hm => by
    have := List.all_eq_true.mp h _ hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.imp (fun k => (C.no on _ k (W.parts _ _ _ hm).1).symm) id
  exact ⟨W.word F C F.here .b8 (by decide) fun _ _ _ hm => (k _ _ _ hm).imp id fun h => flip h.2, W.word F C F.here .b8 (by decide) fun _ _ _ hm => (k _ _ _ hm).imp id fun h => flip h.1⟩

theorem write_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : write P s hw aw = some s') (lt : ∀ j o n, (j, o, n) ∈ aw → j < Γ.c) (K : Keeps (hw ++ aw.map (place Γ)) m m') : Inv P Γ s' m' ∧ Writes Γ hw aw m m' ∧ lengthsStay aw = true := by
  unfold write at h
  split at h
  · rename_i q
    cases h
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := q
    have W : Writes Γ hw aw m m' := ⟨K, h1, fun j o n hm => ⟨lt _ _ _ hm, (misses_ok h2 hm).1, (misses_ok h2 hm).2.1⟩⟩
    exact ⟨⟨I.core.missed F W h2 (same_lengths F I.core W h4), fun on => (I.track on).same (spares_ok F I.core on W h3).1 (spares_ok F I.core on W h3).2 rfl rfl rfl rfl⟩, W, h4⟩
  · cases h
end

/-! ## Stores -/

theorem put_ok (I : Inv P Γ s' m') {w : MemWidth} {j r : Nat} {h : Option HV} (hj : j < Γ.c) (hr : r + size w ≤ least_) {x : UInt64} (hx : w = .b8 → wd m' (Γ.A j + r) = some x)
    (k : ∀ y, w = .b8 → h = some y → y.stable = true → y.ok Γ m' x) : Inv P Γ (withPut s' w j r h) m' := by
  unfold withPut
  split
  · split
    · rename_i y c
      obtain ⟨rfl, st⟩ := c
      refine ⟨{ I.core with puts := fun j' o' h' hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
      rcases List.mem_cons.1 hm with e | hm
      · cases e; exact ⟨hj, hr, st, x, hx rfl, k _ rfl rfl st⟩
      · exact I.core.puts _ _ _ hm
    · exact I
  · exact I

/-- What is read where `x` was written. -/
def readBack (w : MemWidth) (x : UInt64) : UInt64 := if w = .b8 then x else lowOf w x

theorem reads_back {a x : UInt64} {w : MemWidth} (F : Flat m) (h : m.store w a x = some m') : m'.load w a = some (readBack w x) := by
  unfold readBack
  split
  · rename_i q; subst q; exact store_load F h
  · exact store_load_low F h

theorem cellVal_ok (F : Fits P Γ) (C : Core P Γ s m) {w : MemWidth} {v : E} {x : UInt64} {h : HV} (hv : v.val m = some x) (e : cellVal s w v = some h) : h.ok Γ m (readBack w x) := by
  unfold cellVal at e
  unfold readBack
  split at e
  · rename_i q; rw [ite_eq_left q]; exact abs_ok F C e hv
  · rename_i q
    rw [ite_eq_right q]
    split at e
    · rename_i u q
      cases e
      rw [show x = u from abs_ok F C q hv]; rfl
    · cases e

theorem num_of {g : GuestMem} {p : Nat} {x : UInt64} (h : wd g p = some x) : num g p = x.toNat := by unfold num; rw [h]; rfl

/-- The word that a store left in the watched account. -/
theorem num_put {p : Nat} {x : UInt64} (h : m'.load .b8 (.ofNat p) = some x) : num m' p = x.toNat := num_of h

theorem ptr_ld {i : Nat} (hj : i < 32768) {x : E} {a : Nat} (h : x.val m = some (.ofNat a)) {y : UInt64} (e : (E.ld .b8 x i).val m = some y) : wd m (a + i) = some y := by
  have e : (x.val m).bind (fun a => m.load .b8 (a + off (.ofNat i))) = some y := e
  rw [h, Option.bind_some, ofNat_off _ hj] at e; exact e

/-- A write of the lamports or the reserve through a pointer that may be to the watched account. -/
theorem special_on (F : Fits P Γ) (I : Inv P Γ s m) (on : Γ.on) {j : Nat} {x v : E} {o : Nat} {y : UInt64} (h : special P s j x o v = some s') (hj : j < Γ.c) (vx : x.val m = some (.ofNat (Γ.A j))) (vv : v.val m = some y)
    (st : m.store .b8 (.ofNat (Γ.A j + o)) y = some m') : Inv P Γ s' m' := by
  have C := I.core
  have T := I.track on
  have a3 := aLam_eq; have r3 := resAt_eq; have l3 := least_eq; have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  unfold special at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i ms
  obtain ⟨m1, m2, m3⟩ := misses_ok ms (List.mem_singleton_self _)
  have ho : o + 8 ≤ 10328 := Nat.le_of_ble_eq_true m2
  have at_ : (UInt64.ofNat (Γ.A j + o)).toNat = Γ.A j + o := F.nat hj (by omega)
  have K := store_keeps C.flat st
  have W : Writes Γ [] [(j, o, some 8)] m m' := ⟨by simpa only [place, List.nil_append, List.map_cons, List.map_nil, at_, size] using K, rfl, fun j' o' n' hm => by cases List.mem_singleton.1 hm; exact ⟨hj, m1, m2⟩⟩
  have now : wd m' (Γ.A j + o) = some y := store_load C.flat st
  have other : ∀ {o'}, o' + 8 ≤ 10328 → o' + 8 ≤ o ∨ o + 8 ≤ o' → wd m' (Γ.A Γ.i + o') = wd m (Γ.A Γ.i + o') := fun f a => W.word F C F.here .b8 f fun k o' n' hk => by
    cases List.mem_singleton.1 hk
    refine .inr ?_
    simp only [sep, Bool.or_eq_true]
    exact a.imp Nat.ble_eq_true_of_le Nat.ble_eq_true_of_le
  split at h
  · rename_i eo
    subst eo
    have len : lengthsStay [(j, aLamports, some 8)] = true := rfl
    have C' := C.missed F W ms (same_lengths F C W len)
    have rs : num m' (Γ.A Γ.i + resAt) = num m (Γ.A Γ.i + resAt) := by unfold num; rw [other (by omega) (by omega)]
    split at h
    · rename_i l e
      split at h
      rotate_left
      · cases h
      rename_i q
      obtain ⟨rfl, q⟩ := q
      -- More.
      obtain ⟨u, z, hu, hz, rfl⟩ := E.bin_some vv
      obtain ⟨z', w, hz', hw, le⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp q))
      rw [hz] at hz'; cases hz'
      obtain ⟨b, u', hb, hu', rfl⟩ := E.bin_some hw
      cases hb
      rw [hu] at hu'; cases hu'
      have was := ptr_ld (by omega) vx hu
      have le : z.toNat ≤ (0xffffffffffffffff - u).toNat := le
      have := u.toNat_lt
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at le
      have sum : (Bop.val .add u z).toNat = u.toNat + z.toNat := by show (u + z).toNat = _; rw [UInt64.toNat_add]; omega
      have more : num m (Γ.A Γ.i + aLamports) ≤ num m' (Γ.A Γ.i + aLamports) := by
        by_cases e : Γ.A j = Γ.A Γ.i
        · rw [← e, num_of was, num_of now, sum]; omega
        · have e1 : wd m' (Γ.A Γ.i + aLamports) = wd m (Γ.A Γ.i + aLamports) := W.word F C F.here .b8 (by decide) fun k o' n' hk => by cases List.mem_singleton.1 hk; exact .inl fun h => e h.symm
          unfold num; rw [e1]; exact Nat.le_refl _
      have fin : ∀ q, (s.lam = .same ∨ s.lam = .up) → some { s.after P [] [(j, aLamports, some 8)] with lam := .up } = some q → Inv P Γ q m' := fun q hl hq => by
        cases hq
        refine ⟨{ C' with }, fun _ => ⟨by show Q.rel _ _ _ s.res; rw [rs]; exact T.res, ?_, T.zero, fun h => (T.covered h).imp id fun ⟨per, h1, h2⟩ => ⟨per, h1, by rw [rs]; omega⟩⟩⟩
        have := T.lam
        show _ ≤ _
        rcases hl with hl | hl <;> rw [hl] at this
        · exact Nat.le_trans (Nat.le_of_eq (show num m (Γ.A Γ.i + aLamports) = num Γ.g (Γ.A Γ.i + aLamports) from this).symm) more
        · exact Nat.le_trans (show num Γ.g (Γ.A Γ.i + aLamports) ≤ num m (Γ.A Γ.i + aLamports) from this) more
      split at h
      · rename_i hl; exact fin _ (.inl hl) h
      · rename_i hl; exact fin _ (.inr hl) h
      · cases h
    · rename_i l e
      split at h
      rotate_left
      · cases h
      rename_i q
      obtain ⟨rfl, se, am, q, ls⟩ := q
      cases h
      obtain ⟨-, -, se⟩ := F.self _ se
      obtain ⟨u, z, hu, hz, rfl⟩ := E.bin_some vv
      obtain ⟨z', u', hz', hu', le⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp q))
      rw [hz] at hz'; cases hz'
      rw [hu] at hu'; cases hu'
      have was := ptr_ld (by omega) vx hu
      have zn : z = Γ.n := F.amt z (HV.ok_stable (by have sd := F.sound; simp only [Asked.sound, Bool.and_eq_true] at sd; exact sd.1.1.1.1.1.1) (abs_ok F C am hz))
      subst zn
      have dif : (Bop.val .sub u Γ.n).toNat = u.toNat - Γ.n.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
      have ln : num m' (Γ.A Γ.i + aLamports) = u.toNat - Γ.n.toNat := by rw [← se, num_of now, dif]
      refine ⟨{ C' with }, fun _ => ⟨by show Q.rel _ _ _ s.res; rw [rs]; exact T.res, ?_, T.zero, fun h => ?_⟩⟩
      · have := T.lam
        rw [ls] at this
        have this : num m (Γ.A Γ.i + aLamports) = num Γ.g (Γ.A Γ.i + aLamports) := this
        show _ + _ = _
        rw [ln, ← this, ← se, num_of was]; omega
      · have h : (s.zero || _) = true := h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨⟨h1, h2⟩, h3⟩
        · exact .inl (T.zero h)
        refine .inr ?_
        obtain ⟨a, b, ha, hb, le1⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp h1))
        obtain ⟨a', b', ha', hb', le2⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp h2))
        rw [vv] at hb; cases hb
        obtain ⟨r, q, hr, hq, rfl⟩ := E.bin_some ha
        rw [hr] at ha'; cases ha'
        obtain ⟨b, q', hb, hq', rfl⟩ := E.bin_some hb'
        cases hb
        rw [hq] at hq'; cases hq'
        have rw_ := ptr_ld (by omega) vx hq
        obtain ⟨k, per, hk, hper, rfl⟩ := E.bin_some hr
        obtain ⟨k1, k2, hk1, hk2, rfl⟩ := E.bin_some hk
        cases hk1; cases hk2
        rw [at_val] at hper
        refine ⟨per, C.cell h3 hper, ?_⟩
        have := q.toNat_lt
        have le2 : ((UInt64.ofNat vaultV3Len + 128) * per).toNat ≤ (0xffffffffffffffff - q).toNat := le2
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at le2
        rw [rs, ln, ← se, num_of rw_, ← dif]
        refine Nat.le_trans (Nat.le_of_eq ?_) le1
        show _ = (_ + q).toNat
        rw [UInt64.toNat_add]
        refine (Nat.mod_eq_of_lt ?_).symm
        omega
    · cases h
  · split at h
    rotate_left
    · cases h
    rename_i q
    obtain ⟨rfl, se, hs⟩ := q
    obtain ⟨-, -, se⟩ := F.self _ se
    have len : lengthsStay [(j, resAt, some 8)] = true := rfl
    have C' := C.missed F W ms (same_lengths F C W len)
    have ls : num m' (Γ.A Γ.i + aLamports) = num m (Γ.A Γ.i + aLamports) := by unfold num; rw [other (by omega) (by omega)]
    have tr := T.res
    rw [hs] at tr
    have tr : num m (Γ.A Γ.i + resAt) = num Γ.g (Γ.A Γ.i + resAt) := tr
    have stable := (by have sd := F.sound; simp only [Asked.sound, Bool.and_eq_true] at sd; exact sd.1.1.1.1.1.1 : P.amt.stable = true)
    split at h
    · rename_i l e
      split at h
      rotate_left
      · cases h
      rename_i q
      obtain ⟨rfl, am, q⟩ := q
      cases h
      obtain ⟨u, z, hu, hz, rfl⟩ := E.bin_some vv
      obtain ⟨z', w, hz', hw, le⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp q))
      rw [hz] at hz'; cases hz'
      obtain ⟨b, u', hb, hu', rfl⟩ := E.bin_some hw
      cases hb
      rw [hu] at hu'; cases hu'
      have was := ptr_ld (by omega) vx hu
      have zn : z = Γ.n := F.amt z (HV.ok_stable stable (abs_ok F C am hz))
      subst zn
      have le : Γ.n.toNat ≤ (0xffffffffffffffff - u).toNat := le
      have := u.toNat_lt
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at le
      refine ⟨{ C' with }, fun _ => ⟨?_, by show Q.rel _ _ _ s.lam; rw [ls]; exact T.lam, T.zero, fun h => .inl (T.zero h)⟩⟩
      show _ = _ + _
      rw [← tr, ← se, num_of now, num_of was]
      show (u + Γ.n).toNat = _
      rw [UInt64.toNat_add]; omega
    · rename_i l e
      split at h
      rotate_left
      · cases h
      rename_i q
      obtain ⟨rfl, am, q⟩ := q
      cases h
      obtain ⟨u, z, hu, hz, rfl⟩ := E.bin_some vv
      obtain ⟨z', u', hz', hu', le⟩ := le_held (C.held _ _ (List.contains_iff_mem.mp q))
      rw [hz] at hz'; cases hz'
      rw [hu] at hu'; cases hu'
      have was := ptr_ld (by omega) vx hu
      have zn : z = Γ.n := F.amt z (HV.ok_stable stable (abs_ok F C am hz))
      subst zn
      refine ⟨{ C' with }, fun _ => ⟨?_, by show Q.rel _ _ _ s.lam; rw [ls]; exact T.lam, T.zero, fun h => .inl (T.zero h)⟩⟩
      show _ + _ = _
      rw [← tr, ← se, num_of now, num_of was]
      have : (Bop.val .sub u Γ.n).toNat = u.toNat - Γ.n.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
      rw [this]; omega
    · cases h

/-- And when no account is watched. -/
theorem special_ok (F : Fits P Γ) (I : Inv P Γ s m) {j : Nat} {x v : E} {o : Nat} {y : UInt64} (h : special P s j x o v = some s') (hj : j < Γ.c) (vx : x.val m = some (.ofNat (Γ.A j))) (vv : v.val m = some y)
    (st : m.store .b8 (.ofNat (Γ.A j + o)) y = some m') : Inv P Γ s' m' := by
  by_cases on : Γ.on
  · exact special_on F I on h hj vx vv st
  have C := I.core
  have a3 := aLam_eq; have r3 := resAt_eq; have l3 := least_eq
  have K := store_keeps C.flat st
  have get : misses P s [(j, o, some 8)] = true ∧ (o = aLamports ∨ o = resAt) := by
    unfold special at h
    dsimp only at h
    split at h
    · rename_i ms
      refine ⟨ms, ?_⟩
      split at h
      · rename_i e; exact .inl e
      · split at h
        · rename_i e; exact .inr e.1
        · cases h
    · cases h
  obtain ⟨ms, eo⟩ := get
  obtain ⟨m1, m2, -⟩ := misses_ok ms (List.mem_singleton_self _)
  have at_ : (UInt64.ofNat (Γ.A j + o)).toNat = Γ.A j + o := F.nat hj (by omega)
  have W : Writes Γ [] [(j, o, some 8)] m m' := ⟨by simpa only [place, List.nil_append, List.map_cons, List.map_nil, at_, size] using K, rfl, fun j' o' n' hm => by cases List.mem_singleton.1 hm; exact ⟨hj, m1, m2⟩⟩
  have len : lengthsStay [(j, o, some 8)] = true := by rcases eo with rfl | rfl <;> rfl
  have C' := C.missed F W ms (same_lengths F C W len)
  unfold special at h
  dsimp only at h
  rw [ite_eq_left ms] at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact ⟨{ C' with }, fun h => absurd h on⟩
        · cases h; exact ⟨{ C' with }, fun h => absurd h on⟩
        · cases h
      · cases h
    · split at h
      · cases h; exact ⟨{ C' with }, fun h => absurd h on⟩
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h; exact ⟨{ C' with }, fun h => absurd h on⟩
        · cases h
      · split at h
        · cases h; exact ⟨{ C' with }, fun h => absurd h on⟩
        · cases h
      · cases h
    · cases h

theorem withAmount_ok (I : Inv P Γ s' m') {w : MemWidth} {p : Nat} {v : E} (h : w = .b8 → p = ixData + 4 → v ∈ amounts → paying.val m' = v.val m' ∧ (v.val m').isSome = true) : Inv P Γ (withAmount s' w p v) m' := by
  unfold withAmount
  split
  · rename_i q
    obtain ⟨e, there⟩ := h q.1 q.2.1 q.2.2
    refine ⟨{ I.core with held := fun t b hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
    rcases List.mem_cons.1 hm with e' | hm
    · cases e'
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 there
      rw [hx] at e
      simp [Test.val, e, hx, evalJcc64]
    · exact I.core.held _ _ hm
  · exact I

theorem store_ok (F : Fits P Γ) (I : Inv P Γ s m) {S : Runtime} {fs : List Stm} {k d : Nat} {w : MemWidth} {x v : E} {o : Nat} (h : store P s w x o v = some s')
    (r : (Stm.st w x o v).eval S fs (k + 1) d m = .ok m') : Inv P Γ s' m' := by
  have C := I.core
  have fa := far_eq; have l3 := least_eq; have sz := size_pos w
  have r := Res.of_ok r
  simp only [Option.bind_eq_some_iff] at r
  obtain ⟨a, va, y, vv, st⟩ := r
  have K := store_keeps C.flat st
  unfold store at h
  split at h
  · rename_i p q
    obtain rfl : a = p := abs_ok F C q va
    obtain ⟨s₁, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨I₁, W, -⟩ := write_ok F I hs (fun _ _ _ hm => by cases hm) K
    refine withAmount_ok ?_ fun ew ep mv => ?_
    rotate_left
    · subst ew
      have pay : paying.val m' = some y := by
        show m'.load .b8 (UInt64.ofNat ixData + off (.ofNat 4)) = some y
        rw [ofNat_off _ (by decide), ← ep]; exact at_addr.trans (store_load C.flat st)
      have same : v.val m' = v.val m := by
        have one : ∀ q : Nat, q + 8 ≤ input → (q + 8 ≤ ixData + 4 ∨ ixData + 12 ≤ q) → (at_ q).val m' = (at_ q).val m := fun q h1 h2 => by
          rw [at_val, at_val]
          refine W.keeps.load C.flat (by rw [lit_toNat (by have := input_eq; omega)]; exact W.off_heap F h1 (by
            rw [ep]
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true]
            exact h2.imp Nat.ble_eq_true_of_le Nat.ble_eq_true_of_le))
        simp only [amounts, List.mem_cons, List.not_mem_nil, or_false] at mv
        rcases mv with rfl | rfl | rfl
        · exact one _ (by decide) (by decide)
        · exact one _ (by decide) (by decide)
        · exact one _ (by decide) (by decide)
      exact ⟨pay.trans (same.trans vv).symm, by rw [same, vv]; rfl⟩
    split
    · rename_i hv q
      refine ⟨{ I₁.core with cells := fun w' p' h' hm => ?_ }, fun on => ⟨(I₁.track on).res, (I₁.track on).lam, (I₁.track on).zero, (I₁.track on).covered⟩⟩
      rcases List.mem_cons.1 hm with e | hm
      · cases e
        refine ⟨W.low (List.mem_singleton_self _), _, at_addr.trans (reads_back C.flat st), HV.ok_len (cellVal_ok F C vv q) fun j ej => ?_⟩
        exact by
          have o := cellVal_ok F C vv q
          rw [ej] at o
          exact lengths_stay F C W rfl o.1
      · exact I₁.core.cells _ _ _ hm
    · exact I₁
  · rename_i j q k
    obtain ⟨hj, hq, rfl⟩ := abs_ok F C k va
    split at h
    rotate_left
    · cases h
    rename_i ho
    have ho := Nat.le_of_ble_eq_true ho
    dsimp only at h
    rw [ofNat_off _ (by omega), Nat.add_assoc] at st K
    have at_ : (UInt64.ofNat (Γ.A j + (q + o))).toNat = Γ.A j + (q + o) := F.nat hj (by omega)
    have K : Keeps ([] ++ [(j, q + o, some (size w))].map (place Γ)) m m' := by simpa only [place, List.nil_append, List.map_cons, List.map_nil, at_] using K
    have lt : ∀ j' o' n', (j', o', n') ∈ ([(j, q + o, some (size w))] : List Part) → j' < Γ.c := fun _ _ _ hm => by cases List.mem_singleton.1 hm; exact hj
    split at h
    · rename_i s₁ hs
      cases h
      obtain ⟨I₁, W, ls⟩ := write_ok F I hs lt K
      refine put_ok I₁ hj (Nat.le_of_ble_eq_true (W.parts _ _ _ (List.mem_singleton_self _)).2.2) (x := readBack w y) (fun e => ?_) fun z e hz st' => HV.ok_stable st' (cellVal_ok F C vv hz)
      subst e; exact reads_back C.flat st
    · split at h
      · rename_i c
        obtain ⟨rfl, hl, rfl, ms, sp⟩ := c
        cases h
        cases vv
        have W : Writes Γ [] [(j, q + o, some 8)] m m' := ⟨K, rfl, fun j o n hm => ⟨lt _ _ _ hm, (misses_ok ms hm).1, (misses_ok ms hm).2.1⟩⟩
        refine ⟨C.missed F W ms fun j' hj' x hx => ?_, fun on => (I.track on).same (spares_ok F C on W sp).1 (spares_ok F C on W sp).2 rfl rfl rfl rfl⟩
        by_cases e : Γ.A j' = Γ.A j
        · have : wd m' (Γ.A j + aLen) = some 0 := by rw [← hl]; exact reads_back C.flat st
          rw [e, this] at hx; cases hx; exact Nat.zero_le _
        · refine C.ext j' hj' x ?_
          rw [← hx]
          exact (W.word F C hj' .b8 (by decide) fun k o' n' hk => by cases List.mem_singleton.1 hk; exact .inl e).symm
      · split at h
        · rename_i c
          obtain ⟨rfl, rfl⟩ := c
          rw [Nat.zero_add] at st
          exact special_ok F I h hj va vv st
        · cases h
  · rename_i j q n k
    obtain ⟨hj, a1, a2, a3⟩ := abs_ok F C k va
    split at h
    rotate_left
    · cases h
    rename_i ho
    have ho := Nat.le_of_ble_eq_true ho
    have sm := F.small hj
    refine (write_ok F I h (fun _ _ _ hm => by cases List.mem_singleton.1 hm; exact hj) (K.widen fun w' hw' => ⟨_, List.mem_singleton_self _, ?_⟩)).1
    cases List.mem_singleton.1 hw'
    have : (a + off (.ofNat o)).toNat = a.toNat + o := by rw [off_nat (by omega), UInt64.toNat_add, lit_toNat (by omega)]; omega
    simp only [place, this]; omega
  · cases h

/-! ## Tests -/

section
variable {tt : Test} {b : Bool}

theorem lookup_ok (I : Inv P Γ s m) {b' : Bool} : ∀ (l : List (Test × Bool)), (∀ x ∈ l, x ∈ s.held) → lookup tt l = some b' → tt.val m = some b'
  | [], _, h => by cases h
  | x :: l, sub, h => by
    unfold lookup at h
    split at h
    · rename_i q; cases h; exact q ▸ I.core.held _ _ (sub _ List.mem_cons_self)
    · exact lookup_ok I l (fun y hy => sub y (List.mem_cons_of_mem _ hy)) h

theorem truth_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) {b' : Bool} (e : truth s tt = some b') : b' = b := by
  unfold truth at e
  split at e
  · rename_i q
    cases e
    exact Option.some.inj ((lookup_ok I s.held (fun _ h => h) q).symm.trans h)
  · split at e
    · rename_i u v h1 h2
      cases e
      simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      rw [show x = u from abs_ok F I.core h1 hx, show y = v from abs_ok F I.core h2 hy] at h
      exact h
    · cases e

theorem other_ok (F : Fits P Γ) (I : Inv P Γ s m) {j : Nat} (ne : Γ.on → Γ.A j ≠ Γ.A Γ.i) : ∃ s', s.other P j = some s' ∧ Inv P Γ s' m := by
  unfold St.other
  split
  · rename_i e; exact absurd (F.self _ e).2.2 (ne (F.self _ e).1)
  · refine ⟨_, rfl, { I.core with no := fun on k hk hc => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ne on
    · exact I.core.no on k hk hc

theorem learnZero_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) : Inv P Γ (learnZero P s tt b) m := by
  unfold learnZero
  split
  · rename_i q
    obtain ⟨rfl, op, h2, h1⟩ := q
    obtain ⟨x, y, hx, hy, e⟩ := Test.held h
    have y0 : y = 0 := abs_ok F I.core h2 hy
    have stable := (by have sd := F.sound; simp only [Asked.sound, Bool.and_eq_true] at sd; exact sd.1.1.1.1.1.1 : P.amt.stable = true)
    have xn := F.amt x (HV.ok_stable stable (abs_ok F I.core h1 hx))
    rw [op, y0] at e
    have z : Γ.n = 0 := by rw [← xn]; simpa [evalJcc64] using e
    exact ⟨{ I.core with }, fun on => ⟨(I.track on).res, (I.track on).lam, fun _ => z, fun _ => .inl z⟩⟩
  · exact I

theorem learnMost_ok (I : Inv P Γ s m) (h : tt.val m = some b) : Inv P Γ (learnMost s tt b) m := by
  unfold learnMost
  split
  · rename_i p o n
    split
    · rename_i q
      obtain ⟨rfl, -, lo⟩ := q
      obtain ⟨x, y, hx, hy, le⟩ := le_held (show (Kit.le (.ld .b8 (.lit p) o) (.lit n)).val m = some true from h)
      cases hy
      refine ⟨{ I.core with cells := fun w p' h' hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
      rcases List.mem_cons.1 hm with e | hm
      · cases e
        exact ⟨Nat.le_of_ble_eq_true lo, x, at_addr.trans hx, le⟩
      · exact I.core.cells _ _ _ hm
    · exact I
  · exact I

theorem learnFact_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) : Inv P Γ (learnFact s tt b) m := by
  unfold learnFact
  split
  · rename_i x y hx hy
    split
    · rename_i q
      obtain ⟨rfl, sx, sy⟩ := q
      obtain ⟨u, v, hu, hv, e⟩ := Test.held h
      refine ⟨{ I.core with facts := fun op x' y' hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
      rcases List.mem_cons.1 hm with e' | hm
      · cases e'; exact ⟨sx, sy, u, v, abs_ok F I.core hx hu, abs_ok F I.core hy hv, e⟩
      · exact I.core.facts _ _ _ hm
    · exact I
  · exact I

theorem learnHeld_ok (I : Inv P Γ s m) (h : tt.val m = some b) : Inv P Γ (learnHeld s tt b) m := by
  unfold learnHeld
  split
  · refine ⟨{ I.core with held := fun t' b' hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact h
    · exact I.core.held _ _ hm
  · exact I

theorem learnApart_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) : Inv P Γ (learnApart P s tt b) m := by
  unfold learnApart
  split
  · rename_i j k hx hy
    split
    · rename_i q
      obtain ⟨rfl, op⟩ := q
      obtain ⟨u, v, hu, hv, e⟩ := Test.held h
      obtain ⟨-, -, rfl⟩ := abs_ok F I.core hx hu
      obtain ⟨-, -, rfl⟩ := abs_ok F I.core hy hv
      rw [op] at e
      have ne : Γ.A j ≠ Γ.A k := fun h => by simp [evalJcc64, h] at e
      refine ⟨{ I.core with no := fun on z hz hc => ?_, apart := fun a b hm => ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
      · simp only [List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · split at hz
          · rename_i se; cases List.mem_singleton.1 hz; rw [← (F.self _ se).2.2]; exact ne.symm
          · cases hz
        · split at hz
          · rename_i se; cases List.mem_singleton.1 hz; rw [← (F.self _ se).2.2]; exact ne
          · cases hz
        · exact I.core.no on z hz hc
      · rcases List.mem_cons.1 hm with e' | hm
        · cases e'; exact ne
        · exact I.core.apart _ _ hm
    · exact I
  · exact I

/-- The words of the watched ranges are what they were. -/
theorem Core.word_fixed (F : Fits P Γ) (C : Core P Γ s m) (on : Γ.on) {o k : Nat} (ho : o + 8 ≤ least_)
    (h : (P.fixed.any fun (o', n') => Nat.ble o' k && match n' with | some q => Nat.ble (k + q) (k + q) && Nat.ble (o + 8) (o' + q) | none => true) = true) (le : k ≤ o) :
    wd m (Γ.A Γ.i + o) = wd Γ.g (Γ.A Γ.i + o) := by
  obtain ⟨⟨o', n'⟩, hp, h⟩ := List.any_eq_true.1 h
  have l3 := least_eq
  refine load_same F.flat C.flat C.rd fun x h1 h2 => C.fixed on _ hp x ⟨_, List.mem_singleton_self _, ?_⟩
  rw [F.nat F.here (by omega)] at h1 h2
  simp only [size] at h2
  simp only [Bool.and_eq_true] at h
  have a := Nat.le_of_ble_eq_true h.1
  have := span_ge (Γ.L Γ.i)
  cases n' with
  | none => simp only [place]; omega
  | some q =>
    have h := h.2
    simp only [Bool.and_eq_true] at h
    have := Nat.le_of_ble_eq_true h.2
    simp only [place]; omega

theorem has_ok (F : Fits P Γ) (C : Core P Γ s m) (on : Γ.on) {a n o : Nat} (h : (P.fixed.any fun (o', n') => Nat.ble o' a && match n' with | some k => Nat.ble (a + n) (o' + k) | none => true) = true) (h1 : a ≤ o) (h2 : o + 8 ≤ a + n)
    (ho : o + 8 ≤ least_) : wd m (Γ.A Γ.i + o) = wd Γ.g (Γ.A Γ.i + o) := by
  refine C.word_fixed F on (k := a) ho ?_ h1
  obtain ⟨⟨o', n'⟩, hp, h⟩ := List.any_eq_true.1 h
  refine List.any_eq_true.2 ⟨_, hp, ?_⟩
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases n' with
  | none => rfl
  | some k =>
    have := Nat.le_of_ble_eq_true h.2
    simp only [Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (Nat.le_refl _), Nat.ble_eq_true_of_le (by omega)⟩

theorem learnKnown_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) : ∃ s', learnKnown P s tt b = some s' ∧ Inv P Γ s' m := by
  unfold learnKnown
  split
  · rename_i op x o v
    split
    · rename_i j q hx
      split
      · rename_i k
        refine other_ok F I fun on e => ?_
        simp only [Bool.and_eq_true] at k
        obtain ⟨⟨r, u⟩, hm, k⟩ := List.any_eq_true.1 k.2
        simp only [Bool.and_eq_true, bne_iff_ne] at k
        obtain ⟨a, k'⟩ := k
        obtain rfl := Nat.eq_of_beq_eq_true a
        have ho := Nat.le_of_ble_eq_true (by assumption : Nat.ble o farthest = true ∧ _).1
        have fa := far_eq
        simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨y, hy, z, hz, h⟩ := h
        cases hz
        obtain ⟨p, vp, hy⟩ := Option.bind_eq_some_iff.1 (show (x.val m).bind (fun a => m.load .b8 (a + off (.ofNat o))) = some y from hy)
        obtain ⟨-, -, rfl⟩ := abs_ok F I.core hx vp
        rw [ofNat_off _ (by omega), Nat.add_assoc, e] at hy
        have sd := F.sound
        simp only [Asked.sound, Bool.and_eq_true] at sd
        have kn := List.all_eq_true.mp sd.1.1.1.2 _ hm
        simp only [Bool.and_eq_true] at kn
        have := has_ok F I.core on kn.1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_ble_eq_true kn.2)
        have hy : wd m (Γ.A Γ.i + (q + o)) = some y := hy
        rw [this, F.known _ hm] at hy
        cases hy
        exact k' h
      · exact ⟨_, rfl, I⟩
    · exact ⟨_, rfl, I⟩
  · exact ⟨_, rfl, I⟩

theorem learn_ok (F : Fits P Γ) (I : Inv P Γ s m) (h : tt.val m = some b) : ∃ s', learn P s tt b = some s' ∧ Inv P Γ s' m :=
  learnKnown_ok F (learnApart_ok F (learnHeld_ok (learnFact_ok F (learnMost_ok (learnZero_ok F I h) h) h) h) h) h
end

/-! ## Two ways -/

theorem HV.join_ok {a b h : HV} {x : UInt64} (e : a.join b = some h) (o : a.ok Γ m x ∨ b.ok Γ m x) : h.ok Γ m x := by
  unfold HV.join at e
  split at e
  · rename_i q; cases e; subst q; exact o.elim id id
  · split at e
    · cases e
      rcases o with rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    · cases e
      rcases o with rfl | o
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans o (Nat.le_max_right _ _)
    · cases e
      rcases o with o | rfl
      · exact Nat.le_trans o (Nat.le_max_right _ _)
      · exact Nat.le_max_left _ _
    · cases e
      rcases o with o | o
      · exact Nat.le_trans o (Nat.le_max_left _ _)
      · exact Nat.le_trans o (Nat.le_max_right _ _)
    · cases e

theorem Q.zero_rel {q : Q} {n a b : Nat} (z : n = 0) (h : b = a) : q.rel n a b := by cases q <;> simp only [Q.rel] <;> omega

theorem Q.join_ok {a b q : Q} {za zb : Bool} {n x y : Nat} (e : Q.join a b za zb = some q) : ((za = true → n = 0) → a.rel n x y → q.rel n x y) ∧ ((zb = true → n = 0) → b.rel n x y → q.rel n x y) := by
  unfold Q.join at e
  split at e
  · rename_i h; cases e; subst h; exact ⟨fun _ h => h, fun _ h => h⟩
  · split at e
    · rename_i h
      cases e
      exact ⟨fun z r => Q.zero_rel (z h.1) (by rw [h.2] at r; exact r), fun _ r => r⟩
    · split at e
      · rename_i h
        cases e
        exact ⟨fun _ r => r, fun z r => Q.zero_rel (z h.1) (by rw [h.2] at r; exact r)⟩
      · split at e
        · rename_i h
          cases e
          have go : ∀ {c : Q}, (c = .same ∨ c = .up) → c.rel n x y → Q.up.rel n x y := fun h r => by
            rcases h with rfl | rfl
            · exact Nat.le_of_eq (show y = x from r).symm
            · exact r
          exact ⟨fun _ => go h.1, fun _ => go h.2⟩
        · cases e

theorem join_ok {u : St} (h : s.join t = some u) (o : Inv P Γ s m ∨ Inv P Γ t m) : Inv P Γ u m := by
  unfold St.join at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, l, hl, rfl⟩ := h
  have both : ∀ {α : Type} [BEq α] [LawfulBEq α] {a : α} {x y : List α}, a ∈ x.filter y.contains → a ∈ x ∧ a ∈ y := fun h => by
    obtain ⟨a, b⟩ := List.mem_filter.1 h; exact ⟨a, List.contains_iff_mem.mp b⟩
  rcases o with I | I
  · refine ⟨{ I.core with cells := fun w p h' hm => ?_, puts := fun _ _ _ hm => I.core.puts _ _ _ (both hm).1, held := fun _ _ hm => I.core.held _ _ (both hm).1, facts := fun _ _ _ hm => I.core.facts _ _ _ (List.mem_filter.1 hm).1,
                          fresh := fun _ _ hm => I.core.fresh _ _ (both hm).1, no := fun on _ hm => I.core.no on _ (both hm).1, apart := fun _ _ hm => I.core.apart _ _ (both hm).1, toks := fun _ hm => I.core.toks _ (both hm).1 },
      fun on => ⟨(Q.join_ok hr).1 (fun z => by rw [(I.track on).zero z]; rfl) (I.track on).res, (Q.join_ok hl).1 (fun z => by rw [(I.track on).zero z]; rfl) (I.track on).lam, fun z => (I.track on).zero (Bool.and_eq_true_iff.1 z).1, fun z => (I.track on).covered (Bool.and_eq_true_iff.1 z).1⟩⟩
    obtain ⟨⟨w', p', h₁⟩, hm, e⟩ := List.mem_filterMap.1 hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨h₂, c, j, hj, e⟩ := e
    cases e
    obtain ⟨a, x, hx, b⟩ := I.core.cells _ _ _ hm
    exact ⟨a, x, hx, HV.join_ok hj (.inl b)⟩
  · refine ⟨{ I.core with cells := fun w p h' hm => ?_, puts := fun _ _ _ hm => I.core.puts _ _ _ (both hm).2, held := fun _ _ hm => I.core.held _ _ (both hm).2, facts := fun _ _ _ hm => (by obtain ⟨y, hy, e⟩ := List.any_eq_true.1 (List.mem_filter.1 hm).2; have e := of_decide_eq_true e; subst e; exact I.core.facts _ _ _ hy),
                          fresh := fun _ _ hm => I.core.fresh _ _ (both hm).2, no := fun on _ hm => I.core.no on _ (both hm).2, apart := fun _ _ hm => I.core.apart _ _ (both hm).2, toks := fun _ hm => I.core.toks _ (both hm).2 },
      fun on => ⟨(Q.join_ok hr).2 (fun z => by rw [(I.track on).zero z]; rfl) (I.track on).res, (Q.join_ok hl).2 (fun z => by rw [(I.track on).zero z]; rfl) (I.track on).lam, fun z => (I.track on).zero (Bool.and_eq_true_iff.1 z).2, fun z => (I.track on).covered (Bool.and_eq_true_iff.1 z).2⟩⟩
    obtain ⟨⟨w', p', h₁⟩, hm, e⟩ := List.mem_filterMap.1 hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨h₂, c, j, hj, e⟩ := e
    cases e
    obtain ⟨a, x, hx, b⟩ := I.core.cells _ _ _ (cellAt_mem c)
    exact ⟨a, x, hx, HV.join_ok hj (.inr b)⟩

/-- The scan came to a state, and it is what the memory is. -/
def Good (P : Asked) (Γ : Ctx) (m : GuestMem) (r : Option St) : Prop := ∃ s', r = some s' ∧ Inv P Γ s' m

theorem meet_ok {x y : Option (Option St)} {r : Option St} (h : meet x y = some r) (o : (∃ r', x = some r' ∧ Good P Γ m r') ∨ ∃ r', y = some r' ∧ Good P Γ m r') : Good P Γ m r := by
  unfold meet at h
  split at h
  · rcases o with ⟨r', e, s, rfl, -⟩ | ⟨r', e, g⟩
    · cases e
    · rw [h] at e; cases e; exact g
  · rcases o with ⟨r', e, g⟩ | ⟨r', e, s, rfl, -⟩
    · rw [h] at e; cases e; exact g
    · cases e
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨u, rfl, join_ok hu ?_⟩
    rcases o with ⟨r', e, s, rfl, I⟩ | ⟨r', e, s, rfl, I⟩ <;> cases e
    · exact .inl I
    · exact .inr I
  · cases h

theorem on_ok {x : Option (Option St)} {f : St → Option (Option St)} {r : Option St} (h : on x f = some r) : ∃ r', x = some r' ∧ ∀ s, r' = some s → f s = some r := by
  unfold on at h
  obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨r', hr, fun s e => by subst e; exact h⟩

theorem ways_ok (F : Fits P Γ) (I : Inv P Γ s m) {tt : Test} {b : Bool} {f g : St → Option (Option St)} {r : Option St} (v : tt.val m = some b) (h : ways P s tt f g = some r)
    (hf : b = true → ∀ s' r', Inv P Γ s' m → f s' = some r' → Good P Γ m' r') (hg : b = false → ∀ s' r', Inv P Γ s' m → g s' = some r' → Good P Γ m' r') : Good P Γ m' r := by
  unfold ways at h
  split at h
  · rename_i e; exact hf (truth_ok F I v e).symm _ _ I h
  · rename_i e; exact hg (truth_ok F I v e).symm _ _ I h
  · refine meet_ok h ?_
    have some_ : ∀ {x y : Option (Option St)}, meet x y = some r → (∃ a, x = some a) ∧ ∃ a, y = some a := fun h => by
      unfold meet at h
      split at h
      · exact ⟨⟨_, rfl⟩, _, h⟩
      · exact ⟨⟨_, h⟩, _, rfl⟩
      · exact ⟨⟨_, rfl⟩, _, rfl⟩
      · cases h
    obtain ⟨⟨a, ha⟩, c, hc⟩ := some_ h
    obtain ⟨s', e, I'⟩ := learn_ok F I v
    cases b with
    | true =>
      refine .inl ⟨a, ha, ?_⟩
      obtain ⟨r', e1, k⟩ := on_ok ha
      cases e1
      exact hf rfl _ _ I' (k _ e)
    | false =>
      refine .inr ⟨c, hc, ?_⟩
      obtain ⟨r', e1, k⟩ := on_ok hc
      cases e1
      exact hg rfl _ _ I' (k _ e)

#assert_std_axioms Fits.high Fits.small

end SolanaLift.Vault.AccountScan
