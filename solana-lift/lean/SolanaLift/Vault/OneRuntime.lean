-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Progress

/-!
# One runtime that does all that is asked

The theorems about the vault's program ask much of the runtime: that its functions write where they are told (`Tidy'`), what the System program does (`SystemDoes`), that the hash is one function (`Hashes`),
that it answers who asks well (`Serves`, `Pays`, `Rents`), what a byte costs (`Priced`), and that it tells one slot. Each was written by itself. Here is one function that does all of it at once (`Chain.run`),
for any hash, any way to derive addresses, any slot and any rent (`Chain`). So no two of them contradict each other, and a statement that has them all as premises says something.

It is written from what Agave does, and it is no model of it: it leaves out what the vault's program never asks, and where Agave refuses for a reason that no premise names it may answer.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-! ## Bytes written -/

/-- The bytes `l` put at `p`. -/
def fill : List UInt8 → Nat → GuestMem → Option GuestMem
  | [], _, g => some g
  | b :: l, p, g => (g.store .b1 (.ofNat p) b.toUInt64).bind (fill l (p + 1))

section
variable {g g' m : GuestMem} {p : Nat} {l : List UInt8}

theorem low_byte (b : UInt8) : lowOf .b1 b.toUInt64 = b.toUInt64 := by
  have := b.toNat_lt
  have e : (b.toUInt64 &&& 0xFF).toUInt8 = b := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt8.toNat_toUInt64, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [lowOf, wordOf, writeBytesLE, get!_set!, e]
  rfl

theorem byte_stored (F : Flat g) {a : UInt64} {b : UInt8} (h : g.store .b1 a b.toUInt64 = some m) : (memOf m).byte a = b ∧ (memOf g).rd a := by
  have K := store_keeps F h
  obtain ⟨r, e⟩ := load_some K.flat (store_load_low F h)
  rw [low_byte] at e
  refine ⟨UInt8.toNat_inj.mp ?_, ?_⟩
  · have := congrArg UInt64.toNat e
    simpa [wordOf] using this.symm
  · have := r 0 (by decide)
    rwa [K.rd, show a + UInt64.ofNat 0 = a by simp] at this

/-- **What was put is there**, where a program may read, and nothing else has changed. -/
theorem fill_ok : ∀ (l : List UInt8) {p : Nat} {g g' : GuestMem}, Flat g → p + l.length < 2 ^ 64 → fill l p g = some g' →
    Keeps [(p, l.length)] g g' ∧ Readable g (.ofNat p) l.length ∧ ∀ i (h : i < l.length), (memOf g').byte (.ofNat (p + i)) = l[i]
  | [], _, _, _, F, _, h => by cases h; exact ⟨.refl F, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | b :: l, p, g, g', F, s, h => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [List.length_cons] at s
    have n : (UInt64.ofNat p).toNat = p := lit_toNat (by omega)
    have K1 := store_keeps F h1
    rw [n] at K1
    obtain ⟨b1, r1⟩ := byte_stored F h1
    obtain ⟨K2, r2, b2⟩ := fill_ok l K1.flat (by omega) h2
    refine ⟨(K1.widen fun w hw => ?_).trans (K2.widen fun w hw => ?_), fun k hk => ?_, fun i hi => ?_⟩
    · cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by simp only [size, List.length_cons]; omega⟩
    · cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by simp only [List.length_cons]; omega⟩
    · cases k with
      | zero => rwa [show UInt64.ofNat p + UInt64.ofNat 0 = .ofNat p by simp]
      | succ k =>
        have := r2 k (by rw [List.length_cons] at hk; omega)
        rwa [K1.rd, ofNat_add, show p + 1 + k = p + (k + 1) by omega, ← ofNat_add] at this
    · cases i with
      | zero =>
        rw [Nat.add_zero, K2.byte _ (by rintro ⟨w, hw, a, -⟩; cases List.mem_singleton.1 hw; rw [n] at a; omega)]
        exact b1
      | succ i =>
        have := b2 i (by rw [List.length_cons] at hi; omega)
        rw [show p + (i + 1) = p + 1 + i by omega, this]; rfl

theorem fill_goes : ∀ (l : List UInt8) {p : Nat} {g : GuestMem}, Flat g → Readable g (.ofNat p) l.length → 2 ^ 32 ≤ p → p + l.length < 2 ^ 64 → ∃ g', fill l p g = some g'
  | [], _, g, _, _, _, _ => ⟨g, rfl⟩
  | b :: l, p, g, F, r, hi, s => by
    rw [List.length_cons] at r s
    have n : (UInt64.ofNat p).toNat = p := lit_toNat (by omega)
    obtain ⟨m, h1⟩ := store_some F (w := .b1) b.toUInt64 (fun k hk => r k (by simp only [size] at hk; omega)) (by rw [n]; exact hi)
    have K := store_keeps F h1
    obtain ⟨g', h2⟩ := fill_goes l (p := p + 1) K.flat (fun k hk => by
      have := r (k + 1) (by omega)
      rw [K.rd, ofNat_add, show p + 1 + k = p + (k + 1) by omega, ← ofNat_add]; exact this) (by omega) (by omega)
    exact ⟨g', by simp only [fill, h1, Option.bind_some, h2]⟩

theorem bytesAt_length (g : GuestMem) (a : UInt64) (n : Nat) : (bytesAt g a n).length = n := by simp [bytesAt]

theorem fill_bytes (F : Flat g) (s : p + l.length < 2 ^ 64) (h : fill l p g = some g') : bytesAt g' (.ofNat p) l.length = l := by
  refine List.ext_getElem (bytesAt_length _ _ _) fun i h1 h2 => ?_
  rw [← (fill_ok l F s h).2.2 i h2, ← ofNat_add]
  simp [bytesAt]

/-- The bytes `n` of what was put, from `a.length` on. -/
theorem fill_part (F : Flat g) {a b c : List UInt8} (s : p + (a ++ (b ++ c)).length < 2 ^ 64) (h : fill (a ++ (b ++ c)) p g = some g') : bytesAt g' (.ofNat (p + a.length)) b.length = b := by
  have e := fill_bytes F s h
  rw [List.length_append, List.length_append, bytes_add, bytes_add] at e
  have e := (List.append_inj e (bytesAt_length _ _ _)).2
  have e := (List.append_inj e (bytesAt_length _ _ _)).1
  rwa [ofNat_add] at e

/-- A word of what was put. -/
theorem fill_word (F : Flat g) {a c : List UInt8} {v : UInt64} (s : p + (a ++ (leB 8 v ++ c)).length < 2 ^ 64) (h : fill (a ++ (leB 8 v ++ c)) p g = some g') : wd g' (p + a.length) = some v := by
  have e := fill_part F s h
  rw [leB_length, bytes_word] at e
  obtain ⟨K, r, -⟩ := fill_ok _ F s h
  rw [← leB_inj e]
  refine load_word K.flat fun k hk => ?_
  have := r (a.length + k) (by simp only [List.length_append, leB_length]; simp only [size] at hk; omega)
  rwa [K.rd, ofNat_add, Nat.add_assoc, ← ofNat_add]

/-- **The bytes `l` put at the address `a`**, which is of the program's memory. -/
def write (l : List UInt8) (a : UInt64) (g : GuestMem) : Option GuestMem := if l = [] ∨ a.toNat + l.length < 2 ^ 41 then fill l a.toNat g else none

theorem write_fill {a : UInt64} (h : write l a g = some g') : fill l a.toNat g = some g' ∧ a.toNat + l.length < 2 ^ 64 := by
  unfold write at h
  split at h
  · rename_i c
    refine ⟨h, ?_⟩
    rcases c with rfl | c
    · have := a.toNat_lt; simpa using this
    · omega
  · cases h

theorem write_ok (F : Flat g) {a : UInt64} (h : write l a g = some g') : Keeps [(a.toNat, l.length)] g g' ∧ bytesAt g' a l.length = l := by
  obtain ⟨h, s⟩ := write_fill h
  have := fill_bytes F s h
  rw [UInt64.ofNat_toNat] at this
  exact ⟨(fill_ok l F s h).1, this⟩

theorem rd_low (F : Flat g) {a : UInt64} (h : (memOf g).rd a) : a.toNat < 2 ^ 35 := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  simp only [memOf, inStack, inInput, inHeap, inRo] at h
  omega

/-- What can be read lies low, and does not go round. -/
theorem readable_low (F : Flat g) {a : UInt64} {n : Nat} (h : Readable g a n) (pos : 0 < n) : a.toNat + n < 2 ^ 37 := by
  have h0 := rd_low F (h 0 pos)
  rw [show a + UInt64.ofNat 0 = a by simp] at h0
  by_cases big : n ≤ 2 ^ 36
  · omega
  · have := rd_low F (h (2 ^ 36) (by omega))
    rw [add_small (by omega)] at this
    omega

theorem write_goes (F : Flat g) {a : UInt64} (r : Readable g a l.length) (hi : l = [] ∨ 2 ^ 32 ≤ a.toNat) : ∃ g', write l a g = some g' := by
  by_cases e : l = []
  · subst e; exact ⟨g, rfl⟩
  · have := readable_low F r (List.length_pos_iff.2 e)
    unfold write
    rw [ite_eq_left (.inr (by omega))]
    exact fill_goes l F (by rwa [UInt64.ofNat_toNat]) (hi.resolve_left e) (by omega)
end

/-! ## The functions of memory -/

/-- The slices from number `i` on, `n` of them, that the words at `p` tell. -/
def slicesAt (g : GuestMem) (p : UInt64) : Nat → Nat → Option (List (UInt64 × UInt64))
  | _, 0 => some []
  | i, n + 1 => (g.load .b8 (p + .ofNat (16 * i))).bind fun a => (g.load .b8 (p + .ofNat (16 * i + 8))).bind fun b => (slicesAt g p (i + 1) n).map ((a, b) :: ·)

/-- The words at `p` tell the slices `l`. -/
def Tell (g : GuestMem) (p : UInt64) (l : List (UInt64 × UInt64)) : Prop :=
  ∀ (i : Nat) (y : UInt64 × UInt64), l[i]? = some y → g.load .b8 (p + .ofNat (16 * i)) = some y.1 ∧ g.load .b8 (p + .ofNat (16 * i + 8)) = some y.2

theorem slicesAt_is {g : GuestMem} {p : UInt64} : ∀ (l : List (UInt64 × UInt64)) (i : Nat),
    (∀ (j : Nat) (y : UInt64 × UInt64), l[j]? = some y → g.load .b8 (p + .ofNat (16 * (i + j))) = some y.1 ∧ g.load .b8 (p + .ofNat (16 * (i + j) + 8)) = some y.2) → slicesAt g p i l.length = some l
  | [], _, _ => rfl
  | y :: l, i, h => by
    obtain ⟨a, b⟩ := h 0 y rfl
    simp only [Nat.add_zero] at a b
    have t := slicesAt_is l (i + 1) fun j z hz => by
      have := h (j + 1) z hz
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    simp only [List.length_cons, slicesAt, a, b, t, Option.bind_some, Option.map_some]

/-- There are not so many that their number goes round: some of their words would lie where nothing can be read. -/
theorem Tell.few {g : GuestMem} (F : Flat g) {p : UInt64} {l : List (UInt64 × UInt64)} (h : Tell g p l) : (UInt64.ofNat l.length).toNat = l.length := by
  refine lit_toNat (Classical.byContradiction fun big => ?_)
  have hp := p.toNat_lt
  let i := ((2 ^ 63 + 2 ^ 64 - p.toNat) / 16 + 1) % 2 ^ 60
  have hi : i < l.length := by have : i < 2 ^ 60 := Nat.mod_lt _ (by decide); omega
  have r := (load_some F (h i _ (List.getElem?_eq_getElem hi)).1).1 0 (by decide)
  rw [show p + UInt64.ofNat (16 * i) + UInt64.ofNat 0 = p + .ofNat (16 * i) by simp] at r
  have := rd_low F r
  rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at this
  simp only [i] at this
  omega

theorem Tell.read {g : GuestMem} (F : Flat g) {p : UInt64} {l : List (UInt64 × UInt64)} (h : Tell g p l) : slicesAt g p 0 (UInt64.ofNat l.length).toNat = some l := by
  rw [h.few F]
  exact slicesAt_is l 0 fun j y hy => by rw [Nat.zero_add]; exact h j y hy

/-- **What a chain is made of**, as its programs see it: a hash, the addresses that seeds have, the present slot with the rest of the clock, and the rent. -/
structure Chain where
  hash : List UInt8 → Nat → UInt64
  /-- `sol_create_program_address`: none where the point is on the curve. -/
  derive : Dg → List (List UInt8) → Option Dg
  slot : UInt64
  /-- The clock's other words. -/
  stamp : List UInt8
  stamped : stamp.length = 32
  rate : UInt64
  years : UInt64
  known : years = 0x3FF0000000000000 ∨ years = 0x4000000000000000
  priced : rate ≠ 0 ∧ rate.toNat ≤ 2 ^ 32

/-- The first bump from 255 down to 1 with which the seeds have an address. The runtime does not try 0. -/
def Chain.find (c : Chain) (I : Dg) (seeds : List (List UInt8)) : Option (Dg × UInt8) :=
  (List.range 255).findSome? fun i => (c.derive I (seeds ++ [[.ofNat (255 - i)]])).map (·, .ofNat (255 - i))

theorem Chain.find_derives {c : Chain} {I : Dg} {seeds : List (List UInt8)} {x : Dg} {b : UInt8} (h : c.find I seeds = some (x, b)) : c.derive I (seeds ++ [[b]]) = some x := by
  obtain ⟨i, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, h1, e⟩ := Option.map_eq_some_iff.1 h
  cases e; exact h1

/-! ## The System program -/

/-- The instruction at `ix` is one for the System program, with `n` accounts at `M` and `len` bytes at `D`. -/
structure Asks (g : GuestMem) (ix M D n len : UInt64) : Prop where
  program : ∃ s, g.load .b8 ix = some s ∧ ∀ j, j < 4 → g.load .b8 (s + .ofNat (8 * j)) = some 0
  metas : g.load .b8 (ix + 8) = some M
  count : g.load .b8 (ix + 16) = some n
  data : g.load .b8 (ix + 24) = some D
  len : g.load .b8 (ix + 32) = some len

/-- Account `i` of it is the one with its header at `a`. -/
structure Refers (g : GuestMem) (M : UInt64) (i a : Nat) : Prop where
  place : input ≤ a ∧ a < 2 ^ 42
  key : g.load .b8 (M + .ofNat (16 * i)) = some (.ofNat (a + aKey))

/-- The account at `t` signs: it did so in the transaction, or it is the address of the seeds that are shown with the call. -/
def Signs (c : Chain) (I : Dg) (g : GuestMem) (signers k : UInt64) (t : Nat) : Prop :=
  g.load .b1 (.ofNat (t + aSigner)) = some 1 ∨ k = 1 ∧ ∃ q l, g.load .b8 signers = some q ∧ g.load .b8 (signers + 8) = some (.ofNat l.length) ∧ Tell g q l ∧
    c.derive I (l.map fun y => bytesAt g y.1 y.2.toNat) = some (dgOf g (.ofNat (t + aKey)))

/-- The bytes of an account that was made, from its owner on. -/
def madeBytes (o : Nat → UInt64) (lam sp : UInt64) : List UInt8 :=
  leB 8 (o 0) ++ (leB 8 (o 1) ++ (leB 8 (o 2) ++ (leB 8 (o 3) ++ (leB 8 lam ++ (leB 8 sp ++ List.replicate sp.toNat 0)))))

/-- **What an invocation of the System program does**, by the program `I`. -/
inductive Invokes (c : Chain) (I : Dg) (g : GuestMem) (ix n signers k : UInt64) : GuestMem → Prop
  | transfer {M D v x y : UInt64} {a b : Nat} {m g' : GuestMem} (is : Asks g ix M D 2 12) (two : n = 2) (ra : Refers g M 0 a) (rb : Refers g M 1 b) (tag : g.load .b4 D = some 2) (hv : g.load .b8 (D + 4) = some v)
      (plain : Plain g a) (signs : Signs c I g signers k a) (into : g.load .b1 (.ofNat (b + aWritable)) = some 1) (apart : Apart a b) (hx : wd g (a + aLamports) = some x) (hy : wd g (b + aLamports) = some y)
      (has : v.toNat ≤ x.toNat) (fits : y.toNat + v.toNat < 2 ^ 64) (h1 : write (leB 8 (x - v)) (.ofNat (a + aLamports)) g = some m) (h2 : write (leB 8 (y + v)) (.ofNat (b + aLamports)) m = some g') :
      Invokes c I g ix n signers k g'
  | create {M D v x y sp : UInt64} {o : Nat → UInt64} {t p : Nat} {m g' : GuestMem} (is : Asks g ix M D 2 52) (two : n = 2) (rt : Refers g M 0 t) (rp : Refers g M 1 p) (tag : g.load .b4 D = some 13)
      (hv : g.load .b8 (D + 4) = some v) (hs : g.load .b8 (D + 12) = some sp) (ho : ∀ j, j < 4 → g.load .b8 (D + .ofNat (20 + 8 * j)) = some (o j)) (small : sp.toNat ≤ growth)
      (free : Plain g t) (known : Signs c I g signers k t) (plain : Plain g p) (signs : Signs c I g signers k p) (apart : p + aData ≤ t ∨ t + aData + sp.toNat ≤ p) (hx : wd g (p + aLamports) = some x) (hy : wd g (t + aLamports) = some y)
      (has : v.toNat ≤ x.toNat) (fits : y.toNat + v.toNat < 2 ^ 64) (h1 : write (leB 8 (x - v)) (.ofNat (p + aLamports)) g = some m) (h2 : write (madeBytes o (y + v) sp) (.ofNat (t + aOwner)) m = some g') :
      Invokes c I g ix n signers k g'
  | createFree {M D y sp : UInt64} {o : Nat → UInt64} {t : Nat} {g' : GuestMem} (is : Asks g ix M D 1 52) (one : n = 1) (rt : Refers g M 0 t) (tag : g.load .b4 D = some 13)
      (hv : g.load .b8 (D + 4) = some 0) (hs : g.load .b8 (D + 12) = some sp) (ho : ∀ j, j < 4 → g.load .b8 (D + .ofNat (20 + 8 * j)) = some (o j)) (small : sp.toNat ≤ growth)
      (free : Plain g t) (known : Signs c I g signers k t) (hy : wd g (t + aLamports) = some y) (h : write (madeBytes o y sp) (.ofNat (t + aOwner)) g = some g') : Invokes c I g ix n signers k g'
  | assign {M D : UInt64} {o : Nat → UInt64} {a : Nat} {g' : GuestMem} (is : Asks g ix M D 1 36) (one : n = 1) (ra : Refers g M 0 a) (tag : g.load .b4 D = some 1)
      (ho : ∀ j, j < 4 → g.load .b8 (D + .ofNat (4 + 8 * j)) = some (o j)) (free : ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0) (signs : Signs c I g signers k a)
      (h : write (leB 8 (o 0) ++ (leB 8 (o 1) ++ (leB 8 (o 2) ++ leB 8 (o 3)))) (.ofNat (a + aOwner)) g = some g') : Invokes c I g ix n signers k g'

/-! ## The runtime -/

/-- The four words of a hash. -/
def digestB (f : Nat → UInt64) : List UInt8 := leB 8 (f 0) ++ (leB 8 (f 1) ++ (leB 8 (f 2) ++ leB 8 (f 3)))

open Classical in
/-- **What each function does**, asked by the program `I`. Those that are not here end the program. -/
noncomputable def Chain.does (c : Chain) (I : Dg) (name : UInt32) (vs : List UInt64) (g : GuestMem) : Option GuestMem :=
  if name = sysKeccak then match vs with
    | [p, n, out] => (slicesAt g p 0 n.toNat).bind fun l => write (digestB (c.hash (l.flatMap fun y => bytesAt g y.1 y.2.toNat))) out g
    | _ => none
  else if name = sysFindPda then match vs with
    | [p, n, q, out, bump] => (slicesAt g p 0 n.toNat).bind fun l => if Readable g q 32 then (c.find (dgOf g q) (l.map fun y => bytesAt g y.1 y.2.toNat)).bind fun x => (write (dgB x.1) out g).bind (write [x.2] bump) else none
    | _ => none
  else if name = sysCreatePda then match vs with
    | [p, n, q, out] => (slicesAt g p 0 n.toNat).bind fun l => if Readable g q 32 then (c.derive (dgOf g q) (l.map fun y => bytesAt g y.1 y.2.toNat)).bind fun x => write (dgB x) out g else none
    | _ => none
  else if name = sysClock then match vs with
    | [a] => write (leB 8 c.slot ++ c.stamp) a g
    | _ => none
  else if name = sysRent then match vs with
    | [a] => write (leB 8 c.rate ++ (leB 8 c.years ++ leB 8 50)) a g
    | _ => none
  else if name = sysMemcpy then match vs with
    | [a, b, n] => if Readable g b n.toNat ∧ (a.toNat + n.toNat ≤ b.toNat ∨ b.toNat + n.toNat ≤ a.toNat) then write (bytesAt g b n.toNat) a g else none
    | _ => none
  else if name = sysMemset then match vs with
    | [a, x, n] => write (List.replicate n.toNat x.toUInt8) a g
    | _ => none
  else if name = sysInvoke then match vs with
    | [ix, _, n, signers, k] => if h : ∃ g', Invokes c I g ix n signers k g' then some h.choose else none
    | _ => none
  else none

open Classical in
/-- **The runtime that the chain is to the program `I`.** -/
noncomputable def Chain.run (c : Chain) (I : Dg) : Runtime := fun name vs g => if Flat g then (c.does I name vs g).map (0, ·) else none

section
variable {c : Chain} {I : Dg} {g g' : GuestMem} {r : UInt64}

theorem run_some {name : UInt32} {vs : List UInt64} (h : c.run I name vs g = some (r, g')) : r = 0 ∧ Flat g ∧ c.does I name vs g = some g' := by
  unfold Chain.run at h
  split at h
  · rename_i F
    obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact ⟨rfl, F, h⟩
  · cases h
theorem run_goes {name : UInt32} {vs : List UInt64} (F : Flat g) (h : c.does I name vs g = some g') : c.run I name vs g = some (0, g') := by
  unfold Chain.run; rw [ite_eq_left F, h]; rfl

theorem digestB_length (f : Nat → UInt64) : (digestB f).length = 32 := by simp [digestB, leB_length]

theorem does_keccak {p n out : UInt64} : c.does I sysKeccak [p, n, out] g = (slicesAt g p 0 n.toNat).bind fun l => write (digestB (c.hash (l.flatMap fun y => bytesAt g y.1 y.2.toNat))) out g := rfl
open Classical in
theorem does_find {p n q out bump : UInt64} : c.does I sysFindPda [p, n, q, out, bump] g =
    (slicesAt g p 0 n.toNat).bind fun l => if Readable g q 32 then (c.find (dgOf g q) (l.map fun y => bytesAt g y.1 y.2.toNat)).bind fun x => (write (dgB x.1) out g).bind (write [x.2] bump) else none := by
  unfold Chain.does; rw [ite_eq_right (by decide), ite_eq_left rfl]
theorem does_clock {a : UInt64} : c.does I sysClock [a] g = write (leB 8 c.slot ++ c.stamp) a g := by
  unfold Chain.does; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
theorem does_rent {a : UInt64} : c.does I sysRent [a] g = write (leB 8 c.rate ++ (leB 8 c.years ++ leB 8 50)) a g := by
  unfold Chain.does; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
open Classical in
theorem does_copy {a b n : UInt64} : c.does I sysMemcpy [a, b, n] g =
    if Readable g b n.toNat ∧ (a.toNat + n.toNat ≤ b.toNat ∨ b.toNat + n.toNat ≤ a.toNat) then write (bytesAt g b n.toNat) a g else none := by
  unfold Chain.does; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
theorem does_set {a x n : UInt64} : c.does I sysMemset [a, x, n] g = write (List.replicate n.toNat x.toUInt8) a g := by
  unfold Chain.does; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
open Classical in
theorem does_invoke {ix infos n signers k : UInt64} : c.does I sysInvoke [ix, infos, n, signers, k] g = if h : ∃ g', Invokes c I g ix n signers k g' then some h.choose else none := by
  unfold Chain.does
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-- An address found, and its bump. -/
theorem found_put (F : Flat g) {x : Dg} {b : UInt8} {out bump : UInt64} (o : out.toNat + 32 ≤ bump.toNat ∨ bump.toNat + 1 ≤ out.toNat) (h : (write (dgB x) out g).bind (write [b] bump) = some g') :
    Keeps [(out.toNat, 32), (bump.toNat, 1)] g g' ∧ dgOf g' out = x ∧ bytesAt g' bump 1 = [b] := by
  obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨K1, b1⟩ := write_ok F h1
  obtain ⟨K2, b2⟩ := write_ok K1.flat h2
  have s := (write_fill h1).2
  rw [dgB_length] at K1 b1 s
  refine ⟨(K1.mono (by simp)).trans (K2.mono (by simp)), ?_, b2⟩
  rw [K2.dg (fun w hw => by cases List.mem_singleton.1 hw; simpa using o) (by omega)]
  rw [bytes_dg] at b1
  exact dgB_inj b1

/-- What the call that finds an address needs and gives. -/
theorem finds_is {p q out bump : UInt64} {l : List (UInt64 × UInt64)} (t : Tell g p l) (h : c.run I sysFindPda [p, .ofNat l.length, q, out, bump] g = some (r, g')) :
    Flat g ∧ ∃ x b, c.find (dgOf g q) (l.map fun y => bytesAt g y.1 y.2.toNat) = some (x, b) ∧ (write (dgB x) out g).bind (write [b] bump) = some g' := by
  obtain ⟨-, F, h⟩ := run_some h
  rw [does_find, t.read F, Option.bind_some] at h
  split at h
  · obtain ⟨⟨x, b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨F, x, b, h1, h2⟩
  · cases h

theorem pda_apart : (UInt64.ofNat pdaAt).toNat + 32 ≤ (UInt64.ofNat bumpAt).toNat ∨ (UInt64.ofNat bumpAt).toNat + 1 ≤ (UInt64.ofNat pdaAt).toNat := by decide

/-- **The address of some seeds** is the one that the chain finds. -/
theorem derived_finds {P x : Dg} {seeds : List (List UInt8)} (d : Derived (c.run I) P seeds x) : ∃ b, c.find P seeds = some (x, b) := by
  obtain ⟨u, u', q, l, h1, h2, h3, h4, h5⟩ := d
  obtain ⟨F, y, b, h6, h7⟩ := finds_is h2 h4
  rw [h1, h3] at h6
  exact ⟨b, by rw [h6, ← h5, (found_put F pda_apart h7).2.1]⟩

/-! ## It writes where it is told -/

/-- Each fixed-output syscall writes only the byte ranges named by its arguments. -/
theorem run_fixed_writes : Tidy (c.run I) := by
  intro name vs l g r g' F ho h
  obtain ⟨-, -, h⟩ := run_some h
  unfold outArgs at ho
  split at ho <;> cases ho
  · -- The hash.
    match vs, h with
    | [p, n, out], h =>
      obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 ((does_keccak (c := c) (I := I) (g := g)).symm.trans h)
      have := (write_ok F h).1
      rwa [digestB_length] at this
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => cases h
  · -- An address found.
    match vs, h with
    | [p, n, q, out, bump], h =>
      obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 ((does_find (c := c) (I := I) (g := g)).symm.trans h)
      split at h
      · obtain ⟨⟨x, b⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        have K1 := (write_ok F h1).1
        have K2 := (write_ok K1.flat h2).1
        rw [dgB_length] at K1
        exact (K1.mono (by simp)).trans (K2.mono (by simp))
      · cases h
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _, h => cases h
  · -- One made of all its seeds.
    match vs, h with
    | [p, n, q, out], h =>
      obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
        have := (write_ok F h).1
        rwa [dgB_length] at this
      · cases h
    | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => cases h
  · -- The clock.
    match vs, h with
    | [a], h =>
      have := (write_ok F ((does_clock (c := c) (I := I) (g := g)).symm.trans h)).1
      rwa [List.length_append, leB_length, c.stamped] at this
    | [], h | _ :: _ :: _, h => cases h
  · -- The rent.
    match vs, h with
    | [a], h =>
      have := (write_ok F ((does_rent (c := c) (I := I) (g := g)).symm.trans h)).1
      rwa [List.length_append, List.length_append, leB_length, leB_length, leB_length] at this
    | [], h | _ :: _ :: _, h => cases h
  -- What is told to who called, and a comparison: no such call is answered here.
  all_goals
    unfold Chain.does at h
    iterate 8 rw [ite_eq_right (by decide)] at h
    cases h

theorem run_tidy : Tidy' (c.run I) := by
  constructor
  · exact run_fixed_writes
  · intro name a b n g r g' hn F h
    obtain ⟨-, -, h⟩ := run_some h
    rcases hn with rfl | rfl
    · rw [does_set] at h
      have := (write_ok F h).1
      rwa [List.length_replicate] at this
    · rw [does_copy] at h
      split at h
      · have := (write_ok F h).1
        rwa [bytesAt_length] at this
      · cases h
  -- This chain has none of these.
  · intro a b n g r g' _ h; obtain ⟨-, -, h⟩ := run_some h; cases h
  · intro a b n o g r g' _ h; obtain ⟨-, -, h⟩ := run_some h; cases h
  · intro a b c' g r g' _ h; obtain ⟨-, -, h⟩ := run_some h; cases h

/-- **Its hash is one function.** -/
theorem run_hashes : Hashes (c.run I) c.hash := by
  intro g g' p out r l F t h i hi
  obtain ⟨-, -, h⟩ := run_some h
  rw [does_keccak, Tell.read F t, Option.bind_some] at h
  obtain ⟨h, s⟩ := write_fill h
  generalize c.hash (l.flatMap fun y => bytesAt g y.1 y.2.toNat) = f at h s ⊢
  have at_ : ∀ k, out + .ofNat (8 * k) = .ofNat (out.toNat + 8 * k) := fun k => by rw [← ofNat_add, UInt64.ofNat_toNat]
  rw [at_]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact fill_word (a := []) F s h
  · exact fill_word (a := leB 8 (f 0)) F s h
  · have e : digestB f = (leB 8 (f 0) ++ leB 8 (f 1)) ++ (leB 8 (f 2) ++ leB 8 (f 3)) := by simp only [digestB, List.append_assoc]
    rw [e] at h s
    exact fill_word F s h
  · have e : digestB f = (leB 8 (f 0) ++ leB 8 (f 1) ++ leB 8 (f 2)) ++ (leB 8 (f 3) ++ []) := by simp only [digestB, List.append_assoc, List.append_nil]
    rw [e] at h s
    exact fill_word F s h

/-- **It tells the chain's slot and no other.** -/
theorem run_tells {t : Nat} (h : Clock (c.run I) t) : t = c.slot.toNat := by
  obtain ⟨u, u', x, h, l, rfl⟩ := h
  obtain ⟨-, F, h⟩ := run_some h
  rw [does_clock] at h
  obtain ⟨h, s⟩ := write_fill h
  have := fill_word (a := []) F s h
  rw [show (UInt64.ofNat clockAt).toNat + ([] : List UInt8).length = clockAt from rfl] at this
  exact congrArg UInt64.toNat (Option.some.inj (l.symm.trans this))

theorem run_rent (F : Flat g) (h : c.run I sysRent [.ofNat rentAt] g = some (r, g')) : wd g' rentAt = some c.rate ∧ wd g' (rentAt + 8) = some c.years := by
  obtain ⟨-, -, h⟩ := run_some h
  rw [does_rent] at h
  obtain ⟨h, s⟩ := write_fill h
  exact ⟨fill_word (a := []) F s h, fill_word (a := leB 8 c.rate) F s h⟩

theorem run_priced : Priced (c.run I) := fun g m x F h hx => by
  cases (run_rent F h).1.symm.trans hx; exact c.priced

/-! ## It answers -/

theorem heap_word {y : UInt64} (F : Flat g) (h : wd g (heap + 32760) = some y) {p n : Nat} (a : heap ≤ p) (b : p + n ≤ heap + 32768) : Readable g (.ofNat p) n :=
  below_readable F h (by decide) (by omega) (.inr ⟨a, by decide⟩)

theorem run_rents : Rents (c.run I) c.rate c.years := by
  refine ⟨c.known, fun {g} F ⟨y, hy⟩ => ?_⟩
  obtain ⟨g', h⟩ := write_goes (l := leB 8 c.rate ++ (leB 8 c.years ++ leB 8 50)) F (a := .ofNat rentAt)
    (by rw [List.length_append, List.length_append, leB_length, leB_length, leB_length]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
  have h := run_goes (I := I) F ((does_rent (c := c) (I := I) (g := g)).trans h)
  exact ⟨g', h, run_rent F h⟩

theorem run_serves : Serves (c.run I) where
  finds {g p P x l} F hy rp hp sl d := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨b, h⟩ := derived_finds d
    obtain ⟨m, h1⟩ := write_goes (l := dgB x) F (a := .ofNat pdaAt) (by rw [dgB_length]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
    have K := (write_ok F h1).1
    obtain ⟨g', h2⟩ := write_goes (l := [b]) K.flat (a := .ofNat bumpAt) (fun k hk => by rw [K.rd]; exact heap_word F hy (n := 1) (by decide) (by decide) k hk) (.inr (by decide))
    have h3 : (write (dgB x) (.ofNat pdaAt) g).bind (write [b] (.ofNat bumpAt)) = some g' := by rw [h1]; exact h2
    refine ⟨g', run_goes F ?_, (found_put F pda_apart h3).2.1⟩
    rw [does_find, Tell.read F sl.words, Option.bind_some, ite_eq_left rp, hp, h]
    exact h3
  hash {g out l} F _ sl r hi := by
    obtain ⟨g', h⟩ := write_goes (l := digestB (c.hash (l.flatMap fun y => bytesAt g y.1 y.2.toNat))) F (a := out) (by rw [digestB_length]; exact r) (.inr hi)
    exact ⟨g', run_goes F (by rw [does_keccak, Tell.read F sl.words]; exact h)⟩
  clock {g} F hy := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨g', h⟩ := write_goes (l := leB 8 c.slot ++ c.stamp) F (a := .ofNat clockAt) (by rw [List.length_append, leB_length, c.stamped]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
    exact ⟨g', run_goes F (by rw [does_clock]; exact h)⟩
  copy {g a b n} F hi ra rb o := by
    obtain ⟨g', h⟩ := write_goes (l := bytesAt g b n.toNat) F (a := a) (by rw [bytesAt_length]; exact ra) (hi.imp (fun e => by subst e; rfl) id)
    exact ⟨g', run_goes F (by rw [does_copy, ite_eq_left ⟨rb, o⟩]; exact h)⟩
  fill {g a x n} F r hi := by
    obtain ⟨g', h⟩ := write_goes (l := List.replicate n.toNat x.toUInt8) F (a := a) (by rw [List.length_replicate]; exact r) (.inr hi)
    exact ⟨g', run_goes F (by rw [does_set]; exact h)⟩

/-! ## The System program -/

section
variable {m : GuestMem} {ix M D n k signers : UInt64}

/-- What the invocation asks is what the words of the heap say, wherever they are. -/
theorem Asks.same {ix metas data : Nat} {n' len len' : UInt64} (A : Asks g (.ofNat ix) M D n len) (T : ToSystem g ix metas data n' len') : M = .ofNat metas ∧ D = .ofNat data ∧ n = n' ∧ len = len' :=
  ⟨T.metas _ (by rw [← ofNat_add]; exact A.metas), T.data _ (by rw [← ofNat_add]; exact A.data), T.count _ (by rw [← ofNat_add]; exact A.count), T.len _ (by rw [← ofNat_add]; exact A.len)⟩

theorem Refers.same {metas infos i a a' : Nat} {s : UInt64} (R : Refers g (.ofNat metas) i a') (N : Named g metas infos i a s) : a' = a := by
  have e := congrArg UInt64.toNat (N.key _ (by rw [← ofNat_add]; exact R.key))
  have := R.place; have := N.place
  have : aKey = 8 := rfl
  rwa [lit_toNat (by omega), lit_toNat (by omega), Nat.add_right_cancel_iff] at e

/-- A word put. -/
theorem word_put {v : UInt64} {p : Nat} (F : Flat g) (hp : p < 2 ^ 42) (h : write (leB 8 v) (.ofNat p) g = some g') : Keeps [(p, 8)] g g' ∧ wd g' p = some v := by
  have K := (write_ok F h).1
  obtain ⟨h, s⟩ := write_fill h
  rw [lit_toNat (by omega)] at K h s
  rw [leB_length] at K
  exact ⟨K, fill_word (a := []) (c := []) F (by rw [List.append_nil]; exact s) (by rw [List.append_nil]; exact h)⟩

/-- Two sums of lamports put, of accounts that have nothing in common. -/
theorem lamports_put {a b : Nat} {x y v : UInt64} (F : Flat g) (sa : a < 2 ^ 41) (sb : b < 2 ^ 41) (ap : Apart a b) (hx : wd g (a + aLamports) = some x) (hy : wd g (b + aLamports) = some y) (has : v.toNat ≤ x.toNat)
    (fits : y.toNat + v.toNat < 2 ^ 64) (h1 : write (leB 8 (x - v)) (.ofNat (a + aLamports)) g = some m) (h2 : write (leB 8 (y + v)) (.ofNat (b + aLamports)) m = some g') :
    Moved g g' a b v ∧ Keeps [(a + aLamports, 8), (b + aLamports, 8)] g g' := by
  have a3 : aLamports = 72 := rfl
  have a5 : aData = 88 := rfl
  obtain ⟨K1, w1⟩ := word_put F (by omega) h1
  obtain ⟨K2, w2⟩ := word_put K1.flat (by omega) h2
  refine ⟨⟨x, y, hx, hy, has, fits, ?_, w2⟩, (K1.mono (by simp)).trans (K2.mono (by simp))⟩
  rw [K2.wd K1.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; unfold Apart at ap; simp only; omega]
  exact w1

theorem madeBytes_length (o : Nat → UInt64) (lam sp : UInt64) : (madeBytes o lam sp).length = 48 + sp.toNat := by
  simp only [madeBytes, List.length_append, leB_length, List.length_replicate]; omega

/-- **An account made** has its owner, its lamports and its length, and zeros. -/
theorem made_put {o : Nat → UInt64} {lam sp : UInt64} {t : Nat} (F : Flat g) (st : t < 2 ^ 42) (h : write (madeBytes o lam sp) (.ofNat (t + aOwner)) g = some g') :
    Keeps [(t + aOwner, 48 + sp.toNat)] g g' ∧ Fresh g' t sp o ∧ wd g' (t + aLamports) = some lam := by
  have a1 : aOwner = 40 := rfl
  have a3 : aLamports = 72 := rfl
  have a4 : aLen = 80 := rfl
  have a5 : aData = 88 := rfl
  have K := (write_ok F h).1
  obtain ⟨h, s⟩ := write_fill h
  rw [lit_toNat (by omega)] at K h s
  rw [madeBytes_length] at K
  have at_ : ∀ (a : List UInt8) (v : UInt64) (c : List UInt8), madeBytes o lam sp = a ++ (leB 8 v ++ c) → wd g' (t + aOwner + a.length) = some v := fun a v c e => by
    rw [e] at h s; exact fill_word F s h
  have w0 := at_ [] (o 0) _ rfl
  have w1 := at_ (leB 8 (o 0)) (o 1) _ rfl
  have w2 := at_ (leB 8 (o 0) ++ leB 8 (o 1)) (o 2) _ (by rw [List.append_assoc]; rfl)
  have w3 := at_ (leB 8 (o 0) ++ leB 8 (o 1) ++ leB 8 (o 2)) (o 3) _ (by rw [List.append_assoc, List.append_assoc]; rfl)
  have w4 := at_ (leB 8 (o 0) ++ leB 8 (o 1) ++ leB 8 (o 2) ++ leB 8 (o 3)) lam _ (by simp only [List.append_assoc]; rfl)
  have w5 := at_ (leB 8 (o 0) ++ leB 8 (o 1) ++ leB 8 (o 2) ++ leB 8 (o 3) ++ leB 8 lam) sp _ (by simp only [List.append_assoc]; rfl)
  simp only [List.length_append, leB_length, List.length_nil] at w0 w1 w2 w3 w4 w5
  refine ⟨K, ⟨fun j hj => ?_, w5, fun i hi => ?_⟩, w4⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact w0
    · exact w1
    · exact w2
    · exact w3
  · have e : madeBytes o lam sp = (leB 8 (o 0) ++ leB 8 (o 1) ++ leB 8 (o 2) ++ leB 8 (o 3) ++ leB 8 lam ++ leB 8 sp) ++ (List.replicate sp.toNat 0 ++ []) := by
      simp only [List.append_assoc, List.append_nil]; rfl
    rw [e] at h s
    have z := fill_part F s h
    simp only [List.length_append, leB_length, List.length_replicate] at z
    have := congrArg (fun l : List UInt8 => l[i]?) z
    simp only [bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_replicate, hi, ite_true, Option.some.injEq] at this
    rw [ofNat_add] at this
    rwa [show t + aOwner + (8 + 8 + 8 + 8 + 8 + 8) + i = t + aData + i by omega] at this

theorem invoked {infos : UInt64} (h : c.run I sysInvoke [ix, infos, n, signers, k] g = some (r, g')) : Flat g ∧ Invokes c I g ix n signers k g' := by
  obtain ⟨-, F, h⟩ := run_some h
  rw [does_invoke] at h
  split at h
  · rename_i e; cases h; exact ⟨F, e.choose_spec⟩
  · cases h

theorem low_of (F : Flat g) {a : Nat} {x : UInt64} (pa : a < 2 ^ 42) (h : wd g (a + aLamports) = some x) : a < 2 ^ 35 := by
  have := rd_low F ((load_some F h).1 0 (by decide))
  have a3 : aLamports = 72 := rfl
  rw [ofNat_add, lit_toNat (by omega)] at this; omega

/-- **What the System program does** by it. -/
theorem run_system : SystemDoes (c.run I) where
  transfer {g g' ix infos metas data a b signers k v} F _ T na nb ap s2 sv h := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | transfer is two ra rb tag hv plain signs into apart hx hy has fits h1 h2 =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases ra.same na; cases rb.same nb
      cases sv _ (by rw [← ofNat_add]; exact hv)
      have pa := na.place; have pb := nb.place
      have la := low_of F pa.2 hx; have lb := low_of F pb.2 hy
      obtain ⟨mv, K⟩ := lamports_put F (by omega) (by omega) ap hx hy has fits h1 h2
      exact ⟨mv, K.mono (by simp)⟩
    | create is => exact absurd (is.same T).2.2.2 (by decide)
    | createFree is => exact absurd (is.same T).2.2.2 (by decide)
    | assign is => exact absurd (is.same T).2.2.2 (by decide)
  create {g g' ix infos metas data t p signers k v sp o} F _ T nt np ap s13 sv ssp so h := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | @create _ _ _ _ _ _ o' _ _ m _ is two rt rp tag hv hs ho small free known plain signs apart hx hy has fits h1 h2 =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases rt.same nt; cases rp.same np
      cases sv _ (by rw [← ofNat_add]; exact hv)
      cases ssp _ (by rw [← ofNat_add]; exact hs)
      have eo : ∀ j, j < 4 → o' j = o j := fun j hj => so j hj _ (by rw [← ofNat_add]; exact ho j hj)
      have a1 : aOwner = 40 := rfl
      have a3 : aLamports = 72 := rfl
      have a5 : aData = 88 := rfl
      have lp := low_of F np.place.2 hx; have lt := low_of F nt.place.2 hy
      obtain ⟨K1, w1⟩ := word_put F (by omega) h1
      obtain ⟨K2, fr, w2⟩ := made_put K1.flat (by omega) h2
      refine ⟨⟨_, _, hx, hy, has, fits, ?_, w2⟩, ⟨fun j hj => (fr.owner j hj).trans (congrArg some (eo j hj)), fr.len, fr.zero⟩, (K1.mono (by simp)).trans (K2.mono (by simp))⟩
      rw [K2.wd K1.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; simp only; omega]
      exact w1
    | transfer is => exact absurd (is.same T).2.2.2 (by decide)
    | createFree is => exact absurd (is.same T).2.2.1 (by decide)
    | assign is => exact absurd (is.same T).2.2.2 (by decide)
  createFree {g g' ix infos metas data t signers k v sp o} F _ T nt s13 sv ssp so h := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | @createFree _ _ _ _ o' _ _ is one rt tag hv hs ho small free known hy h1 =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases rt.same nt
      cases ssp _ (by rw [← ofNat_add]; exact hs)
      have eo : ∀ j, j < 4 → o' j = o j := fun j hj => so j hj _ (by rw [← ofNat_add]; exact ho j hj)
      have lt := low_of F nt.place.2 hy
      obtain ⟨K, fr, w⟩ := made_put F (by omega) h1
      exact ⟨⟨_, hy, w⟩, ⟨fun j hj => (fr.owner j hj).trans (congrArg some (eo j hj)), fr.len, fr.zero⟩, K.mono (by simp)⟩
    | transfer is => exact absurd (is.same T).2.2.1 (by decide)
    | create is => exact absurd (is.same T).2.2.1 (by decide)
    | assign is => exact absurd (is.same T).2.2.2 (by decide)
  assign {g g' ix infos metas data a signers k} F _ T na s1 h := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | assign is one ra tag ho free signs h1 =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases ra.same na
      have a1 : aOwner = 40 := rfl
      have a4 : aLen = 80 := rfl
      have pa := na.place
      have K := (write_ok F h1).1
      rw [lit_toNat (by omega)] at K
      simp only [List.length_append, leB_length] at K
      refine ⟨K.wd F (by omega) fun w hw => ?_, K.widen fun w hw => ?_⟩
      · cases List.mem_singleton.1 hw; simp only; omega
      · cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only; omega⟩
    | transfer is => exact absurd (is.same T).2.2.1 (by decide)
    | create is => exact absurd (is.same T).2.2.1 (by decide)
    | createFree is => exact absurd (is.same T).2.2.2 (by decide)
  -- It answers the System program's callers alone, and a token program's address is not of zeros.
  token {g g' ix infos metas data n signers k t key a L w} F _ hk T _ _ _ _ _ _ h := by
    obtain ⟨s, t1, t2⟩ := T
    have no : ∀ {M D N len : UInt64}, Asks g (.ofNat ix) M D N len → False := fun is => by
      obtain ⟨s', a1, a2⟩ := is.program
      cases t1 s' a1
      have e := t2 0 (by decide) 0 (by rw [← ofNat_add]; exact a2 0 (by decide))
      simp only [Crossing.tokenKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact absurd e (by decide)
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | transfer is => exact (no is).elim
    | create is => exact (no is).elim
    | createFree is => exact (no is).elim
    | assign is => exact (no is).elim

/-! ## It does it for who asks well -/

/-- A word of the heap that is said to be something is there. -/
theorem said {y : UInt64} (F : Flat g) (hy : wd g (heap + 32760) = some y) {w : MemWidth} {p : Nat} {v : UInt64} (h : Says g w p v) (a : heap ≤ p) (b : p + size w ≤ heap + 32768) : g.load w (.ofNat p) = some v := by
  have l := load_word F (w := w) (heap_word F hy a b)
  rw [l, h _ l]

theorem asks_there {y : UInt64} (F : Flat g) (hy : wd g (heap + 32760) = some y) (id_ : wd g ixAt = some (.ofNat systemId)) {n len : UInt64} (T : ToSystem g ixAt metasAt ixData n len) :
    Asks g (.ofNat ixAt) (.ofNat metasAt) (.ofNat ixData) n len := by
  obtain ⟨s, s1, s2⟩ := T.program
  have e : UInt64.ofNat systemId = .ofNat s := s1 _ id_
  refine ⟨⟨_, id_, fun j hj => ?_⟩, said F hy T.metas (by decide) (by decide), said F hy T.count (by decide) (by decide), said F hy T.data (by decide) (by decide), said F hy T.len (by decide) (by decide)⟩
  refine (congrArg _ (ofNat_add _ _)).trans (said F hy (w := .b8) (v := 0) (fun x hx => s2 j hj x ?_) (by have : systemId = heap + 1120 := rfl; omega) (by have : systemId = heap + 1120 := rfl; simp only [size]; omega))
  rw [← ofNat_add, ← e, ofNat_add]; exact hx

theorem refers {y : UInt64} (F : Flat g) (hy : wd g (heap + 32760) = some y) {i a : Nat} {s : UInt64} (hi : i < 2) (N : Named g metasAt infosAt i a s) : Refers g (.ofNat metasAt) i a :=
  ⟨N.place, (congrArg _ (ofNat_add _ _)).trans (said F hy N.key (by have : metasAt = heap + 552 := rfl; omega) (by have : metasAt = heap + 552 := rfl; simp only [size]; omega))⟩

/-- The seeds that found an address, with the bump that was found, sign for it. -/
theorem signed_by {t : Nat} (h : SignedBy (c.run I) I g t) : Signs c I g (.ofNat signersAt) 1 t := by
  obtain ⟨u, u', q, l, l', e1, sl, h1, h2, h3, h4, sl', h5⟩ := h
  obtain ⟨F, x, b, h6, h7⟩ := finds_is sl.words h1
  obtain ⟨-, h8, h9⟩ := found_put F pda_apart h7
  refine .inr ⟨rfl, .ofNat slices, l', h3, (congrArg _ (ofNat_add signersAt 8)).trans h4, sl'.words, ?_⟩
  rw [h5, h9, ← h2, h8, ← e1]
  exact c.find_derives h6

theorem does_goes {infos : UInt64} (F : Flat g) (h : Invokes c I g ix n signers k g') : ∃ g', c.run I sysInvoke [ix, infos, n, signers, k] g = some (0, g') := by
  have e : ∃ g', Invokes c I g ix n signers k g' := ⟨_, h⟩
  exact ⟨e.choose, run_goes F (by rw [does_invoke, dite_eq_left e])⟩

/-- The words of the header at `a` can be written, where one can be read. -/
theorem put_goes {a : Nat} {x v : UInt64} (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 42) (hx : wd g (a + aLamports) = some x) : ∃ g', write (leB 8 v) (.ofNat (a + aLamports)) g = some g' :=
  write_goes F (by rw [leB_length]; exact (load_some F hx).1) (.inr (by
    have a3 : aLamports = 72 := rfl
    have i0 : input = 17179869184 := rfl
    rw [lit_toNat (by omega)]; omega))

theorem made_goes {t : Nat} {o : Nat → UInt64} {lam sp : UInt64} (F : Flat g) (ht : input ≤ t ∧ t < 2 ^ 42) (r : Readable g (.ofNat t) (aData + sp.toNat)) : ∃ g', write (madeBytes o lam sp) (.ofNat (t + aOwner)) g = some g' := by
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have i0 : input = 17179869184 := rfl
  refine write_goes F (fun i hi => ?_) (.inr (by rw [lit_toNat (by omega)]; omega))
  rw [madeBytes_length] at hi
  have := r (aOwner + i) (by omega)
  rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this

theorem run_pays : Pays (c.run I) I where
  transfer {g a b v x y} F hy _ id_ T na nb ap s2 sv pa sa wb _ hx hl has fits := by
    obtain ⟨z, hy⟩ := hy
    obtain ⟨m, h1⟩ := put_goes (v := x - v) F na.place hx
    have K1 := word_put F (by have := low_of F na.place.2 hx; have : aLamports = 72 := rfl; omega) h1
    obtain ⟨g', h2⟩ := put_goes (v := y + v) K1.1.flat nb.place (K1.1.there F ⟨_, hl⟩).choose_spec
    exact does_goes F (.transfer (asks_there F hy id_ T) rfl (refers F hy (by decide) na) (refers F hy (by decide) nb) (said F hy s2 (by decide) (by decide))
      ((congrArg _ (ofNat_add ixData 4)).trans (said F hy sv (by decide) (by decide))) pa (.inl sa) wb ap hx hl has fits h1 h2)
  create {g t p v sp x y o} F hy _ id_ T nt np ap s13 sv ssp so small pt sg r pp sp_ hx hl has fits := by
    obtain ⟨z, hy⟩ := hy
    obtain ⟨m, h1⟩ := put_goes (v := x - v) F np.place hx
    have K1 := word_put F (by have := low_of F np.place.2 hx; have : aLamports = 72 := rfl; omega) h1
    obtain ⟨g', h2⟩ := made_goes (o := o) (lam := y + v) K1.1.flat nt.place (by unfold Readable; rw [K1.1.rd]; exact r)
    exact does_goes F (.create (asks_there F hy id_ T) rfl (refers F hy (by decide) nt) (refers F hy (by decide) np) (said F hy s13 (by decide) (by decide))
      ((congrArg _ (ofNat_add ixData 4)).trans (said F hy sv (by decide) (by decide))) ((congrArg _ (ofNat_add ixData 12)).trans (said F hy ssp (by decide) (by decide)))
      (fun j hj => (congrArg _ (ofNat_add _ _)).trans (said F hy (so j hj) (by have : ixData = heap + 848 := rfl; omega) (by have : ixData = heap + 848 := rfl; simp only [size]; omega)))
      small pt (signed_by sg) pp (.inl sp_) ap hx hl has fits h1 h2)
  createFree {g t sp o} F hy _ id_ T nt s13 sv ssp so small pt sg r := by
    obtain ⟨z, hy⟩ := hy
    have a3 : aLamports = 72 := rfl
    have a5 : aData = 88 := rfl
    have hl : wd g (t + aLamports) = some (wordOf (memOf g).byte (.ofNat (t + aLamports)) .b8) := load_word F fun i hi => by
      have := r (aLamports + i) (by simp only [size] at hi; omega)
      rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
    obtain ⟨g', h⟩ := made_goes (o := o) (lam := wordOf (memOf g).byte (.ofNat (t + aLamports)) .b8) F nt.place r
    exact does_goes F (.createFree (asks_there F hy id_ T) rfl (refers F hy (by decide) nt) (said F hy s13 (by decide) (by decide))
      ((congrArg _ (ofNat_add ixData 4)).trans (said F hy sv (by decide) (by decide))) ((congrArg _ (ofNat_add ixData 12)).trans (said F hy ssp (by decide) (by decide)))
      (fun j hj => (congrArg _ (ofNat_add _ _)).trans (said F hy (so j hj) (by have : ixData = heap + 848 := rfl; omega) (by have : ixData = heap + 848 := rfl; simp only [size]; omega)))
      small pt (signed_by sg) hl h)
end
end

/-- **One runtime does all that the theorems ask of it**, and a handler of the machine answers as it does, whatever its functions cost. -/
theorem one_runtime (c : Chain) (I : Dg) (cost : UInt32 → VmState → Int64) : Answers (handlerOf (c.run I) cost) (c.run I) ∧ Tidy' (c.run I) ∧ SystemDoes (c.run I) ∧ Hashes (c.run I) c.hash ∧ Serves (c.run I) ∧
    Pays (c.run I) I ∧ Rents (c.run I) c.rate c.years ∧ Priced (c.run I) ∧ ∀ t, Clock (c.run I) t → t = c.slot.toNat :=
  ⟨answers_handlerOf _ _, run_tidy, run_system, run_hashes, run_serves, run_pays, run_rents, run_priced, fun _ h => run_tells h⟩

#assert_std_axioms run_fixed_writes one_runtime

end SolanaLift.Vault
