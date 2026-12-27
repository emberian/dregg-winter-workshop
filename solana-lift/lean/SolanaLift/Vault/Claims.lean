-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Alone

/-!
# An exit that is claimed, and what that writes

`claim_acts`: a claim that goes through is the model's (`Moves.claim`, by `Acts.rest`): an exit of a settled batch is paid out of the vault to whom it names, once.

* `Exit.bytes`, `leaves`, `climb`: what is hashed for an exit, the tree over a batch's exits, and the root of a path. `exit_shown`: an exit shown under the root of a batch is the batch's of that number, or two
  different things that were hashed have one digest (`Collides`: the lists of what was hashed are written out).
* `claim_looks`: what has been asked when the handler comes to the exit's bit. `exitRoot_ok` is the function that hashes the path, `derived_ok` what an address of seeds is.
* `bit_ok`: the bit, whose byte is at a place that the exit's number says. The run on symbols begins again after it (`noted_holds`, `ran_on`).
* `IsBatch`: an account is the record of a batch, whose exits the port has.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing

set_option autoImplicit false

/-! ## Words and their bytes -/

/-- The low `n` bytes of a word, least first. -/
def leB (n : Nat) (v : UInt64) : List UInt8 := (List.range n).map fun i => (v >>> .ofNat (8 * i)).toUInt8

theorem or_shift {x y n : Nat} (h : x < 2 ^ n) : x ||| y <<< n = x + y * 2 ^ n := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]

theorem half_nat (a b c d : UInt8) : (a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24).toNat = a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have s : ∀ (x : UInt8) (n : UInt32), n.toNat ≤ 24 → (x.toUInt32 <<< n).toNat = x.toNat <<< n.toNat := fun x n h => by
    have := x.toNat_lt
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (show n.toNat < 32 by omega), Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    calc x.toNat * 2 ^ n.toNat < 2 ^ 8 * 2 ^ n.toNat := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ ≤ 2 ^ 8 * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, s _ _ (by decide), s _ _ (by decide), s _ _ (by decide), UInt8.toNat_toUInt32]
  rw [show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl, show (24 : UInt32).toNat = 24 from rfl]
  rw [or_shift (x := a.toNat) (by omega), or_shift (x := a.toNat + _) (by omega), or_shift (by omega)]

theorem word_nat (b : UInt64 → UInt8) (a : UInt64) : (wordOf b a .b8).toNat = (b a).toNat + (b (a + 1)).toNat * 2 ^ 8 + (b (a + 2)).toNat * 2 ^ 16 + (b (a + 3)).toNat * 2 ^ 24 +
    (b (a + 4)).toNat * 2 ^ 32 + (b (a + 5)).toNat * 2 ^ 40 + (b (a + 6)).toNat * 2 ^ 48 + (b (a + 7)).toNat * 2 ^ 56 := by
  have := (b a).toNat_lt; have := (b (a + 1)).toNat_lt; have := (b (a + 2)).toNat_lt; have := (b (a + 3)).toNat_lt
  have := (b (a + 4)).toNat_lt; have := (b (a + 5)).toNat_lt; have := (b (a + 6)).toNat_lt; have := (b (a + 7)).toNat_lt
  simp only [wordOf]
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, half_nat, half_nat, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem word_byte (b : UInt64 → UInt8) (a : UInt64) {k : Nat} (hk : k < 8) : (wordOf b a .b8 >>> .ofNat (8 * k)).toUInt8 = b (a + .ofNat k) := by
  apply UInt8.toNat_inj.mp
  have := (b a).toNat_lt; have := (b (a + 1)).toNat_lt; have := (b (a + 2)).toNat_lt; have := (b (a + 3)).toNat_lt
  have := (b (a + 4)).toNat_lt; have := (b (a + 5)).toNat_lt; have := (b (a + 6)).toNat_lt; have := (b (a + 7)).toNat_lt
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftRight_eq_div_pow, word_nat]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show a + UInt64.ofNat 0 = a by simp]; omega
  · rw [show a + UInt64.ofNat 1 = a + 1 from rfl]; omega
  · rw [show a + UInt64.ofNat 2 = a + 2 from rfl]; omega
  · rw [show a + UInt64.ofNat 3 = a + 3 from rfl]; omega
  · rw [show a + UInt64.ofNat 4 = a + 4 from rfl]; omega
  · rw [show a + UInt64.ofNat 5 = a + 5 from rfl]; omega
  · rw [show a + UInt64.ofNat 6 = a + 6 from rfl]; omega
  · rw [show a + UInt64.ofNat 7 = a + 7 from rfl]; omega

theorem wordOf_low (b : UInt64 → UInt8) (a : UInt64) {k : Nat} (hk : k < 4) : (wordOf b a .b4 >>> .ofNat (8 * k)).toUInt8 = b (a + .ofNat k) := by
  apply UInt8.toNat_inj.mp
  have := (b a).toNat_lt; have := (b (a + 1)).toNat_lt; have := (b (a + 2)).toNat_lt; have := (b (a + 3)).toNat_lt
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftRight_eq_div_pow]
  simp only [wordOf]
  rw [UInt32.toNat_toUInt64, half_nat]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [show a + UInt64.ofNat 0 = a by simp]; omega
  · rw [show a + UInt64.ofNat 1 = a + 1 from rfl]; omega
  · rw [show a + UInt64.ofNat 2 = a + 2 from rfl]; omega
  · rw [show a + UInt64.ofNat 3 = a + 3 from rfl]; omega

theorem leB_inj {a b : UInt64} (h : leB 8 a = leB 8 b) : a = b := by
  have e : ∀ v : UInt64, v = wordOf (fun x => (v >>> (8 * x)).toUInt8) 0 .b8 := fun v => by
    apply UInt64.toNat_inj.mp
    have := v.toNat_lt
    rw [word_nat]
    have s : ∀ k : UInt64, k.toNat < 8 → (v >>> (8 * k)).toUInt8.toNat = v.toNat / 2 ^ (8 * k.toNat) % 256 := fun k hk => by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (show 8 * k.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * k.toNat < 64 by omega), Nat.shiftRight_eq_div_pow]
    simp only [UInt64.zero_add]
    rw [s 0 (by decide), s 1 (by decide), s 2 (by decide), s 3 (by decide), s 4 (by decide), s 5 (by decide), s 6 (by decide), s 7 (by decide)]
    simp only [show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl, show (3 : UInt64).toNat = 3 from rfl,
      show (4 : UInt64).toNat = 4 from rfl, show (5 : UInt64).toNat = 5 from rfl, show (6 : UInt64).toNat = 6 from rfl, show (7 : UInt64).toNat = 7 from rfl]
    omega
  rw [e a, e b]
  refine wordOf_congr fun k hk => ?_
  have := congrArg (·[k]?) h
  have hk : k < 8 := hk
  simp only [leB, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at this
  rw [UInt64.zero_add]
  have q : (8 : UInt64) * UInt64.ofNat k = .ofNat (8 * k) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl]; omega
  rw [q]; exact this

/-- The four words at an address, whether or not a program may read there. -/
def wAt (g : GuestMem) (a : UInt64) : UInt64 := wordOf (memOf g).byte a .b8
def dgOf (g : GuestMem) (a : UInt64) : Dg := dg4 fun i => wAt g (a + .ofNat (8 * i))

/-- The 32 bytes of a digest. -/
def dgB (x : Dg) : List UInt8 := leB 8 ⟨x.a⟩ ++ leB 8 ⟨x.b⟩ ++ leB 8 ⟨x.c⟩ ++ leB 8 ⟨x.d⟩

theorem leB_length (n : Nat) (v : UInt64) : (leB n v).length = n := by simp [leB]
theorem dgB_length (x : Dg) : (dgB x).length = 32 := by simp [dgB, leB_length]

theorem dgB_inj {x y : Dg} (h : dgB x = dgB y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [dgB] at h
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [leB_length])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [leB_length])
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [leB_length])
  have := leB_inj h1; have := leB_inj h2; have := leB_inj h3; have := leB_inj h4
  simp_all

theorem bytes_add (g : GuestMem) (a : UInt64) (n m : Nat) : bytesAt g a (n + m) = bytesAt g a n ++ bytesAt g (a + .ofNat n) m := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, UInt64.add_assoc, ofNat_add]

theorem bytes_word (g : GuestMem) (a : UInt64) : bytesAt g a 8 = leB 8 (wAt g a) :=
  List.map_congr_left fun _ hi => (word_byte _ _ (List.mem_range.1 hi)).symm

theorem bytes_low (g : GuestMem) (a : UInt64) : bytesAt g a 4 = leB 4 (wordOf (memOf g).byte a .b4) :=
  List.map_congr_left fun _ hi => (wordOf_low _ _ (List.mem_range.1 hi)).symm

theorem bytes_dg (g : GuestMem) (a : UInt64) : bytesAt g a 32 = dgB (dgOf g a) := by
  rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, bytes_add, bytes_add, bytes_add, bytes_word, bytes_word, bytes_word, bytes_word]
  show _ = leB 8 (wAt g (a + .ofNat 0)) ++ _ ++ _ ++ _
  rw [show a + UInt64.ofNat 0 = a by simp]; rfl

theorem wAt_load {g : GuestMem} (F : Flat g) {a v : UInt64} (h : g.load .b8 a = some v) : wAt g a = v := (load_some F h).2.symm

theorem dgOf_load {g : GuestMem} (F : Flat g) {a : UInt64} {x : Nat → UInt64} (h : ∀ i, i < 4 → g.load .b8 (a + .ofNat (8 * i)) = some (x i)) : dgOf g a = dg4 x :=
  Life.dg4_congr fun i hi => wAt_load F (h i hi)

theorem add_small {B : UInt64} {k : Nat} (h : B.toNat + k < 2 ^ 64) : (B + .ofNat k).toNat = B.toNat + k := by
  rw [UInt64.toNat_add, lit_toNat (by have := B.toNat_lt; omega), Nat.mod_eq_of_lt h]

theorem Keeps.bytes {W : List (Nat × Nat)} {g m : GuestMem} (K : Keeps W g m) {a : UInt64} {n : Nat} (o : Off W a.toNat n) (hn : a.toNat + n ≤ 2 ^ 64) : bytesAt m a n = bytesAt g a n :=
  List.map_congr_left fun i hi => K.byte _ fun ⟨w, hw, a1, a2⟩ => by
    have hi := List.mem_range.1 hi
    have := o w hw
    rw [add_small (by omega)] at a1 a2; omega

theorem Keeps.dg {W : List (Nat × Nat)} {g m : GuestMem} (K : Keeps W g m) {a : UInt64} (o : Off W a.toNat 32) (hn : a.toNat + 32 ≤ 2 ^ 64) : dgOf m a = dgOf g a := by
  have := K.bytes o hn; rw [bytes_dg, bytes_dg] at this; exact dgB_inj this

/-! ## The tree of a batch's exits -/

/-- A hash as a digest. -/
def K4 (K : List UInt8 → Nat → UInt64) (b : List UInt8) : Dg := dg4 (K b)
def tagB (s : String) : List UInt8 := leB 8 (word s)
/-- A node over two. -/
def nodeH (K : List UInt8 → Nat → UInt64) : Comp := fun a b => K4 K (tagB "SSQENOD1" ++ dgB a ++ dgB b)

/-- An exit of a batch: to whom, lamports, its kind, and the digest of what comes along. -/
structure Exit where
  to : Dg
  n : UInt64
  kind : UInt64
  what : Dg
  deriving DecidableEq

/-- What is hashed for the exit number `i` of the batch `seq` of a vault. -/
def Exit.bytes (e : Exit) (vault : Dg) (seq i : UInt64) : List UInt8 :=
  tagB "SSQEXIT2" ++ dgB vault ++ leB 8 seq ++ leB 4 i ++ dgB e.to ++ leB 8 e.n ++ leB 8 e.kind ++ dgB e.what

theorem Exit.bytes_inj {e f : Exit} {v w : Dg} {s t i j : UInt64} (h : e.bytes v s i = f.bytes w t j) : e = f := by
  simp only [Exit.bytes] at h
  obtain ⟨h, h8⟩ := List.append_inj' h (by simp [dgB_length])
  obtain ⟨h, h7⟩ := List.append_inj' h (by simp [leB_length])
  obtain ⟨h, h6⟩ := List.append_inj' h (by simp [leB_length])
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [dgB_length])
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨a', b', c', d'⟩ := f
  rw [show a = a' from dgB_inj h5, show b = b' from leB_inj h6, show c = c' from leB_inj h7, show d = d' from dgB_inj h8]

/-- The leaves of the tree: a place where no exit is has the zero digest. -/
def leaves (K : List UInt8 → Nat → UInt64) (vault : Dg) (seq : UInt64) (es : List Exit) : Nat → Dg := fun i =>
  match es[i]? with | some e => K4 K (e.bytes vault seq (.ofNat i)) | none => Dg.zero

/-- From a leaf up along its siblings. -/
def climb (H : Comp) : List Dg → Nat → Dg → Dg
  | [], _, v => v
  | s :: l, i, v => climb H l (i / 2) (if i % 2 = 1 then H s v else H v s)

/-- The blocks that this hashes, and those of a tree. -/
def climbed (H : Comp) : List Dg → Nat → Dg → List (Dg × Dg)
  | [], _, _ => []
  | s :: l, i, v => (if i % 2 = 1 then (s, v) else (v, s)) :: climbed H l (i / 2) (if i % 2 = 1 then H s v else H v s)

def treeBlocks (H : Comp) : Nat → (Nat → Dg) → List (Dg × Dg)
  | 0, _ => []
  | n + 1, f => (List.range (2 ^ n)).map (fun i => (f (2 * i), f (2 * i + 1))) ++ treeBlocks H n (up H f)

theorem climb_path {H : Comp} {Q : Asked} : ∀ (l : List Dg) (i : Nat) (v : Dg), i < 2 ^ l.length → (∀ b ∈ climbed H l i v, Q b.1 b.2) → Path H Q l i v (climb H l i v)
  | [], i, v, h, _ => ⟨by simpa using h, rfl⟩
  | s :: l, i, v, h, q => by
    have r := climb_path l (i / 2) (if i % 2 = 1 then H s v else H v s) (by rw [List.length_cons, Nat.pow_succ] at h; omega) fun b hb => q b (List.mem_cons_of_mem _ hb)
    have q0 := q _ List.mem_cons_self
    unfold Path climb
    by_cases c : i % 2 = 1
    · simp only [c, ite_true] at q0 r ⊢; exact ⟨q0, r⟩
    · simp only [c, ite_false] at q0 r ⊢; exact ⟨q0, r⟩

theorem tree_in {H : Comp} {Q : Asked} : ∀ (n : Nat) (f : Nat → Dg), (∀ b ∈ treeBlocks H n f, Q b.1 b.2) → TreeIn H Q n f
  | 0, _, _ => trivial
  | n + 1, _, q => ⟨fun i hi => q _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)), tree_in n _ fun b hb => q b (List.mem_append_right _ hb)⟩

/-- **Two different things that were hashed have one digest, or one has the zero digest**: among the nodes and leaves of the batch's tree, and those from the exit `e` shown at `i` along `sibs`. -/
def Collides (K : List UInt8 → Nat → UInt64) (vault : Dg) (seq : UInt64) (es : List Exit) (sibs : List Dg) (i : Nat) (e : Exit) : Prop :=
  Broken (nodeH K) (fun a b => (a, b) ∈ treeBlocks (nodeH K) 8 (leaves K vault seq es) ++ climbed (nodeH K) sibs i (K4 K (e.bytes vault seq (.ofNat i)))) ∨
  ((∃ (j : Nat) (f : Exit), es[j]? = some f ∧ f.bytes vault seq (.ofNat j) ≠ e.bytes vault seq (.ofNat i) ∧ K4 K (f.bytes vault seq (.ofNat j)) = K4 K (e.bytes vault seq (.ofNat i))) ∨
    K4 K (e.bytes vault seq (.ofNat i)) = Dg.zero)

/-- **An exit shown under the root of a batch is the batch's exit of that number.** -/
theorem exit_shown {K : List UInt8 → Nat → UInt64} {vault : Dg} {seq : UInt64} {es : List Exit} {sibs : List Dg} {i : Nat} {e : Exit} (hs : sibs.length = 8) (hi : i < 256)
    (h : climb (nodeH K) sibs i (K4 K (e.bytes vault seq (.ofNat i))) = treeRoot (nodeH K) 8 (leaves K vault seq es)) : Collides K vault seq es sibs i e ∨ es[i]? = some e := by
  by_cases nb : Broken (nodeH K) (fun a b => (a, b) ∈ treeBlocks (nodeH K) 8 (leaves K vault seq es) ++ climbed (nodeH K) sibs i (K4 K (e.bytes vault seq (.ofNat i))))
  · exact .inl (.inl nb)
  have p := climb_path (H := nodeH K) (Q := fun a b => (a, b) ∈ treeBlocks (nodeH K) 8 (leaves K vault seq es) ++ climbed (nodeH K) sibs i (K4 K (e.bytes vault seq (.ofNat i))))
    sibs i (K4 K (e.bytes vault seq (.ofNat i))) (by rw [hs]; exact hi) fun b hb => List.mem_append_right _ hb
  have t := tree_in (H := nodeH K) (Q := fun a b => (a, b) ∈ treeBlocks (nodeH K) 8 (leaves K vault seq es) ++ climbed (nodeH K) sibs i (K4 K (e.bytes vault seq (.ofNat i))))
    8 (leaves K vault seq es) fun b hb => List.mem_append_left _ hb
  have o := (path_opens nb (l := sibs) (by rw [hs]; exact t) p p (by rw [hs]; exact h)).2.1
  unfold leaves at o
  split at o
  · rename_i f hf
    by_cases q : f.bytes vault seq (.ofNat i) = e.bytes vault seq (.ofNat i)
    · rw [Exit.bytes_inj q] at hf; exact .inr hf
    · exact .inl (.inr (.inl ⟨i, f, hf, q, o.symm⟩))
  · exact .inl (.inr (.inr o))
/-! ## The root that a claim shows -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {fs : List Stm} {n d : Nat}

theorem Keeps.one {W : List (Nat × Nat)} {g m : GuestMem} {p k : Nat} (x : Keeps [(p, k)] g m) (s : ∃ v ∈ W, v.1 ≤ p ∧ p + k ≤ v.1 + v.2) : Keeps W g m :=
  x.widen fun w hw => by cases List.mem_singleton.1 hw; exact s

/-- Where the root of a claim's path is computed. -/
def rootW : List (Nat × Nat) := [(slices, 192), (nameAt 1, 8), (xNode, 32)]

/-- The sibling at level `l` of the path. -/
def sibOf (g : GuestMem) (D : UInt64) (l : Nat) : Dg := dgOf g (D + .ofNat (cPath + 32 * l))

/-- A call of the hash on slices that are laid out. -/
theorem keccak_ok (T : Tidy S) (H : Hashes S K) {g g' : GuestMem} (F : Flat g) {out : Nat} (ho : out < 2 ^ 60) {l : List (UInt64 × UInt64)}
    (h1 : ∀ (i : Nat) (x : UInt64 × UInt64), l[i]? = some x → g.load .b8 (.ofNat slices + .ofNat (16 * i)) = some x.1 ∧ g.load .b8 (.ofNat slices + .ofNat (16 * i + 8)) = some x.2)
    {k : Nat} (hk : k = l.length) (h : (Stm.sys sysKeccak [lit slices, lit k, lit out]).eval S fs (n + 1) d g = .ok g') :
    dgOf g' (.ofNat out) = K4 K (l.flatMap fun x => bytesAt g x.1 x.2.toNat) ∧ Keeps [(out, 32)] g g' := by
  subst hk
  have h := Res.of_ok h
  simp only [vals, E.val, lit, Option.bind_some, Option.map_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r, u⟩, hs, h⟩ := h
  dsimp only at h
  split at h
  · cases h
    have k := T sysKeccak _ [(2, 32)] g r g' F rfl hs
    have k : Keeps [(out, 32)] g g' := by
      have e : (UInt64.ofNat out).toNat = out := lit_toNat (by omega)
      simpa [e] using k
    exact ⟨dgOf_load k.flat fun i hi => H g g' _ _ r l F h1 hs i hi, k⟩
  · cases h

theorem at_keeps {W : List (Nat × Nat)} {g m : GuestMem} (K : Keeps W g m) (F : Flat g) {p : Nat} (hp : p < 2 ^ 64) (o : Off W p 8) {x : UInt64} (h : wd g p = some x) : (at_ p).val m = some x := by
  rw [at_val, K.wd F hp o, h]

/-- What the path of a claim is computed from. -/
structure Shows (g : GuestMem) (V D T : UInt64) : Prop where
  vault : wd g xVault = some V
  data : wd g dataAt = some D
  to : wd g xTo = some T
  farV : input ≤ V.toNat ∧ V.toNat < 2 ^ 42
  farD : input ≤ D.toNat ∧ D.toNat < 2 ^ 42
  offT : Off rootW T.toNat 32
  smallT : T.toNat < 2 ^ 42

theorem far_off {A : UInt64} (h : input ≤ A.toNat ∧ A.toNat < 2 ^ 42) (o k : Nat) (ho : o < 2 ^ 20) : Off rootW (A + .ofNat o).toNat k := by
  rw [add_small (by omega)]
  have i0 : input = 17179869184 := rfl
  intro w hw
  have : ∀ w ∈ rootW, w.1 + w.2 ≤ input := by decide
  have := this w hw
  omega

/-- One level up. -/
theorem node_ok (T : Tidy S) (H : Hashes S K) {g m m' : GuestMem} (F : Flat g) {V D To : UInt64} (Z : Shows g V D To) (Km : Keeps rootW g m) (nm : wd m (nameAt 1) = some (word "SSQENOD1"))
    {ix : UInt64} (hix : g.load .b4 (D + .ofNat cIndex) = some ix) {l : Nat} (hl : l < 8)
    (h : (Stm.all [
      slicesOf [(lit (nameAt 1), 8), (lit xNode, 32), (ixd + lit (cPath + 32 * l), 32)],
      .unless (Test.mk .ne (.bin .and (.bin .rsh (w4 ixd cIndex) (lit l)) 1) 0).not <| slicesOf [(lit (nameAt 1), 8), (ixd + lit (cPath + 32 * l), 32), (lit xNode, 32)],
      .sys sysKeccak [lit slices, 3, lit xNode]]).eval S fs (n + 1) d m = .ok m') :
    Keeps rootW g m' ∧ wd m' (nameAt 1) = some (word "SSQENOD1") ∧
      dgOf m' (.ofNat xNode) = if ix.toNat / 2 ^ l % 2 = 1 then nodeH K (sibOf g D l) (dgOf m (.ofNat xNode)) else nodeH K (dgOf m (.ofNat xNode)) (sibOf g D l) := by
  have cn : nameAt 1 = 12884903648 := rfl
  have cx : xNode = 12884904416 := rfl
  have cs : slices = 12884902192 := rfl
  have cd : dataAt = 12884901896 := rfl
  obtain ⟨u, h1, h⟩ := all_ok h
  obtain ⟨v, h2, h3⟩ := all_ok h
  have wide : ∀ {a b : GuestMem}, Keeps [(slices, 192)] a b → Keeps rootW a b := fun k => k.mono fun w hw => by cases List.mem_singleton.1 hw; exact List.mem_cons_self
  have dat : ∀ x : GuestMem, Keeps [(slices, 192)] m x → (ixd + lit (cPath + 32 * l)).val x = some (D + .ofNat (cPath + 32 * l)) := fun x k => by
    show ((at_ dataAt).val x).bind (fun a => some (a + _)) = _
    rw [at_keeps (Km.trans (wide k)) F (by omega) (by decide) Z.data]; rfl
  have L3 : ∀ {a b c : E × E} {A B C : UInt64 × UInt64}, (∀ x, Keeps [(slices, 192)] m x → (a.1.val x = some A.1 ∧ a.2.val x = some A.2) ∧ (b.1.val x = some B.1 ∧ b.2.val x = some B.2) ∧ (c.1.val x = some C.1 ∧ c.2.val x = some C.2)) →
      ∀ (j : Nat) (x : E × E) (y : UInt64 × UInt64), [a, b, c][j]? = some x → [A, B, C][j]? = some y → ∀ q, Keeps [(slices, 192)] m q → x.1.val q = some y.1 ∧ x.2.val q = some y.2 := by
    intro a b c A B C e j x y hx hy q k
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact (e q k).1
    | 1, hx, hy => cases hx; cases hy; exact (e q k).2.1
    | 2, hx, hy => cases hx; cases hy; exact (e q k).2.2
    | j + 3, hx, hy => simp at hx
  obtain ⟨k1, a1, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (.ofNat xNode, 32), (D + .ofNat (cPath + 32 * l), 32)] rfl (by simp)
    (L3 fun x k => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨dat x k, rfl⟩⟩) m u (.refl Km.flat) h1
  have ixv : (w4 ixd cIndex).val u = some ix := by
    show ((at_ dataAt).val u).bind (fun a => u.load .b4 (a + off (.ofNat cIndex))) = _
    rw [at_keeps (Km.trans (wide k1)) F (by omega) (by decide) Z.data]
    show u.load .b4 (D + off (.ofNat cIndex)) = _
    rw [off_nat (by decide), (Km.trans (wide k1)).load F (far_off Z.farD _ _ (by decide)), hix]
  have bit : ((ix >>> (UInt64.ofNat l &&& 63)) &&& 1 = 0) ↔ ¬ ix.toNat / 2 ^ l % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, show (UInt64.ofNat l &&& 63).toNat % 64 = l by
      rw [UInt64.toNat_and, lit_toNat (by omega)]; have : ∀ l, l < 8 → (l &&& (63 : UInt64).toNat) % 64 = l := by decide
      exact this l hl, show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
  -- The two orders.
  have fin : ∀ (A B : UInt64 × UInt64), Keeps [(slices, 192)] m v → (∀ (j : Nat) (y : UInt64 × UInt64), [(.ofNat (nameAt 1), 8), A, B][j]? = some y →
      v.load .b8 (.ofNat slices + .ofNat (16 * (0 + j))) = some y.1 ∧ v.load .b8 (.ofNat slices + .ofNat (16 * (0 + j) + 8)) = some y.2) →
      Keeps rootW g m' ∧ wd m' (nameAt 1) = some (word "SSQENOD1") ∧ dgOf m' (.ofNat xNode) = K4 K (tagB "SSQENOD1" ++ (bytesAt v A.1 A.2.toNat ++ bytesAt v B.1 B.2.toNat)) := fun A B k a => by
    obtain ⟨e, k'⟩ := keccak_ok T H k.flat (by omega) (l := [(.ofNat (nameAt 1), 8), A, B]) (fun i x hx => by simpa using a i x hx) (k := 3) rfl h3
    have Kv := Km.trans (wide k)
    have nv : wd v (nameAt 1) = some (word "SSQENOD1") := by rw [k.wd Km.flat (by omega) (by decide), nm]
    refine ⟨Kv.trans (k'.mono (by decide)), by rw [k'.wd k.flat (by omega) (by decide), nv], ?_⟩
    rw [e]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load k.flat nv]; rfl
  have nodeB : ∀ {x : GuestMem}, Keeps [(slices, 192)] m x → bytesAt x (.ofNat xNode) (32 : UInt64).toNat = dgB (dgOf m (.ofNat xNode)) := fun k => by
    rw [show (32 : UInt64).toNat = 32 from rfl, k.bytes (by decide) (by decide), bytes_dg]
  have sibB : ∀ {x : GuestMem}, Keeps [(slices, 192)] m x → bytesAt x (D + .ofNat (cPath + 32 * l)) (32 : UInt64).toNat = dgB (sibOf g D l) := fun k => by
    have := Z.farD
    have cp : cPath = 61 := rfl
    rw [show (32 : UInt64).toNat = 32 from rfl, (Km.trans (wide k)).bytes (far_off Z.farD _ _ (by omega)) (by rw [add_small (by omega)]; omega), bytes_dg]; rfl
  have tv : (Test.mk .ne (.bin .and (.bin .rsh (w4 ixd cIndex) (lit l)) 1) 0).not.val u = some (((ix >>> (UInt64.ofNat l &&& 63)) &&& 1) == 0) := by
    show ((((w4 ixd cIndex).val u).bind fun a => some (a >>> (UInt64.ofNat l &&& 63))).bind fun a => some (a &&& 1)).bind (fun a => some (evalJcc64 .eq a 0)) = _
    rw [ixv]; rfl
  rcases unless_ok h2 with ⟨t, rfl⟩ | ⟨t, h2⟩
  · rw [tv] at t
    have := bit.1 (by simpa using t)
    rw [ite_eq_right this]
    obtain ⟨r1, r2, r3⟩ := fin _ _ k1 a1
    exact ⟨r1, r2, by rw [r3, nodeB k1, sibB k1]; simp only [nodeH, List.append_assoc]⟩
  · rw [tv] at t
    have : ix.toNat / 2 ^ l % 2 = 1 := Classical.not_not.1 fun q => by have := bit.2 q; simp [this] at t
    rw [ite_eq_left this]
    obtain ⟨k2, a2, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (D + .ofNat (cPath + 32 * l), 32), (.ofNat xNode, 32)] rfl (by simp)
      (L3 fun x k => ⟨⟨rfl, rfl⟩, ⟨dat x k, rfl⟩, ⟨rfl, rfl⟩⟩) u v k1 h2
    obtain ⟨r1, r2, r3⟩ := fin _ _ k2 a2
    exact ⟨r1, r2, by rw [r3, nodeB k2, sibB k2]; simp only [nodeH, List.append_assoc]⟩

/-- The exit that a claim shows, to the 32 bytes at `To`. -/
def shownExit (g : GuestMem) (D To : UInt64) : Exit := ⟨dgOf g To, wAt g (D + .ofNat cAmount), wAt g (D + .ofNat cKind), dgOf g (D + .ofNat cWhat)⟩

/-- **The root of the claim's path**, from the exit it shows. -/
theorem exitRoot_ok (T : Tidy S) (H : Hashes S K) {g g' : GuestMem} (F : Flat g) {V D To : UInt64} (Z : Shows g V D To) {ix : UInt64} (hix : g.load .b4 (D + .ofNat cIndex) = some ix)
    (h : exitRootF.eval S fs (n + 1) d g = .ok g') : Keeps rootW g g' ∧
      dgOf g' (.ofNat xNode) = climb (nodeH K) ((List.range 8).map (sibOf g D)) ix.toNat (K4 K ((shownExit g D To).bytes (dgOf g (V + .ofNat aKey)) (wAt g (D + .ofNat cSeq)) ix)) := by
  have cn : nameAt 1 = 12884903648 := rfl
  have cx : xNode = 12884904416 := rfl
  have cs : slices = 12884902192 := rfl
  have cd : dataAt = 12884901896 := rfl
  have cv : xVault = 12884904224 := rfl
  have ct : xTo = 12884904360 := rfl
  have wide : ∀ {a b : GuestMem}, Keeps [(slices, 192)] a b → Keeps rootW a b := fun k => k.mono fun w hw => by cases List.mem_singleton.1 hw; exact List.mem_cons_self
  have fV := Z.farV; have fD := Z.farD; have sT := Z.smallT
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by omega) F h1
  cases hv
  have K1 : Keeps rootW g m1 := k1.mono (by decide)
  -- The leaf.
  obtain ⟨u, q1, q2⟩ := Res.bind_ok (show ((slicesOf _).eval S fs (n + 1) d m1).bind (fun g => (Stm.sys sysKeccak [lit slices, lit 8, lit xNode]).eval S fs (n + 1) d g) = .ok m2 from h2)
  have ptr : ∀ x, Keeps [(slices, 192)] m1 x → (at_ dataAt).val x = some D ∧ (at_ xVault).val x = some V ∧ (at_ xTo).val x = some To := fun x k =>
    ⟨at_keeps (K1.trans (wide k)) F (by omega) (by decide) Z.data, at_keeps (K1.trans (wide k)) F (by omega) (by decide) Z.vault, at_keeps (K1.trans (wide k)) F (by omega) (by decide) Z.to⟩
  have dat : ∀ (o : Nat) (x : GuestMem), Keeps [(slices, 192)] m1 x → (ixd + lit o).val x = some (D + .ofNat o) := fun o x k => by
    show ((at_ dataAt).val x).bind (fun a => some (a + .ofNat o)) = _; rw [(ptr x k).1]; rfl
  obtain ⟨k2, a2, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (V + .ofNat aKey, 32), (D + .ofNat cSeq, 8), (D + .ofNat cIndex, 4), (To, 32), (D + .ofNat cAmount, 8), (D + .ofNat cKind, 8), (D + .ofNat cWhat, 32)]
    rfl (by simp) (fun j x y hx hy q k => by
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; refine ⟨?_, rfl⟩; show ((at_ xVault).val q).bind (fun a => some (a + .ofNat aKey)) = _; rw [(ptr q k).2.1]; rfl
      | 2, hx, hy => cases hx; cases hy; exact ⟨dat _ q k, rfl⟩
      | 3, hx, hy => cases hx; cases hy; exact ⟨dat _ q k, rfl⟩
      | 4, hx, hy => cases hx; cases hy; exact ⟨(ptr q k).2.2, rfl⟩
      | 5, hx, hy => cases hx; cases hy; exact ⟨dat _ q k, rfl⟩
      | 6, hx, hy => cases hx; cases hy; exact ⟨dat _ q k, rfl⟩
      | 7, hx, hy => cases hx; cases hy; exact ⟨dat _ q k, rfl⟩
      | j + 8, hx, hy => simp at hx) m1 u (.refl K1.flat) q1
  obtain ⟨e2, k3⟩ := keccak_ok T H k2.flat (out := xNode) (by omega) (fun i x hx => by simpa using a2 i x hx) rfl q2
  have Ku := K1.trans (wide k2)
  have K2 : Keeps rootW g m2 := Ku.trans (k3.mono (by decide))
  have fb : ∀ {A : UInt64}, input ≤ A.toNat ∧ A.toNat < 2 ^ 42 → ∀ (o k : Nat), o < 2 ^ 20 → k < 100 → bytesAt u (A + .ofNat o) k = bytesAt g (A + .ofNat o) k := fun hA o k ho hk =>
    Ku.bytes (far_off hA o k ho) (by rw [add_small (by omega)]; omega)
  have ixe : wordOf (memOf g).byte (D + .ofNat cIndex) .b4 = ix := (load_some F hix).2.symm
  have leaf : dgOf m2 (.ofNat xNode) = K4 K ((shownExit g D To).bytes (dgOf g (V + .ofNat aKey)) (wAt g (D + .ofNat cSeq)) ix) := by
    rw [e2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (4 : UInt64).toNat = 4 from rfl]
    rw [fb fV _ _ (by decide) (by decide), fb fD _ _ (by decide) (by decide), fb fD _ _ (by decide) (by decide), fb fD _ _ (by decide) (by decide), fb fD _ _ (by decide) (by decide), fb fD _ _ (by decide) (by decide),
      Ku.bytes Z.offT (by omega), bytes_word u, wAt_load k2.flat (show wd u (nameAt 1) = some _ by rw [k2.wd K1.flat (by omega) (by decide), w1])]
    simp only [bytes_word, bytes_dg, bytes_low, ixe]
    simp only [Exit.bytes, shownExit, List.append_assoc]; rfl
  -- The levels.
  obtain ⟨w, hw, w3, k4⟩ := put_word (by omega) K2.flat h3
  cases hw
  have K3 : Keeps rootW g m3 := K2.trans (k4.mono (by decide))
  have go : ∀ (k i : Nat) (x : GuestMem), i + (k + 1) = 8 → Keeps rootW g x → wd x (nameAt 1) = some (word "SSQENOD1") →
      (Stm.all ((List.range' i (k + 1)).map fun l => Stm.all [
        slicesOf [(lit (nameAt 1), 8), (lit xNode, 32), (ixd + lit (cPath + 32 * l), 32)],
        .unless (Test.mk .ne (.bin .and (.bin .rsh (w4 ixd cIndex) (lit l)) 1) 0).not <| slicesOf [(lit (nameAt 1), 8), (ixd + lit (cPath + 32 * l), 32), (lit xNode, 32)],
        .sys sysKeccak [lit slices, 3, lit xNode]])).eval S fs (n + 1) d x = .ok g' →
      Keeps rootW g g' ∧ dgOf g' (.ofNat xNode) = climb (nodeH K) ((List.range' i (k + 1)).map (sibOf g D)) (ix.toNat / 2 ^ i) (dgOf x (.ofNat xNode)) := by
    intro k
    induction k with
    | zero =>
      intro i x hi Kx nx h
      obtain ⟨r1, -, r3⟩ := node_ok T H F Z Kx nx hix (l := i) (by omega) h
      exact ⟨r1, by rw [r3]; rfl⟩
    | succ k ih =>
      intro i x hi Kx nx h
      obtain ⟨y, h1, h2⟩ := all_ok h
      obtain ⟨r1, r2, r3⟩ := node_ok T H F Z Kx nx hix (l := i) (by omega) h1
      obtain ⟨s1, s2⟩ := ih (i + 1) y (by omega) r1 r2 h2
      refine ⟨s1, ?_⟩
      rw [s2, r3, show ix.toNat / 2 ^ (i + 1) = ix.toNat / 2 ^ i / 2 by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]]; rfl
  obtain ⟨r1, r2⟩ := go 7 0 m3 rfl K3 w3 h
  refine ⟨r1, ?_⟩
  rw [r2, k4.dg (by decide) (by decide), leaf, Nat.pow_zero, Nat.div_one]; rfl
end

/-! ## A handler in parts -/

/-- The statements that follow one another in `s`. -/
def Stm.list : Stm → List Stm
  | .seq a b => a :: b.list
  | s => [s]

section
variable {S : Runtime} {fs : List Stm}

theorem Runs.list : ∀ {s : Stm} {g g' : GuestMem}, Runs S fs [s] g g' → Runs S fs s.list g g'
  | .seq a b, _, _, h => by
    obtain ⟨n, d, m, e, r⟩ := h.seq
    exact ⟨n, d, m, e, Runs.list r⟩
  | .skip, _, _, h | .st .., _, _, h | .sys .., _, _, h | .refuse _, _, _, h | .unless .., _, _, h | .ite .., _, _, h | .loop .., _, _, h | .call _, _, _, h | .raw _, _, _, h | .ask .., _, _, h => h

theorem Runs.cut : ∀ {a b : List Stm} {g g' : GuestMem}, Runs S fs (a ++ b) g g' → ∃ m, Runs S fs a g m ∧ Runs S fs b m g'
  | [], _, g, _, h => ⟨g, rfl, h⟩
  | _ :: _, _, _, _, ⟨n, d, m, e, r⟩ => by
    obtain ⟨u, r1, r2⟩ := Runs.cut r
    exact ⟨u, ⟨n, d, m, e, r1⟩, r2⟩

/-- One that is over. -/
theorem Runs.single {s : Stm} {g g' : GuestMem} (h : Runs S fs [s] g g') : ∃ n d, s.eval S fs (n + 1) d g = .ok g' := by
  obtain ⟨n, d, m, e, r⟩ := h
  cases r
  cases n with
  | zero => cases e
  | succ n => exact ⟨n, d, e⟩

theorem Runs.called_claim {f : Nat} {b : Stm} (hf : fs[f]? = some b) {g g' : GuestMem} (h : Runs S fs [.call f] g g') : ∃ n d, b.eval S fs (n + 1) d g = .ok g' := by
  obtain ⟨n, d, e⟩ := h.single
  change (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) g | none => Res.no else .no) = _ at e
  rw [hf] at e
  split at e
  · cases n with
    | zero => cases e
    | succ n => exact ⟨n, _, e⟩
  · cases e
end

/-! ## Going on from a memory that some words are known of -/

/-- The state in which the heap has pointers to regions, at the places noted. -/
def noted (ps : List (Nat × Nat)) : Sym := ⟨ps.map fun x => .word .b8 0 (x.1 - heap) (.ptr x.2 0), [], 0⟩

theorem noted_holds {base ext : Nat → Nat} {U : List Nat} {m : GuestMem} (F : Flat m) (L : Lay base ext U) {ps : List (Nat × Nat)}
    (h : ∀ x ∈ ps, heap ≤ x.1 ∧ wd m x.1 = some (.ofNat (base x.2))) : Holds ⟨base, ext, fun _ => 0, m⟩ U (noted ps) m := by
  have e : (noted ps).cells = (ps.map fun x => (x.1 - heap, V.ptr x.2 0)).map (fun x => .word .b8 0 x.1 x.2) ++ [] := by
    simp only [noted, List.map_map, List.append_nil]; rfl
  refine ⟨F, F, L, fun w r o v hr ho hl x hx => ?_, .refl F, fun f hf => by cases hf⟩
  rw [e] at hl
  by_cases z : r = 0
  · subst z
    rcases look_words hl with ⟨y, hy, rfl, rfl, rfl⟩ | h'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2⟩ := h p hp
      have : m.load .b8 (.ofNat (base 0 + (p.1 - heap))) = some x := hx
      rw [L.heap, show heap + (p.1 - heap) = p.1 by omega, show m.load .b8 _ = _ from h2] at this
      exact (Option.some.inj this).symm
    · cases h'; show x = (m.load w _).getD 0; rw [show m.load w _ = some x from hx]; rfl
  · have : ∀ (l : List (Nat × V)), Sym.look w r o (l.map (fun x => .word .b8 0 x.1 x.2) ++ []) = some (.old w r o) := fun l => by
      induction l with
      | nil => rfl
      | cons y l ih => simp only [List.map_cons, List.cons_append, Sym.look_word, Sym.look_gone, Sym.look_tail, z, ite_false]; exact ih
    rw [this] at hl
    cases hl; show x = (m.load w _).getD 0; rw [show m.load w _ = some x from hx]; rfl

section
variable {S : Runtime} {g m g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- What a run from there comes to. -/
theorem ran_on (T : Tidy' S) (w : Walked g c A L D l) (q : Same c A who) (F : Flat m) (len : ∀ i, i < c → wd m (A i + aLen) = some (.ofNat (L i))) {ps : List (Nat × Nat)}
    (hp : ∀ x ∈ ps, heap ≤ x.1 ∧ wd m x.1 = some (.ofNat (baseOf A D l x.2))) {stops : List Nat} {n k : Nat} {ss : List Stm} {outs : List After}
    (e : through (regions c who) statements stops n k ⟨noted ps, [], ss⟩ = some outs) (r : Runs S statements ss m g') :
    ∃ o ∈ outs, ∃ ε u, ε.base = baseOf A D l ∧ ε.g0 = m ∧ Holds ε (regions c who) o.sym u ∧ (∀ x ∈ o.log, x.holds S ε (regions c who)) ∧ Runs S statements o.rest u g' := by
  have few := w.few
  have long : Env.Long ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ (regions c who) := by
    intro r hr h1 h2
    rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · show aData + ((m.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0).toNat ≤ extOf L (i + 1)
      have := w.walk.most i hi; simp only [maxLen] at this
      rw [base_acct (by omega), show m.load .b8 (.ofNat (A i + aLen)) = some (.ofNat (L i)) from len i hi, Option.getD_some, lit_toNat (by omega)]
      unfold extOf rData rProg; rw [ite_eq_right (by omega)]
      show aData + L i ≤ aData + L i + growth; omega
  obtain ⟨o, ho, ε, u, e1, -, e3, H, k, r⟩ := through_sound T k e (noted_holds F (lay_of w q) hp) long (fun _ h => by cases h) r
  exact ⟨o, ho, ε, u, e1, e3, H, k, r⟩

/-- A handler's first statements. -/
theorem ran_first {g0 : GuestMem} (T : Tidy' S) (B : Began g0 g c A L D l) (q : Same c A who) {ss : List Stm} {stops : List Nat} {n m : Nat} {o : After}
    (e : through (regions c who) statements stops n m ⟨start c who, [], ss⟩ = some [o]) (r : Runs S statements ss g g') :
    ∃ ε u, ε.base = baseOf A D l ∧ ε.g0 = g ∧ Holds ε (regions c who) o.sym u ∧ (∀ x ∈ o.log, x.holds S ε (regions c who)) ∧ Runs S statements o.rest u g' := by
  obtain ⟨o', ho, ε, u, e1, -, e3, H, k, r⟩ := through_sound T m e (start_holds B.flat B.walked q) (start_long B.walked) (fun _ h => by cases h) r
  cases List.mem_singleton.1 ho
  exact ⟨ε, u, e1, e3, H, k, r⟩
end

/-! ## The instruction's number

The word that names it is read again when the handler is over (`main`), so it matters that no handler writes there. -/


theorem TagSame.trans {a b c : GuestMem} (x : TagSame a b) (y : TagSame b c) : TagSame a c := fun t h => y t (x t h)
theorem tag_off {g m : GuestMem} {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (o : Off W tagAt 8) : TagSame g m := fun t h => (K.wd F (by decide) o).trans h

theorem tag_input {W : List (Nat × Nat)} (h : ∀ w ∈ W, input ≤ w.1) : Off W tagAt 8 := fun w hw => .inl (Nat.le_trans (by decide) (h w hw))

/-- A run did not write it. -/
def tagFree (o : After) : Bool := Sym.look .b8 0 (tagAt - heap) o.sym.cells = some (.old .b8 0 (tagAt - heap))
theorem tag_run {ε : Env} {U : List Nat} {o : After} {g u : GuestMem} (H : Holds ε U o.sym u) (h0 : 0 ∈ U) (e0 : ε.g0 = g) (h : tagFree o = true) : TagSame g u := fun _ ht =>
  tag_kept H h0 (of_decide_eq_true h) (by rw [e0]; exact ht)

/-! ## The heap alone -/

/-- The first `N` bytes of the heap may be read. -/
def Roomy (N : Nat) (g : GuestMem) : Prop := ∀ p, heap ≤ p → p < heap + N → (memOf g).rd (.ofNat p)

theorem Roomy.keeps {N : Nat} {W : List (Nat × Nat)} {g m : GuestMem} (h : Roomy N g) (K : Keeps W g m) : Roomy N m := fun p a b => by rw [K.rd]; exact h p a b
theorem Roomy.back {N : Nat} {W : List (Nat × Nat)} {g m : GuestMem} (h : Roomy N m) (K : Keeps W g m) : Roomy N g := fun p a b => by rw [← K.rd]; exact h p a b

theorem Roomy.word {N : Nat} {g : GuestMem} (h : Roomy N g) (F : Flat g) {p : Nat} (a : heap ≤ p) (b : p + 8 ≤ heap + N) : ∃ x, wd g p = some x := by
  have h0 : heap = 12884901888 := rfl
  exact ⟨_, load_word F fun k hk => by rw [ofNat_add]; simp only [size] at hk; exact h _ (by omega) (by omega)⟩

/-- When a word of it can be read, so can all before it. -/
theorem roomy_of {g : GuestMem} (F : Flat g) {o : Nat} {x : UInt64} (ho : o + 8 ≤ 32768) (h : wd g (heap + o) = some x) : Roomy (o + 8) g := by
  have h0 : heap = 12884901888 := rfl
  have := F.roSize; have := F.stackSize; have := F.inputSize
  have r := (load_some F h).1 7 (by decide)
  rw [ofNat_add] at r
  intro p a b
  simp only [memOf, inStack, inInput, inHeap, inRo] at r ⊢
  rw [lit_toNat (by omega)] at r ⊢
  omega

theorem Holds.heap_word {ε : Env} {U : List Nat} {s : Sym} {u : GuestMem} (H : Holds ε U s u) (h0 : 0 ∈ U) {N : Nat} (R : Roomy N ε.g0) (hN : N ≤ 32768) {p : Nat} (a : heap ≤ p) (b : p + 8 ≤ heap + N) {v : V}
    (hl : Sym.look .b8 0 (p - heap) s.cells = some v) : wd u p = some (v.val ε) := by
  obtain ⟨x, hx⟩ := R.word H.flat0 a b
  have e : ε.at_ 0 (p - heap) = .ofNat p := by show UInt64.ofNat (ε.base 0 + _) = _; rw [H.lay.heap]; exact congrArg _ (by omega)
  have := H.field (w := .b8) h0 (by show p - heap + 8 ≤ 32768; omega) hl (y := x) (by rw [e]; exact hx)
  rwa [e] at this

def Cell.inHeap : Cell → Bool
  | .word w r o _ => r == 0 && decide (o + size w ≤ 32768)
  | .gone r o n => r == 0 && decide (o + n ≤ 32768)
  | .tail .. => false

/-- Nothing but the heap is written. -/
theorem Holds.only_heap {ε : Env} {U : List Nat} {s : Sym} {u : GuestMem} (H : Holds ε U s u) (h : s.cells.all Cell.inHeap = true) : Keeps [(heap, 32768)] ε.g0 u := by
  refine H.frame.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.mp h c hc
  cases c with
  | word w r o v => simp only [Cell.inHeap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; obtain ⟨rfl, q⟩ := this; simp only [Cell.range, H.lay.heap]; omega
  | gone r o n => simp only [Cell.inHeap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; obtain ⟨rfl, q⟩ := this; simp only [Cell.range, H.lay.heap]; omega
  | tail => cases this

theorem off_heap {a n : Nat} (h : input ≤ a) : Off [(heap, 32768)] a n := fun w hw => by
  cases List.mem_singleton.1 hw; have h0 : heap = 12884901888 := rfl; have i0 : input = 17179869184 := rfl
  simp only; omega

/-! ## The address of some seeds -/

/-- **`x` is the address that the runtime gives for the seeds** under the program with the address `prog`. -/
def Derived (S : Runtime) (prog : Dg) (seeds : List (List UInt8)) (x : Dg) : Prop :=
  ∃ (g g' : GuestMem) (p : UInt64) (l : List (UInt64 × UInt64)), dgOf g p = prog ∧
    (∀ (i : Nat) (y : UInt64 × UInt64), l[i]? = some y → g.load .b8 (.ofNat slices + .ofNat (16 * i)) = some y.1 ∧ g.load .b8 (.ofNat slices + .ofNat (16 * i + 8)) = some y.2) ∧
    l.map (fun y => bytesAt g y.1 y.2.toNat) = seeds ∧ S sysFindPda [.ofNat slices, .ofNat l.length, p, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g') ∧ dgOf g' (.ofNat pdaAt) = x

/-- The input may be read up to `N`. -/
def Given' (N : Nat) (g : GuestMem) : Prop := ∀ p, input ≤ p → p < N → (memOf g).rd (.ofNat p)

theorem Given'.keeps {N : Nat} {W : List (Nat × Nat)} {g m : GuestMem} (h : Given' N g) (K : Keeps W g m) : Given' N m := fun p a b => by rw [K.rd]; exact h p a b

theorem Given'.load {N : Nat} {g : GuestMem} (h : Given' N g) (F : Flat g) {w : MemWidth} {p : Nat} (a : input ≤ p) (b : p + size w ≤ N) : ∃ x, g.load w (.ofNat p) = some x :=
  ⟨_, load_word F fun k hk => by rw [ofNat_add]; exact h _ (by omega) (by omega)⟩

/-- When a word of the input can be read, so can all before it. -/
theorem given_of {g m : GuestMem} {W : List (Nat × Nat)} (K : Keeps W g m) {w : MemWidth} {p : Nat} {x : UInt64} (hp : input ≤ p ∧ p < 2 ^ 42) (h : m.load w (.ofNat p) = some x) : Given' (p + size w) g := by
  have i0 : input = 17179869184 := rfl
  have F := K.flat
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := size_pos w
  have r := (load_some F h).1 (size w - 1) (by omega)
  rw [ofNat_add] at r
  intro q a b
  rw [← K.rd]
  simp only [memOf, inStack, inInput, inHeap, inRo] at r ⊢
  rw [lit_toNat (by omega)] at r ⊢
  omega

section
variable {S : Runtime} {ε : Env} {U : List Nat}

/-- What is asked of a call that finds the address of a name of eight bytes, a key of region `r1`, and `n` bytes at `o` of region `r2`. -/
def findsAt (c : Call) (name : String) (r1 r2 o n : Nat) : Bool :=
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
  c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) && Sym.look .b8 0 (nameAt 0 - heap) c.cells = some (.lit (word name)) &&
  Sym.look .b8 0 (slices - heap) c.cells = some (.lit (.ofNat (nameAt 0))) && Sym.look .b8 0 (slices + 8 - heap) c.cells = some (.lit 8) &&
  Sym.look .b8 0 (slices + 16 - heap) c.cells = some (.ptr r1 aKey) && Sym.look .b8 0 (slices + 24 - heap) c.cells = some (.lit 32) &&
  Sym.look .b8 0 (slices + 32 - heap) c.cells = some (.ptr r2 o) && Sym.look .b8 0 (slices + 40 - heap) c.cells = some (.lit (.ofNat n))

/-- The address is what the runtime gave then. -/
theorem derived_then (T : Tidy' S) {c : Call} (h : c.holds S ε U) (h0 : 0 ∈ U) {N : Nat} (R : Roomy N ε.g0) (hN : 1760 ≤ N ∧ N ≤ 32768) {name : String} {r1 r2 o n : Nat} (is : findsAt c name r1 r2 o n = true)
    (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (ho : o < 32768 ∧ n < 32768) :
    Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] (dg4 fun j => ε.gave (c.given + j)) := by
  obtain ⟨g, m, H, e, k⟩ := h
  simp only [findsAt, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i5⟩, i6⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := is
  have Kg := H.only_heap i3
  have cs : slices = 12884902192 := rfl
  have c0 : heap = 12884901888 := rfl
  have cn : nameAt 0 = 12884903640 := rfl
  have cp : pdaAt = 12884902904 := rfl
  have w : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 1760 → Sym.look .b8 0 (p - heap) c.cells = some v → wd g p = some (v.val ε) := fun a b l => H.heap_word h0 R hN.2 a (by omega) l
  have same : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ (o n : Nat), o < 32768 → n < 32769 → bytesAt g (ε.at_ r o) n = bytesAt ε.g0 (ε.at_ r o) n := fun a o n ho hn => by
    rename_i r
    have e : (ε.at_ r o).toNat = ε.base r + o := lit_toNat (by omega)
    exact Kg.bytes (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
  have dsame : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ (o : Nat), o < 32768 → dgOf g (ε.at_ r o) = dgOf ε.g0 (ε.at_ r o) := fun a o ho => by
    have := same a o 32 ho (by decide); rw [bytes_dg, bytes_dg] at this; exact dgB_inj this
  rw [i1, i2] at e
  have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] g 0 m H.flat rfl e
  have Rm := (R.keeps Kg).keeps Km
  refine ⟨g, m, ε.at_ rProg 0, [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)], dsame ap 0 (by decide), fun i y hy => ?_, ?_, e, ?_⟩
  · rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨w (by omega) (by omega) s1, w (by omega) (by omega) s2⟩
    | 1, hy => cases hy; exact ⟨w (by omega) (by omega) s3, w (by omega) (by omega) s4⟩
    | 2, hy => cases hy; exact ⟨w (by omega) (by omega) s5, w (by omega) (by omega) s6⟩
    | i + 3, hy => simp at hy
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load H.flat (w (p := nameAt 0) (by omega) (by omega) i6)]; rfl
    · rw [show (32 : UInt64).toNat = 32 from rfl, same a1 aKey 32 (by decide) (by decide), bytes_dg]
    · rw [lit_toNat (by omega)]; exact same a2 o n ho.1 (by omega)
  · refine Life.dg4_congr fun j hj => ?_
    have := k j 0 (pdaAt - heap + 8 * j) (by rw [i5, List.getElem?_map, List.getElem?_range hj]; rfl)
    obtain ⟨x, hx⟩ := Rm.word Km.flat (p := pdaAt + 8 * j) (by omega) (by omega)
    rw [ofNat_add, wAt_load Km.flat hx, this, show ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [H.lay.heap]; exact congrArg _ (by omega),
      show m.load .b8 _ = _ from hx]; rfl
/-- As the first thing that it gave. -/
def finds (c : Call) (name : String) (r1 r2 o n : Nat) : Bool := findsAt c name r1 r2 o n && c.given = 0

theorem derived_ok (T : Tidy' S) {c : Call} (h : c.holds S ε U) (h0 : 0 ∈ U) {N : Nat} (R : Roomy N ε.g0) (hN : 1760 ≤ N ∧ N ≤ 32768) {name : String} {r1 r2 o n : Nat} (is : finds c name r1 r2 o n = true)
    (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (ho : o < 32768 ∧ n < 32768) :
    Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] (dg4 ε.gave) := by
  simp only [finds, Bool.and_eq_true, decide_eq_true_eq] at is
  have := derived_then T h h0 R hN is.1 a1 a2 ap ho
  simpa only [is.2, Nat.zero_add] using this
end

/-! ## What a claim asks -/

namespace Life

/-- Where `claim` notes its accounts. -/
def claimPs (who : Nat → Nat) : List (Nat × Nat) := [(xVault, 1), (xBatch, 2), (xKey, 3), (xSponsor, who 3 + 1), (dataAt, rData), (idAt, rProg)]

def lookOut (who : Nat → Nat) : After := only (through (regions 4 who) statements [9] 400 20 ⟨start 4 who, [], claim.list.take 13⟩)

def lookSays (who : Nat → Nat) (o : After) : Bool :=
  o.rest = [.call 9] && o.sym.cells.all Cell.inHeap && ((xTo, 3, aKey) :: (claimPs who).map fun x => (x.1, x.2, 0)).all (fun x => Sym.look .b8 0 (x.1 - heap) o.sym.cells = some (.ptr x.2.1 x.2.2)) &&
  [⟨.lt, .old .b4 rData cIndex, .lit 256, true⟩] ∈ o.sym.facts && ((List.range 4).map fun j => ⟨.ne, .old .b8 3 (aKey + 8 * j), .lit (textAt j), true⟩) ∈ o.sym.facts &&
  (List.range 4).all (fun j => [⟨.eq, .old .b8 2 (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] ∈ o.sym.facts && [⟨.eq, .old .b8 2 (aKey + 8 * j), .new j, true⟩] ∈ o.sym.facts) &&
  o.log.any fun c => finds c "SSQBATCH" 1 rData cSeq 8

theorem look_is {who : Nat → Nat} (hw : who = id ∨ who = payerToo) : through (regions 4 who) statements [9] 400 20 ⟨start 4 who, [], claim.list.take 13⟩ = some [lookOut who] ∧ lookSays who (lookOut who) = true := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
end Life

theorem Runs.join {S : Runtime} {fs : List Stm} : ∀ {a b : List Stm} {g m g' : GuestMem}, Runs S fs a g m → Runs S fs b m g' → Runs S fs (a ++ b) g g'
  | [], _, _, _, _, h, r => by cases h; exact r
  | _ :: _, _, _, _, _, ⟨n, d, u, e, h⟩, r => ⟨n, d, u, e, h.join r⟩

namespace Life

/-- To whom an exit is that is for whoever settled its batch: 32 bytes of text, which no key is. -/
def whoever : Dg := ⟨(word "SSQ exit").toBitVec, (word " to whoe").toBitVec, (word "ver sett").toBitVec, (word "led this").toBitVec⟩

/-- An account that differs from the name in a word is not at it. -/
theorem not_whoever {g : GuestMem} {a : UInt64} {j : Nat} (hj : j < 4) (ne : wAt g (a + .ofNat (8 * j)) ≠ textAt j) : dgOf g a ≠ whoever := fun e => by
  have words : ∀ {x y : Nat → UInt64}, dg4 x = dg4 y → ∀ i, i < 4 → x i = y i := fun {x y} e i hi => by
    unfold dg4 at e
    injection e with e0 e1 e2 e3
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact UInt64.toBitVec_inj.1 (by assumption)
  exact ne (words (show dg4 (fun i => wAt g (a + .ofNat (8 * i))) = dg4 textAt from e) j hj)

/-- The exit that a claim shows, when it is to `to`. -/
def claimExit (g : GuestMem) (D : Nat) (to : Dg) : Exit := ⟨to, wAt g (.ofNat (D + cAmount)), wAt g (.ofNat (D + cKind)), dgOf g (.ofNat (D + cWhat))⟩

/-- The root of its path. -/
def claimRoot (K : List UInt8 → Nat → UInt64) (g : GuestMem) (V D ix : Nat) (to : Dg) : Dg :=
  climb (nodeH K) ((List.range 8).map fun l => dgOf g (.ofNat (D + (cPath + 32 * l)))) ix
    (K4 K ((claimExit g D to).bytes (dgOf g (.ofNat (V + aKey))) (wAt g (.ofNat (D + cSeq))) (.ofNat ix)))

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat}

theorem claimRoot_ok (T : Tidy S) (H : Hashes S K) {g m m' : GuestMem} (F : Flat g) (Km : Keeps [(heap, 32768)] g m) {V D To : Nat} (Z : Shows m (.ofNat V) (.ofNat D) (.ofNat To))
    (hV : input ≤ V ∧ V < 2 ^ 41) (hD : input ≤ D ∧ D < 2 ^ 41) {ix : UInt64} (hix : g.load .b4 (.ofNat (D + cIndex)) = some ix)
    (h : exitRootF.eval S statements (n + 1) d m = .ok m') : Keeps rootW m m' ∧ dgOf m' (.ofNat xNode) = claimRoot K g V D ix.toNat (dgOf m (.ofNat To)) := by
  have far : ∀ {A o k : Nat} (w : MemWidth), input ≤ A ∧ A < 2 ^ 41 → o < 32768 → Off [(heap, 32768)] (UInt64.ofNat (A + o)).toNat k := fun w hA ho => by
    rw [lit_toNat (by omega)]; exact off_heap (by omega)
  have dgs : ∀ {A o : Nat}, input ≤ A ∧ A < 2 ^ 41 → o < 32768 → dgOf m (.ofNat (A + o)) = dgOf g (.ofNat (A + o)) := fun hA ho => Km.dg (far .b8 hA ho) (by rw [lit_toNat (by omega)]; omega)
  have was : ∀ {A o : Nat}, input ≤ A ∧ A < 2 ^ 41 → o < 32768 → wAt m (.ofNat (A + o)) = wAt g (.ofNat (A + o)) := fun hA ho => by
    have := Km.bytes (n := 8) (far .b8 hA ho) (by rw [lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  obtain ⟨k, e⟩ := exitRoot_ok T H Km.flat Z (ix := ix) (by rw [ofNat_add, Km.load F (far .b4 hD (by decide)), hix]) h
  refine ⟨k, ?_⟩
  rw [e]
  unfold claimRoot shownExit claimExit
  have cp : cPath = 61 := rfl
  have sib : (List.range 8).map (sibOf m (.ofNat D)) = (List.range 8).map fun l => dgOf g (.ofNat (D + (cPath + 32 * l))) := List.map_congr_left fun l hl => by
    have := List.mem_range.1 hl
    unfold sibOf; rw [ofNat_add, dgs hD (by omega)]
  rw [sib]
  simp only [ofNat_add]
  rw [dgs hV (by decide), was hD (by decide), was hD (by decide), was hD (by decide), dgs hD (by decide), UInt64.ofNat_toNat]

def rootDiff (j : Nat) : E := .bin .xor (w8 (lit xNode) (8 * j)) (w8 (at_ xBatch) (sf bExits + 8 * j))
/-- The first root is the record's. -/
def rootTest : Test := Kit.eq (.bin .or (.bin .or (rootDiff 0) (rootDiff 1)) (.bin .or (rootDiff 2) (rootDiff 3))) 0
def sameRoot : Stm := same 274 32 (lit xNode) (at_ xBatch) 0 (sf bExits)
/-- Where it is not: then the exit is for who settled, who is the one that claims. -/
def settlerPart : Stm := .all [
  putText cKeyAt "SSQ exit to whoever settled this", same 566 32 key (at_ xBatch) aKey (sf bSettler), put xTo (lit cKeyAt), .call exitPaid.fExitRoot, sameRoot]

def settleOut (who : Nat → Nat) : After := only (through (regions 4 who) statements [9] 400 20 ⟨noted (claimPs who), [], [settlerPart]⟩)

def settleSays (who : Nat → Nat) (b : After) : Bool :=
  b.sym.cells.all Cell.inHeap && (claimPs who).all (fun x => Sym.look .b8 0 (x.1 - heap) b.sym.cells = some (.ptr x.2 0)) &&
  b.rest = [.call 9, sameRoot] && Sym.look .b8 0 (xTo - heap) b.sym.cells = some (.lit (.ofNat cKeyAt)) &&
  (List.range 4).all (fun j => Sym.look .b8 0 (cKeyAt - heap + 8 * j) b.sym.cells = some (.lit (textAt j)) && [⟨.eq, .old .b8 3 (aKey + 8 * j), .old .b8 2 (sf bSettler + 8 * j), true⟩] ∈ b.sym.facts)

theorem settle_is {who : Nat → Nat} (hw : who = id ∨ who = payerToo) :
    through (regions 4 who) statements [9] 400 20 ⟨noted (claimPs who), [], [settlerPart]⟩ = some [settleOut who] ∧ settleSays who (settleOut who) = true := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

theorem bin_some {op : Bop} {a b : E} {g : GuestMem} {v : UInt64} (h : (E.bin op a b).val g = some v) : ∃ x y, a.val g = some x ∧ b.val g = some y ∧ v = op.val x y :=
  E.bin_some h

theorem zero_or {a b c d x y z w : UInt64} (h : ((a ^^^ x) ||| (b ^^^ y)) ||| ((c ^^^ z) ||| (d ^^^ w)) = 0) : a = x ∧ b = y ∧ c = z ∧ d = w := by
  simp only [UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- What a claim has been asked when it comes to the exit's bit: `m` is the memory then. -/
structure Looked (S : Runtime) (K : List UInt8 → Nat → UInt64) (who : Nat → Nat) (g m : GuestMem) (A : Nat → Nat) (D l : Nat) (ix : UInt64) (to : Dg) : Prop where
  keeps : Keeps [(heap, 32768)] g m
  notes : ∀ x ∈ claimPs who, heap ≤ x.1 ∧ wd m x.1 = some (.ofNat (baseOf A D l x.2))
  room : Roomy 2488 g
  given : Given' (D + 29) g
  index : g.load .b4 (.ofNat (D + cIndex)) = some ix
  small : ix.toNat < 256
  ours : ∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y
  place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 1 + aKey)))
  whom : to = dgOf g (.ofNat (A 2 + aKey)) ∧ to ≠ whoever ∨ to = whoever ∧ dgOf g (.ofNat (A 1 + sf bSettler)) = dgOf g (.ofNat (A 2 + aKey))
  tag : TagSame g m
  root : claimRoot K g (A 0) D ix.toNat to = dgOf g (.ofNat (A 1 + sf bExits))

theorem claim_looks (T : Tidy' S) (H : Hashes S K) {g0 g g' : GuestMem} {D l : Nat} {A L : Nat → Nat} (B : Began g0 g 4 A L D l) {who : Nat → Nat} (hw : who = id ∨ who = payerToo) (q : Same 4 A who)
    (r : Runs S statements claim.list g g') : ∃ m ix to, Looked S K who g m A D l ix to ∧ Runs S statements (claim.list.drop 14) m g' := by
  have W := B.walked
  have F := B.flat
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ai : ∀ i, i < 4 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have := W.walk.low i hi; have t := W.walk.top i hi; simp only [span, aData, growth] at t; omega
  have a0 := ai 0 (by decide); have a1 := ai 1 (by decide); have a2 := ai 2 (by decide)
  have m0 : 0 ∈ regions 4 who := List.mem_cons_self
  -- The parts.
  have parts : claim.list = claim.list.take 5 ++ ((claim.list.drop 5).take 1 ++ ((claim.list.drop 6).take 2 ++ ((claim.list.drop 8).take 1 ++ claim.list.drop 9))) := rfl
  have parts' : claim.list = claim.list.take 13 ++ ((claim.list.drop 13).take 1 ++ claim.list.drop 14) := rfl
  -- The heap and the input can be read as far as they are used.
  obtain ⟨lk, says⟩ := look_is hw
  have R : Roomy 2488 g ∧ Given' (D + 29) g := by
    rw [parts] at r
    obtain ⟨u1, r1, r⟩ := r.cut
    obtain ⟨u2, r2, r⟩ := r.cut
    obtain ⟨u3, r3, r⟩ := r.cut
    obtain ⟨u4, r4, r⟩ := r.cut
    have plain : ∀ {ss : List Stm} {o : After}, through (regions 4 who) statements [] 100 5 ⟨start 4 who, [], ss⟩ = some [o] → o.rest = [] → o.sym.cells.all Cell.inHeap = true → Sym.look .b8 0 (dataAt - heap) o.sym.cells = some (.ptr rData 0) →
        ∀ {u}, Runs S statements ss g u → Keeps [(heap, 32768)] g u ∧ wd u dataAt = some (.ofNat D) := by
      intro ss o e z h dl u ru
      obtain ⟨ε, v, eb, e0, K1, -, rr⟩ := ran_first T B q e ru
      rw [z] at rr; cases rr
      have h' := K1.only_heap h
      rw [e0] at h'
      have at0 : ε.at_ 0 (dataAt - heap) = .ofNat dataAt := by show UInt64.ofNat (ε.base 0 + _) = _; rw [K1.lay.heap]; rfl
      have := K1.field (w := .b8) m0 (by decide) dl (y := .ofNat D) (by rw [e0, at0]; exact W.data)
      rw [at0] at this
      exact ⟨h', this.trans (by show some (UInt64.ofNat (ε.base rData + 0)) = _; rw [eb]; rfl)⟩
    have ⟨k1, _⟩ : Keeps [(heap, 32768)] g u1 ∧ wd u1 dataAt = some (.ofNat D) := by
      rcases hw with rfl | rfl
      · exact plain (o := only (through (regions 4 id) statements [] 100 5 ⟨start 4 id, [], claim.list.take 5⟩)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r1
      · exact plain (o := only (through (regions 4 payerToo) statements [] 100 5 ⟨start 4 payerToo, [], claim.list.take 5⟩)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r1
    have ⟨k3, dt⟩ : Keeps [(heap, 32768)] g u3 ∧ wd u3 dataAt = some (.ofNat D) := by
      have r8 : Runs S statements (claim.list.take 8) g u3 := by
        have : claim.list.take 8 = claim.list.take 5 ++ ((claim.list.drop 5).take 1 ++ (claim.list.drop 6).take 2) := rfl
        rw [this]; exact r1.join (r2.join r3)
      rcases hw with rfl | rfl
      · exact plain (o := only (through (regions 4 id) statements [] 100 5 ⟨start 4 id, [], claim.list.take 8⟩)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r8
      · exact plain (o := only (through (regions 4 payerToo) statements [] 100 5 ⟨start 4 payerToo, [], claim.list.take 8⟩)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r8
    constructor
    · obtain ⟨n, d, e⟩ := (show Runs S statements [put xSponsor (acct 3)] u1 u2 from r2).single
      obtain ⟨v, -, l1, k⟩ := put_word (by decide) k1.flat e
      exact ((roomy_of k.flat (o := 2480) (by decide) l1).back k).back k1
    · obtain ⟨n, d, e⟩ := (show Runs S statements [need 564 [Kit.eq (w8 ixd cKind) (lit kValue), Kit.eq (w8 ixd cKind) (lit kBack)]] u3 u4 from r4).single
      obtain ⟨t, ht, e⟩ := need_held e
      have : ∃ x, (w8 ixd cKind).val u3 = some x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> · obtain ⟨x, e1, -⟩ := eq_held e; exact ⟨x, e1⟩
      obtain ⟨x, hx⟩ := this
      rw [w8, show ixd = at_ dataAt from rfl, ld_at dt, off_nat (by decide), ofNat_add] at hx
      exact given_of (p := D + 21) (w := .b8) k3 (by omega) hx
  obtain ⟨R, G⟩ := R
  -- What is asked before the root.
  rw [parts'] at r
  obtain ⟨u, r1, r⟩ := r.cut
  obtain ⟨m, r2, rlast⟩ := r.cut
  obtain ⟨ε, v, eb, e0, K1, log, rr⟩ := ran_first T B q lk r1
  simp only [lookSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true, List.all_cons] at says
  obtain ⟨⟨⟨⟨⟨⟨rest, cells⟩, p0, ptrs⟩, fi⟩, fn⟩, fk⟩, cl, hc, fc⟩ := says
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have Kv : Keeps [(heap, 32768)] g v := by rw [← e0]; exact K1.only_heap (by simpa [List.all_eq_true] using cells)
  have ps : ∀ x ∈ claimPs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 2488 := by
    intro x hx; simp only [claimPs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  have word_ : ∀ {ε : Env} {s : Sym} {u : GuestMem} {p : Nat} {v : V}, Holds ε (regions 4 who) s u → Roomy 2488 ε.g0 → heap ≤ p → p + 8 ≤ heap + 2488 → Sym.look .b8 0 (p - heap) s.cells = some v → wd u p = some (v.val ε) :=
    fun H R a b l => H.heap_word m0 R (by decide) a b l
  have nv : ∀ x ∈ claimPs who, wd v x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
    rw [word_ K1 (by rw [e0]; exact R) (ps x hx).1 (ps x hx).2 (ptrs (x.1, x.2, 0) (List.mem_map.2 ⟨x, hx, rfl⟩))]
    show some (UInt64.ofNat (ε.base x.2 + 0)) = _; rw [eb]; rfl
  have tv : wd v xTo = some (.ofNat (A 2 + aKey)) := by
    rw [word_ (p := xTo) K1 (by rw [e0]; exact R) (by decide) (by decide) p0]; show some (UInt64.ofNat (ε.base 3 + _)) = _; rw [b3]
  obtain ⟨ix, hix⟩ := G.load F (w := .b4) (p := D + cIndex) (by omega) (by show D + 9 + 4 ≤ _; omega)
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have small : ix.toNat < 256 := by
    have := K1.fact fi
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at this
    rwa [old bd hix] at this
  have cx : xNode = 12884904416 := rfl
  have acctw : ∀ {i o : Nat}, i < 4 → o + 8 ≤ 10328 → ∃ x, wd g (A i + o) = some x := fun hi ho => by have := ai _ hi; exact G.load F (w := .b8) (by omega) (by simp only [size]; omega)
  have named : dgOf g (.ofNat (A 2 + aKey)) ≠ whoever := by
    obtain ⟨f, hf, h⟩ := K1.facts _ fn
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj := List.mem_range.1 hj
    obtain ⟨x, hx⟩ := acctw (i := 2) (o := aKey + 8 * j) (by decide) (by simp only [aKey]; omega)
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at h
    rw [old b3 hx] at h
    exact not_whoever hj (by rw [ofNat_add, Nat.add_assoc, wAt_load F hx]; exact h)
  have place := derived_ok T (log cl hc) m0 (by rw [e0]; exact R) (by decide) fc (by rw [b1]; omega) (by rw [bd]; omega) (by rw [bp]; omega) (by decide)
  rw [e0] at place
  rw [show ε.at_ rProg 0 = .ofNat (D + l) by show UInt64.ofNat (ε.base rProg + 0) = _; rw [bp]; rfl, show ε.at_ 1 aKey = .ofNat (A 0 + aKey) by show UInt64.ofNat (ε.base 1 + _) = _; rw [b1],
    show ε.at_ rData cSeq = .ofNat (D + cSeq) by show UInt64.ofNat (ε.base rData + _) = _; rw [bd], bytes_word,
    show dg4 ε.gave = dgOf g (.ofNat (A 1 + aKey)) by
      refine (dg4_congr fun j hj => ?_)
      obtain ⟨x, hx⟩ := acctw (i := 1) (o := aKey + 8 * j) (by decide) (by simp only [aKey]; omega)
      have f := K1.fact (fk j hj).2
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old b2 hx] at f
      rw [ofNat_add, Nat.add_assoc, wAt_load F hx, f]; rfl] at place
  rw [rest] at rr
  obtain ⟨n1, d1, e1⟩ := rr.called_claim (b := exitRootF) rfl
  have Z1 : Shows v (.ofNat (A 0)) (.ofNat D) (.ofNat (A 2 + aKey)) := by
    refine ⟨nv (xVault, 1) (by simp [claimPs]), nv (dataAt, rData) (by simp [claimPs]), tv, ?_, ?_, ?_, ?_⟩
    · rw [lit_toNat (by omega)]; omega
    · rw [lit_toNat (by omega)]; omega
    · have cp : aKey = 8 := rfl
      have := far_off (A := .ofNat (A 2)) (by rw [lit_toNat (by omega)]; omega) aKey 32 (by decide)
      rwa [ofNat_add] at this
    · rw [lit_toNat (by simp only [aKey]; omega)]; simp only [aKey]; omega
  obtain ⟨ku, eu⟩ := claimRoot_ok T.tidy H F Kv Z1 (by omega) (by omega) hix e1
  have inH : ∀ {a b : GuestMem}, Keeps rootW a b → Keeps [(heap, 32768)] a b := fun k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have : ∀ w ∈ rootW, heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
    exact this w hw⟩
  have Ku := Kv.trans (inH ku)
  have dgA : ∀ {m : GuestMem}, Keeps [(heap, 32768)] g m → ∀ (i o : Nat), i < 4 → o + 32 ≤ 10328 → dgOf m (.ofNat (A i + o)) = dgOf g (.ofNat (A i + o)) := fun k i o hi ho => by
    have := ai i hi
    exact k.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)
  rw [dgA Kv 2 aKey (by decide) (by decide)] at eu
  have offp : ∀ x ∈ claimPs who, Off rootW x.1 8 ∧ x.1 < 2 ^ 64 := by
    intro x hx; simp only [claimPs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  have nu : ∀ x ∈ claimPs who, heap ≤ x.1 ∧ wd u x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx =>
    ⟨(ps x hx).1, by rw [ku.wd Kv.flat (offp x hx).2 (offp x hx).1]; exact nv x hx⟩
  have ours : ∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y := fun j hj x hx y hy => by
    have := K1.fact (fk j hj).1
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b2 hx, old bp hy] at this
  have tu : TagSame g u := (tag_run K1 m0 e0 (by rcases hw with rfl | rfl <;> decide +kernel)).trans (tag_off ku Kv.flat (by decide +kernel))
  -- To whom.
  have pb : wd u xBatch = some (.ofNat (A 1)) := (nu (xBatch, 2) (by simp [claimPs])).2
  have cs : sf bExits = 128 := rfl
  obtain ⟨n2, d2, e2⟩ := (show Runs S statements [.unless rootTest settlerPart] u m from r2).single
  rcases unless_ok e2 with ⟨t, rfl⟩ | ⟨t, e2⟩
  · refine ⟨_, ix, _, ⟨Ku, nu, R, G, hix, small, ours, place, .inl ⟨rfl, named⟩, tu, ?_⟩, rlast⟩
    obtain ⟨z, h1, h2⟩ := eq_held t
    cases h2
    obtain ⟨x, y, h1, h2, z1⟩ := bin_some h1
    obtain ⟨x0, x1, h3, h4, rfl⟩ := bin_some h1
    obtain ⟨x2, x3, h5, h6, rfl⟩ := bin_some h2
    obtain ⟨a0, c0, p0, q0, rfl⟩ := bin_some h3
    obtain ⟨a1, c1, p1, q1, rfl⟩ := bin_some h4
    obtain ⟨a2, c2, p2, q2, rfl⟩ := bin_some h5
    obtain ⟨a3, c3, p3, q3, rfl⟩ := bin_some h6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_or z1.symm
    rw [← eu, ← dgA Ku 1 (sf bExits) (by decide) (by decide)]
    refine dg4_congr fun j hj => ?_
    have go : ∀ x, (w8 (lit xNode) (8 * j)).val m = some x → (w8 (at_ xBatch) (sf bExits + 8 * j)).val m = some x → wAt m (.ofNat xNode + .ofNat (8 * j)) = wAt m (.ofNat (A 1 + sf bExits) + .ofNat (8 * j)) := fun x h1 h2 => by
      rw [w8, ld_at pb, off_nat (by omega), ofNat_add] at h2
      have h1 : m.load .b8 (UInt64.ofNat xNode + off (.ofNat (8 * j))) = some x := h1
      rw [off_nat (by omega)] at h1
      rw [ofNat_add (A 1 + sf bExits), Nat.add_assoc, wAt_load Ku.flat h1, wAt_load Ku.flat h2]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact go _ p0 q0
    · exact go _ p1 q1
    · exact go _ p2 q2
    · exact go _ p3 q3
  · have R3 : Roomy 2592 u := by
      obtain ⟨w1, i1, i2⟩ := all_ok e2
      obtain ⟨w2, i1, i3⟩ := all_ok i1
      obtain ⟨w3, i4, i5⟩ := all_ok i3
      obtain ⟨w4, i6, i7⟩ := all_ok i5
      obtain ⟨-, -, -, q1⟩ := put_ok Ku.flat i1
      obtain ⟨-, -, -, q2⟩ := put_ok q1.flat i4
      obtain ⟨-, -, -, q3⟩ := put_ok q2.flat i6
      obtain ⟨x, -, l4, q4⟩ := put_ok q3.flat i7
      have l4 : wd w1 (heap + 2584) = some x := l4
      exact ((((roomy_of q4.flat (o := 2584) (by decide) l4).back q4).back q3).back q2).back q1
    obtain ⟨st, says⟩ := settle_is hw
    obtain ⟨o, ho, ε2, v2, eb2, e02, K2, -, rr2⟩ := ran_on T W q Ku.flat (fun i hi => by
      have := ai i hi; rw [Ku.wd F (by simp only [aLen]; omega) (off_heap (by omega))]; exact W.walk.len i hi) nu st ⟨_, _, _, e2, rfl⟩
    cases List.mem_singleton.1 ho
    have b2' : ε2.base 2 = A 1 := by rw [eb2]; exact base_acct (i := 1) (by decide)
    have b3' : ε2.base 3 = A 2 := by rw [eb2]; exact base_acct (i := 2) (by decide)
    have acctu : ∀ {i o : Nat} {x : UInt64}, i < 4 → o + 8 ≤ 10328 → wd g (A i + o) = some x → wd u (A i + o) = some x := fun hi ho e => by
      have := ai _ hi; rw [Ku.wd F (by omega) (off_heap (by omega))]; exact e
    have old2 : ∀ {r o a : Nat} {x : UInt64}, ε2.base r = a → wd u (a + o) = some x → (V.old .b8 r o).val ε2 = x := fun hb e => by
      show (ε2.g0.load _ (.ofNat (ε2.base _ + _))).getD 0 = _; rw [hb, e02, show u.load _ _ = _ from e]; rfl
    have word2 : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 2592 → Sym.look .b8 0 (p - heap) (settleOut who).sym.cells = some v → wd v2 p = some (v.val ε2) :=
      fun a b l => K2.heap_word m0 (by rw [e02]; exact R3) (by decide) a b l
    simp only [settleSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at says
    obtain ⟨⟨⟨⟨hb, pab⟩, rb⟩, tb⟩, sb⟩ := says
    rw [rb] at rr2
    have Km : Keeps [(heap, 32768)] u v2 := by rw [← e02]; exact K2.only_heap (by simpa [List.all_eq_true] using hb)
    obtain ⟨u3, r3, r4⟩ := Runs.cut (a := [.call 9]) (b := [sameRoot]) rr2
    obtain ⟨n3, d3, e3⟩ := r3.called_claim (b := exitRootF) rfl
    have nv2 : ∀ x ∈ claimPs who, wd v2 x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
      rw [word2 (p := x.1) (ps x hx).1 (by have := (ps x hx).2; omega) (pab x hx)]; show some (UInt64.ofNat (ε2.base x.2 + 0)) = _; rw [eb2]; rfl
    have Kv2 := Ku.trans Km
    have Z2 : Shows v2 (.ofNat (A 0)) (.ofNat D) (.ofNat cKeyAt) :=
      ⟨nv2 (xVault, 1) (by simp [claimPs]), nv2 (dataAt, rData) (by simp [claimPs]), by rw [word2 (p := xTo) (by decide) (by decide) tb]; rfl, Z1.farV, Z1.farD, by decide, by decide⟩
    obtain ⟨k3, e3⟩ := claimRoot_ok T.tidy H F Kv2 Z2 (by omega) (by omega) hix e3
    have text : dgOf v2 (.ofNat cKeyAt) = whoever := by
      refine dgOf_load Kv2.flat (x := textAt) fun j hj => ?_
      have cc : cKeyAt = 12884904448 := rfl
      have := word2 (p := cKeyAt + 8 * j) (by omega) (by omega) (v := .lit (textAt j)) (by rw [show cKeyAt + 8 * j - heap = cKeyAt - heap + 8 * j by omega]; exact (sb j hj).1)
      rw [ofNat_add]; exact this
    rw [text] at e3
    obtain ⟨n4, d4, e4⟩ := r4.single
    obtain ⟨rfl, sm⟩ := same_words e4
    have Km3 := Kv2.trans (inH k3)
    refine ⟨_, ix, _, ⟨Km3, fun x hx => ⟨(ps x hx).1, ?_⟩, R, G, hix, small, ours, place, .inr ⟨rfl, ?_⟩,
        (tu.trans (tag_run K2 m0 e02 (by rcases hw with rfl | rfl <;> decide +kernel))).trans (tag_off k3 Kv2.flat (by decide +kernel)), ?_⟩, rlast⟩
    · rw [k3.wd Kv2.flat (offp x hx).2 (offp x hx).1]; exact nv2 x hx
    · refine dg4_congr fun j hj => ?_
      obtain ⟨x, hx⟩ := acctw (i := 1) (o := sf bSettler + 8 * j) (by decide) (by simp only [sf, aData, bSettler]; omega)
      obtain ⟨y, hy⟩ := acctw (i := 2) (o := aKey + 8 * j) (by decide) (by simp only [aKey]; omega)
      have f := K2.fact (sb j hj).2
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old2 b2' (acctu (by decide) (by simp only [sf, aData, bSettler]; omega) hx), old2 b3' (acctu (by decide) (by simp only [aKey]; omega) hy)] at f
      rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc, wAt_load F hx, wAt_load F hy, f]
    · rw [← e3, ← dgA Km3 1 (sf bExits) (by decide) (by decide)]
      refine dg4_congr fun j hj => ?_
      obtain ⟨x, h1, h2⟩ := sm j hj
      have pb : wd _ xBatch = some (.ofNat (A 1)) := (k3.wd Kv2.flat (by decide) (by decide)).trans (nv2 (xBatch, 2) (by simp [claimPs]))
      rw [w8, ld_at pb, off_nat (by simp only [sf, aData, bExits]; omega), ofNat_add] at h2
      have h1 : GuestMem.load _ .b8 (UInt64.ofNat xNode + off (.ofNat (0 + 8 * j))) = some x := h1
      rw [Nat.zero_add, off_nat (by omega), ofNat_add] at h1
      rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load Km3.flat h1, wAt_load Km3.flat h2]
end
end Life

namespace Life

/-! ## The exit's bit -/

/-- Whether the record at `a` says that its exit `j` is claimed. -/
def taken (g : GuestMem) (a j : Nat) : Bool := ((memOf g).byte (.ofNat (a + (sf bClaimed + j / 8)))).toNat.testBit (j % 8)

theorem low_one (v : UInt64) : lowOf .b1 v = v.toUInt8.toUInt64 := by
  have z : zero8.size = 8 := rfl
  simp only [lowOf, wordOf, writeBytesLE, get!_set!, z, UInt64.toNat_zero]; simp
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_mod, show (256 : UInt64).toNat = 2 ^ 8 from rfl, Nat.mod_mod]

section
variable {S : Runtime} {m m' : GuestMem} {D a : Nat} {ix : UInt64}

theorem bit_ok (F : Flat m) (pb : wd m xBatch = some (.ofNat a)) (pd : wd m dataAt = some (.ofNat D)) (ha : input ≤ a ∧ a < 2 ^ 41) (hix : m.load .b4 (.ofNat (D + cIndex)) = some ix)
    (small : ix.toNat < 256) (r : Runs S statements (exitTaken.list.take 3) m m') : Keeps [(a + (sf bClaimed + ix.toNat / 8), 1)] m m' ∧ taken m a ix.toNat = false ∧
      ((memOf m').byte (.ofNat (a + (sf bClaimed + ix.toNat / 8)))).toNat = ((memOf m).byte (.ofNat (a + (sf bClaimed + ix.toNat / 8)))).toNat ||| 2 ^ (ix.toNat % 8) := by
  let place : E := at_ xBatch + .bin .rsh (w4 ixd cIndex) 3
  let nth : E := .bin .and (w4 ixd cIndex) 7
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := [must 275 (Kit.eq (.bin .and (.bin .rsh (w1 place (sf bClaimed)) nth) 1) 0)]) r
  obtain ⟨u2, r2, r3⟩ := Runs.cut (a := [same 276 32 (at_ xSponsor) (at_ xBatch) aKey (sf bPayer)]) r
  obtain ⟨n1, d1, e1⟩ := r1.single
  obtain ⟨t, rfl⟩ := must_ok e1
  obtain ⟨n2, d2, e2⟩ := r2.single
  obtain ⟨rfl, -⟩ := same_words e2
  obtain ⟨n3, d3, e3⟩ := (show Runs S statements [.st .b1 place (sf bClaimed) (.bin .or (w1 place (sf bClaimed)) (.bin .lsh 1 nth))] _ _ from r3).single
  have cs : sf bClaimed = 232 := rfl
  have ci : cIndex = 9 := rfl
  have iv : (w4 ixd cIndex).val u2 = some ix := by rw [w4, show ixd = at_ dataAt from rfl, ld_at pd, off_nat (by decide), ofNat_add, hix]
  have pv : place.val u2 = some (.ofNat (a + ix.toNat / 8)) := by
    show ((at_ xBatch).val u2).bind (fun x => (((w4 ixd cIndex).val u2).bind fun i => some (i >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, pb, iv]
    have : ix >>> ((3 : UInt64) &&& 63) = .ofNat (ix.toNat / 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
    simp only [Option.bind_some, Option.map_some, this, ofNat_add]
  have nv : nth.val u2 = some (ix &&& 7) := by
    show ((w4 ixd cIndex).val u2).bind (fun i => some (i &&& 7)) = _; rw [iv]; rfl
  have n7 : (ix &&& 7).toNat = ix.toNat % 8 := by rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have n6 : (ix &&& 7 &&& 63).toNat % 64 = ix.toNat % 8 := by
    rw [UInt64.toNat_and, n7, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have pt : UInt64.ofNat (a + ix.toNat / 8) + off (.ofNat (sf bClaimed)) = .ofNat (a + (sf bClaimed + ix.toNat / 8)) := by
    rw [off_nat (by decide), ofNat_add]; exact congrArg _ (by omega)
  obtain ⟨z, h1, h2⟩ := eq_held t
  cases h2
  obtain ⟨y, o, h1, h2, z1⟩ := bin_some h1
  cases h2
  obtain ⟨x, k, hx, hk, rfl⟩ := bin_some h1
  rw [nv] at hk; cases hk
  have lx : u2.load .b1 (.ofNat (a + (sf bClaimed + ix.toNat / 8))) = some x := by
    simp only [w1, E.val, pv, Option.bind_some, pt] at hx; exact hx
  have xb := (load_some F lx).2
  have xb : x = ((memOf u2).byte (.ofNat (a + (sf bClaimed + ix.toNat / 8)))).toUInt64 := xb
  have xn : x.toNat = ((memOf u2).byte (.ofNat (a + (sf bClaimed + ix.toNat / 8)))).toNat := by rw [xb, UInt8.toNat_toUInt64]
  have e3 := Res.of_ok e3
  simp only [E.val, w1, pv, nv, Option.bind_some, pt, lx, Option.map_some] at e3
  have ka := store_keeps F e3
  rw [lit_toNat (by omega)] at ka
  refine ⟨ka, ?_, ?_⟩
  · unfold taken
    rw [← xn, Nat.testBit_eq_decide_div_mod_eq]
    have := congrArg UInt64.toNat z1
    have w : (UInt64.ofNat 0).toNat = x.toNat / 2 ^ (ix.toNat % 8) % 2 := by
      rw [this]; show ((x >>> (ix &&& 7 &&& 63)) &&& 1).toNat = _
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, n6, Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have w : 0 = x.toNat / 2 ^ (ix.toNat % 8) % 2 := w
    rw [← w]; rfl
  · have l := (load_some ka.flat (store_load_low F e3)).2
    rw [low_one] at l
    have l := congrArg UInt64.toNat l
    rw [show wordOf (memOf m').byte _ .b1 = ((memOf m').byte (.ofNat (a + (sf bClaimed + ix.toNat / 8)))).toUInt64 from rfl, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at l
    rw [← l, ← xn]
    show ((x ||| 1 <<< (ix &&& 7 &&& 63)).toUInt8).toNat = _
    have b8 : 2 ^ (ix.toNat % 8) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
    have x8 : x.toNat < 2 ^ 8 := by rw [xn]; exact UInt8.toNat_lt _
    rw [UInt64.toNat_toUInt8, UInt64.toNat_or, UInt64.toNat_shiftLeft, n6, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (show 2 ^ (ix.toNat % 8) < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow x8 b8)

theorem taken_set {i j : Nat} (h : ((memOf m').byte (.ofNat (a + (sf bClaimed + i / 8)))).toNat = ((memOf m).byte (.ofNat (a + (sf bClaimed + i / 8)))).toNat ||| 2 ^ (i % 8))
    (o : j / 8 ≠ i / 8 → (memOf m').byte (.ofNat (a + (sf bClaimed + j / 8))) = (memOf m).byte (.ofNat (a + (sf bClaimed + j / 8)))) : taken m' a j = (taken m a j || decide (j = i)) := by
  unfold taken
  by_cases c : j / 8 = i / 8
  · rw [c, h, Nat.testBit_or, Nat.testBit_two_pow]
    congr 1
    by_cases q : j = i
    · subst q; simp
    · have : i % 8 ≠ j % 8 := by omega
      simp [q, this]
  · rw [o c]; have : j ≠ i := fun q => c (by rw [q])
    simp [this]
end

/-! ## What it pays -/

def payText : List Stm := exitTaken.list.drop 3 ++ claim.list.drop 15
def payOuts (who : Nat → Nat) : List After := (through (regions 4 who) statements [] 400 20 ⟨noted (claimPs who), [], payText⟩).getD []

def asked : V := .old .b8 rData cAmount
/-- Written outside the heap: of the batch's record what is left, and of the vault and the recipient what is not looked at here. -/
def payCell : Cell → Bool
  | .word w r o _ => (r == 0 && decide (o + size w ≤ 32768)) || ((r == 1 || r == 3) && decide (o + size w ≤ 10328)) || (r == 2 && size w == 8 && o == sf bLeft)
  | .gone r o n => r == 0 && decide (o + n ≤ 32768)
  | .tail .. => false

def paySays (o : After) : Bool :=
  keeps o.sym 1 fields && o.rest = [] && Sym.look .b1 1 (aData + vFrozen) o.sym.cells = some (.old .b1 1 (aData + vFrozen)) &&
  Sym.look .b8 1 (aData + vClaimed) o.sym.cells = some (.bin .add (was 1 vClaimed) asked) && Sym.look .b8 1 aLamports o.sym.cells = some (.bin .sub (lam 1) asked) &&
  [⟨.le, asked, was 2 bLeft, true⟩, ⟨.le, asked, .bin .sub most (was 1 vClaimed), true⟩, ⟨.le, asked, lam 1, true⟩, ⟨.le, asked, .bin .sub most (lam 3), true⟩].all (fun f : Fact => [f] ∈ o.sym.facts)

/-- The record stays; or it is closed, when nothing is left. -/
def staysSays (o : After) : Bool :=
  o.sym.cells.all payCell && Sym.look .b8 2 (sf bLeft) o.sym.cells = some (.bin .sub (was 2 bLeft) asked) && Sym.look .b8 3 aLamports o.sym.cells = some (.bin .add (lam 3) asked)
def goesSays (o : After) (toHas : V) : Bool :=
  [⟨.ne, .bin .sub (was 2 bLeft) asked, .lit 0, false⟩] ∈ o.sym.facts && Sym.look .b8 3 aLamports o.sym.cells = some toHas &&
  Sym.look .b8 2 aLamports o.sym.cells = some (.lit 0) && Sym.look .b8 2 aLen o.sym.cells = some (.lit 0) && (List.range 4).all fun j => Sym.look .b8 2 (aOwner + 8 * j) o.sym.cells = some (.lit 0)

def paysSay (l : List After) (toHas : V) : Bool := match l with
  | [a, b] => paySays a && staysSays a && paySays b && goesSays b toHas
  | _ => false

theorem pay_is {who : Nat → Nat} (hw : who = id ∨ who = payerToo) : through (regions 4 who) statements [] 400 20 ⟨noted (claimPs who), [], payText⟩ = some (payOuts who) ∧
    ∃ t, paysSay (payOuts who) t = true ∧ (t = .bin .add (lam 3) asked ∨ t = .bin .add (.bin .add (lam 3) asked) (lam 2) ∧ ∀ o ∈ (payOuts who).drop 1, [⟨.le, lam 2, .bin .sub most (.bin .add (lam 3) asked), true⟩] ∈ o.sym.facts) := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, .bin .add (lam 3) asked, by decide +kernel, .inl rfl⟩
  · exact ⟨by decide +kernel, .bin .add (.bin .add (lam 3) asked) (lam 2), by decide +kernel, .inr ⟨rfl, by decide +kernel⟩⟩

/-! ## The claim -/

/-- What the vault's account says was claimed: the lamports of the port's claimed exits. -/
structure Paid (P : Port) (g : GuestMem) (a : Nat) : Prop where
  claimed : ∃ x, dw g a vClaimed = some x ∧ x.toNat = gone P.v.exits 0 P.v.claimed

/-- The exits of a batch as the port has them. -/
def flows (es : List Exit) : List (Dg × Nat) := es.map fun e => (e.to, e.n.toNat)

/-- The account at `a` is the record of the batch `seq` of the vault `vault`, whose exits are `es` and are the port's from number `first` on: it has the root of the tree over them, a bit for each that
is claimed, and what the others amount to. -/
structure IsBatch (K : List UInt8 → Nat → UInt64) (P : Port) (g : GuestMem) (a : Nat) (vault : Dg) (seq : UInt64) (first : Nat) (es : List Exit) : Prop where
  few : es.length ≤ 256
  run : ∀ (j : Nat) (e : Exit), es[j]? = some e → P.v.exits[first + j]? = some (e.to, e.n.toNat)
  root : dgOf g (.ofNat (a + sf bExits)) = treeRoot (nodeH K) 8 (leaves K vault seq es)
  bits : ∀ j, j < es.length → (taken g a j = true ↔ first + j ∈ P.v.claimed)
  left : ∃ x, wd g (a + sf bLeft) = some x ∧ x.toNat = still (flows es) first P.v.claimed

/-- The account at `a` is nobody's any more. -/
structure Closed (g : GuestMem) (a : Nat) : Prop where
  lamports : wd g (a + aLamports) = some 0
  len : wd g (a + aLen) = some 0
  owner : ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0

/-- The siblings that a claim shows. -/
def sibsOf (g : GuestMem) (D : Nat) : List Dg := (List.range 8).map fun l => dgOf g (.ofNat (D + (cPath + 32 * l)))

/-- The port after its exit `i` was claimed, of `n` lamports. -/
def claimedPort (P : Port) (i n : Nat) : Port := ⟨{ P.v with claimed := i :: P.v.claimed, lamports := P.v.lamports - n }, P.sent, P.window, P.gap⟩

theorem rich_exit {v : Vault} (k : Kept' v) {i n : Nat} {to : Dg} (is : v.exits[i]? = some (to, n)) (fresh : i ∉ v.claimed) : n ≤ v.lamports := by
  have h0 := still_ge fresh v.exits 0 (Nat.zero_le _) is
  have h1 := gone_still v.exits 0 v.claimed
  have h2 := k.sum
  have h3 : amt v.exits + v.left ≤ amt (v.deposits.take v.inbox) := k.covered
  have h4 := gone_still v.untaken v.inbox v.reclaimed
  have h5 : amt (v.deposits.take v.inbox) + amt v.untaken = amt v.deposits := amt_take_drop v.deposits v.inbox
  omega

/-- **A claim is the model's.** `hrec` says what a record of this program is at the address of a batch's number: that batch's, whose exits the port has. Then two different things that were hashed have one
digest (`Collides`: among the blocks of the batch's tree and of the path shown), or the exit shown is the port's, was not claimed, and is now: its lamports go from the vault to the recipient,
who is the one that it names, or for an exit to whoever settled (`whoever`) the one that the record has for that and no other: nobody is paid at that name. The record then says so, or, with nothing left in it, is closed. The record is this program's, at the address
of the batch whose number the claim has. Even on the collision branch the path at the decoded index `i`,
for the recipient key or the settler marker, reaches the root stored in that record. -/
theorem claim_acts {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (hK : Hashes S K)
    {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (h : claim.eval S statements (n + 1) d g = .ok g')
    {who : Nat → Nat} (hw : who = id ∨ who = payerToo) (q : Same 4 A who) {P : Port} {rent now : Nat} (hV : Held P rent g (A 0)) (hP : Paid P g (A 0)) (k : Kept' P.v)
    {first : Nat} {es : List Exit}
    (hrec : (∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 1 + aKey))) →
      IsBatch K P g (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es) :
    c = 4 ∧ ∃ i to, ((IsBatch K P g (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∧
        g.load .b4 (.ofNat (D + cIndex)) = some (.ofNat i) ∧ i < 256 ∧
        to ∈ [dgOf g (.ofNat (A 2 + aKey)), whoever] ∧
        claimRoot K g (A 0) D i to = dgOf g (.ofNat (A 1 + sf bExits))) ∧
        (∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) ∧
        Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 1 + aKey))) ∧
        i = ((g.load .b4 (.ofNat (D + cIndex))).getD 0).toNat) ∧
      (to = dgOf g (.ofNat (A 2 + aKey)) ∧ to ≠ whoever ∨ to = whoever ∧ dgOf g (.ofNat (A 1 + sf bSettler)) = dgOf g (.ofNat (A 2 + aKey))) ∧
      (Collides K (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) es (sibsOf g D) i (claimExit g D to) ∨
        ∃ m, P.v.exits[first + i]? = some (to, m) ∧ (i < es.length ∧ first + i ∉ P.v.claimed) ∧ Acts H Q N vault now P [(to, m)] (claimedPort P (first + i) m) ∧
          Held (claimedPort P (first + i) m) rent g' (A 0) ∧ Paid (claimedPort P (first + i) m) g' (A 0) ∧
          (IsBatch K (claimedPort P (first + i) m) g' (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∧ (∀ j, j < 4 → wd g' (A 1 + (aOwner + 8 * j)) = wd g (A 1 + (aOwner + 8 * j))) ∨
            Closed g' (A 1) ∧ still (flows es) first (claimedPort P (first + i) m).v.claimed = 0) ∧
          TagSame g g' ∧ ∃ y y', wd g (A 2 + aLamports) = some y ∧ wd g' (A 2 + aLamports) = some y' ∧ y.toNat + m ≤ y'.toNat) := by
  have c4 : c = 4 := count_first (N := 4) B (by decide) h
  subst c4
  refine ⟨rfl, ?_⟩
  have W := B.walked
  have F := B.flat
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ai : ∀ i, i < 4 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have := W.walk.low i hi; have t := W.walk.top i hi; simp only [span, aData, growth] at t; omega
  have a0 := ai 0 (by decide); have a1 := ai 1 (by decide); have a2 := ai 2 (by decide)
  obtain ⟨m, ix, to, Z, r⟩ := claim_looks T hK B hw q (Runs.list (Runs.one h))
  have E := hrec Z.ours Z.place
  have names : to ∈ [dgOf g (.ofNat (A 2 + aKey)), whoever] := by
    rcases Z.whom with ⟨eq, -⟩ | ⟨eq, -⟩
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr eq)
  have decoded : g.load .b4 (.ofNat (D + cIndex)) = some (.ofNat ix.toNat) := by
    rw [UInt64.ofNat_toNat, Z.index]
  refine ⟨ix.toNat, to, ⟨⟨E, decoded, Z.small, names, Z.root⟩, Z.ours, Z.place, by rw [Z.index]; rfl⟩, Z.whom, ?_⟩
  have shown := exit_shown (K := K) (vault := dgOf g (.ofNat (A 0 + aKey))) (seq := wAt g (.ofNat (D + cSeq))) (es := es) (sibs := sibsOf g D) (i := ix.toNat) (e := claimExit g D to) (by simp [sibsOf]) Z.small
    (Z.root.trans E.root)
  refine shown.imp id fun is => ?_
  have lt : ix.toNat < es.length := (List.getElem?_eq_some_iff.1 is).1
  -- The bit.
  obtain ⟨m1, rb, rp⟩ := Runs.cut (a := [exitTaken]) (b := claim.list.drop 15) r
  obtain ⟨m2, rb, rq⟩ := Runs.cut (a := exitTaken.list.take 3) (b := exitTaken.list.drop 3) (Runs.list rb)
  have pay : Runs S statements payText m2 g' := rq.join rp
  have Fm := Z.keeps.flat
  have note := fun x hx => (Z.notes x hx).2
  obtain ⟨kb, bit0, bit1⟩ := bit_ok (D := D) (a := A 1) Fm (note (xBatch, 2) (by simp [claimPs])) (note (dataAt, rData) (by simp [claimPs])) (by omega)
    (by rw [Z.keeps.load F (by rw [lit_toNat (by simp only [cIndex]; omega)]; exact off_heap (by omega))]; exact Z.index) Z.small rb
  have sc : sf bClaimed = 232 := rfl
  have sl : sf bLeft = 224 := rfl
  have se : sf bExits = 128 := rfl
  have small := Z.small
  have ap : ∀ i, i = 0 ∨ i = 2 → A i + 10328 ≤ A 1 ∨ A 1 + 10328 ≤ A i := fun i hi => by
    have w : ∀ j, j = 0 ∨ j = 1 ∨ j = 2 → who j = j := fun j hj => by rcases hw with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rfl
    have ne := q.apart i 1 (by omega) (by decide) (w i (by omega)) (w 1 (by omega)) (by omega)
    have := W.walk.apart i 1 (by omega) (by decide)
    simp only [span, aData, growth] at this; omega
  -- Bytes from the start to after the bit.
  have K2 : Keeps [(heap, 32768), (A 1 + (232 + ix.toNat / 8), 1)] g m2 := (Z.keeps.mono (by simp)).trans (kb.mono (by simp [sc]))
  have K2w : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 41 → (p + size w ≤ A 1 + 232 ∨ A 1 + 264 ≤ p) → m2.load w (.ofNat p) = g.load w (.ofNat p) := fun {w p} h1 h2 h3 =>
    K2.load F (by
      rw [lit_toNat (by omega)]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> omega)
  have there : ∀ {w : MemWidth} {i o : Nat}, i < 4 → o + size w ≤ 10328 → ∃ x, g.load w (.ofNat (A i + o)) = some x := fun hi ho => by
    have := ai _ hi; exact Z.given.load F (by omega) (by omega)
  have o02 : ∀ {w : MemWidth} {i o : Nat}, i = 0 ∨ i = 2 → o + size w ≤ 10328 → m2.load w (.ofNat (A i + o)) = g.load w (.ofNat (A i + o)) := fun {w i o} hi ho => by
    have := ai i (by omega); have := ap i hi; exact K2w (by omega) (by omega) (by omega)
  have o1 : ∀ {w : MemWidth} {o : Nat}, o + size w ≤ 232 → m2.load w (.ofNat (A 1 + o)) = g.load w (.ofNat (A 1 + o)) := fun ho => K2w (by omega) (by omega) (by omega)
  -- The payment.
  obtain ⟨pi, toHas, says, more⟩ := pay_is hw
  obtain ⟨o, ho, ε, u, eb, e0, Kp, -, rr⟩ := ran_on T W q kb.flat (fun i hi => by
      have := ai i hi
      by_cases z : i = 0 ∨ i = 2
      · rw [wd, o02 z (by decide)]; exact W.walk.len i hi
      · rcases (by omega : i = 1 ∨ i = 3) with rfl | rfl
        · rw [wd, o1 (by decide)]; exact W.walk.len 1 hi
        · have t := W.walk.apart 3 1 (by decide) (by decide)
          simp only [span, aData, growth] at t
          have cl : aLen = 80 := rfl
          refine (K2w (w := .b8) (by omega) (by omega) ?_).trans (W.walk.len 3 hi)
          simp only [size]; omega)
    (fun x hx => ⟨(Z.notes x hx).1, by
      rw [kb.wd Fm ?_ ?_]; exact note x hx
      · simp only [claimPs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
      · intro w hw'; cases List.mem_singleton.1 hw'
        have : x.1 + 8 ≤ heap + 32768 := by
          simp only [claimPs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
        dsimp only; omega⟩) pi pay
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have mem : 1 ∈ regions 4 who ∧ 2 ∈ regions 4 who ∧ 3 ∈ regions 4 who := by rcases hw with rfl | rfl <;> decide
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → m2.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have after : ∀ {w : MemWidth} {r o' a : Nat} {v : V} {y : UInt64}, r ∈ regions 4 who → ε.base r = a → o' + size w ≤ room r → Sym.look w r o' o.sym.cells = some v → m2.load w (.ofNat (a + o')) = some y →
      u.load w (.ofNat (a + o')) = some (v.val ε) := fun hr hb ho hl e => by
    have := Kp.field hr ho hl (y := _) (by rw [e0]; show m2.load _ (.ofNat (ε.base _ + _)) = _; rw [hb]; exact e)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) hb] at this
  have tag : TagSame g u := (Z.tag.trans (tag_off kb Fm (tag_input fun w hw' => by cases List.mem_singleton.1 hw'; dsimp only; omega))).trans
    (tag_run Kp List.mem_cons_self e0 (by
      have : (payOuts who).all tagFree = true := by rcases hw with rfl | rfl <;> decide +kernel
      exact List.all_eq_true.mp this o ho))
  -- The words.
  obtain ⟨ya, ha⟩ := Z.given.load F (w := .b8) (p := D + cAmount) (by omega) (by simp only [cAmount, size]; omega)
  have am : wAt g (.ofNat (D + cAmount)) = ya := wAt_load F ha
  have va : asked.val ε = ya := old bd ((K2w (by omega) (by simp only [cAmount]; omega) (by simp only [cAmount]; omega)).trans ha)
  obtain ⟨xc, c1, c2⟩ := hP.claimed
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  obtain ⟨xl, l1, l2⟩ := E.left
  obtain ⟨yp, hp⟩ := there (w := .b8) (i := 2) (o := aLamports) (by decide) (by decide)
  have c1' : m2.load .b8 (.ofNat (A 0 + (aData + vClaimed))) = some xc := (o02 (.inl rfl) (by decide)).trans c1
  have v1' : m2.load .b8 (.ofNat (A 0 + aLamports)) = some lv := (o02 (.inl rfl) (by decide)).trans v1
  have l1' : m2.load .b8 (.ofNat (A 1 + sf bLeft)) = some xl := (o1 (by decide)).trans l1
  have hp' : m2.load .b8 (.ofNat (A 2 + aLamports)) = some yp := (o02 (.inr rfl) (by decide)).trans hp
  have vc : (was 1 vClaimed).val ε = xc := old b1 c1'
  have vl : (lam 1).val ε = lv := old b1 v1'
  have vb : (was 2 bLeft).val ε = xl := old b2 l1'
  have vp : (lam 3).val ε = yp := old b3 hp'
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := xc.toNat_lt; have := yp.toNat_lt; have := ya.toNat_lt; have := xl.toNat_lt
  -- The exit is the port's.
  have few := E.few
  have run := E.run ix.toNat _ is
  have en : (claimExit g D to).n.toNat = ya.toNat := congrArg UInt64.toNat am
  rw [en] at run
  have run : P.v.exits[first + ix.toNat]? = some (to, ya.toNat) := run
  have in_g : ∀ j, j < 256 → taken m (A 1) j = taken g (A 1) j := fun j hj => by
    unfold taken
    have away : ¬ In [(heap, 32768)] (UInt64.ofNat (A 1 + (sf bClaimed + j / 8))).toNat := fun ⟨w, hw', p1, p2⟩ => by
      cases List.mem_singleton.1 hw'
      rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
    rw [Z.keeps.byte _ away]
  have same_bit : ∀ j, j < es.length → taken m2 (A 1) j = (taken g (A 1) j || decide (j = ix.toNat)) := fun j hj => by
    have away : j / 8 ≠ ix.toNat / 8 → ¬ In [(A 1 + (sf bClaimed + ix.toNat / 8), 1)] (UInt64.ofNat (A 1 + (sf bClaimed + j / 8))).toNat := fun ne ⟨w, hw', p1, p2⟩ => by
      cases List.mem_singleton.1 hw'
      rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
    rw [taken_set bit1 fun ne => kb.byte _ (away ne), in_g j (by omega)]
  have fresh : first + ix.toNat ∉ P.v.claimed := fun x => by
    have := (E.bits _ lt).2 x
    rw [← in_g _ small, bit0] at this; cases this
  have rich := rich_exit k run fresh
  have grow : gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed) = gone P.v.exits 0 P.v.claimed + ya.toNat := gone_cons fresh _ _ (Nat.zero_le _) run
  have less : still (flows es) first ((first + ix.toNat) :: P.v.claimed) + ya.toNat = still (flows es) first P.v.claimed := by
    have h1 : (flows es)[first + ix.toNat - first]? = some (to, ya.toNat) := by
      rw [Nat.add_sub_cancel_left, flows, List.getElem?_map, is, Option.map_some, en]; rfl
    have h2 := gone_cons fresh (flows es) first (Nat.le_add_right _ _) h1
    have h3 := gone_still (flows es) first P.v.claimed
    have h4 := gone_still (flows es) first ((first + ix.toNat) :: P.v.claimed)
    omega
  -- What both ways have.
  have both : paySays o = true → g' = u ∧ ya.toNat ≤ xl.toNat ∧ yp.toNat + ya.toNat < 2 ^ 64 ∧ Held (claimedPort P (first + ix.toNat) ya.toNat) rent u (A 0) ∧ Paid (claimedPort P (first + ix.toNat) ya.toNat) u (A 0) := by
    intro says
    simp only [paySays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at says
    obtain ⟨⟨⟨⟨⟨kf, rest⟩, lf⟩, lc⟩, ll⟩, f1, f2, f3, f4⟩ := says
    rw [rest] at rr
    have g1 := Kp.fact f1; have g2 := Kp.fact f2; have g3 := Kp.fact f3; have g4 := Kp.fact f4
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g1 g2 g3 g4
    rw [va, vb] at g1
    rw [va, show (V.bin .sub most (was 1 vClaimed)).val ε = 0xffffffffffffffff - xc by show _ - V.val ε _ = _; rw [vc]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g2
    rw [va, vl] at g3
    rw [va, show (V.bin .sub most (lam 3)).val ε = 0xffffffffffffffff - yp by show _ - V.val ε _ = _; rw [vp]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g4
    have kw : ∀ o' ∈ fields, ∀ x, dw g (A 0) o' = some x → dw u (A 0) o' = some x := fun o' ho x e => by
      have small' : ∀ o' ∈ fields, aData + o' + 8 ≤ 10328 := by decide
      have := kept_word Kp mem.1 kf ho (x := x) (by rw [b1, e0]; exact (o02 (w := .b8) (.inl rfl) (small' o' ho)).trans e)
      rwa [b1] at this
    have go : ∀ {o' : Nat}, o' ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 0) o' = some x ∧ p x) → ∃ x, dw u (A 0) o' = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    refine ⟨rr, g1, by omega, ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, go (by decide) hV.reclaimed,
      go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ⟨_, after mem.1 b1 (by decide) ll v1', ?_⟩⟩,
      ⟨⟨_, after mem.1 b1 (by decide) lc c1', ?_⟩⟩⟩
    · have z := (o02 (w := .b1) (o := aData + vFrozen) (.inl rfl) (by decide)).trans hV.frozen
      exact (after mem.1 b1 (by decide) lf z).trans (congrArg some (old b1 z))
    · obtain ⟨x, hx, e⟩ := hV.root
      have : ∀ i, i < 4 → vState + 8 * i ∈ fields := by decide
      exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
    · show ((lam 1).val ε - asked.val ε).toNat = rent + (P.v.lamports - ya.toNat)
      rw [vl, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g3)]; omega
    · show ((was 1 vClaimed).val ε + asked.val ε).toNat = gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed)
      rw [vc, va, UInt64.toNat_add, grow]; omega
  have acts : Acts H Q N vault now P [(to, ya.toNat)] (claimedPort P (first + ix.toNat) ya.toNat) := .rest P _ _ (.claim P.v _ to _ run fresh rich) rfl rfl rfl
  have sum : yp.toNat + ya.toNat < 2 ^ 64 → (yp + ya).toNat = yp.toNat + ya.toNat := fun h => by rw [UInt64.toNat_add]; omega
  have cr : room 2 = 10328 ∧ room 3 = 10328 := ⟨rfl, rfl⟩
  unfold paysSay at says
  split at says
  · rename_i a b ab
    simp only [Bool.and_eq_true] at says
    obtain ⟨⟨⟨pa, sa⟩, pb⟩, sb⟩ := says
    rw [ab] at ho more
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · obtain ⟨rfl, g1, g4, held, paid⟩ := both pa
      simp only [staysSays, Bool.and_eq_true, decide_eq_true_eq] at sa
      obtain ⟨⟨cells, ll⟩, lp⟩ := sa
      refine ⟨ya.toNat, run, ⟨lt, fresh⟩, acts, held, paid, .inl ?_, tag, yp, _, hp, after mem.2.2 b3 (by decide) lp hp', ?_⟩
      · have fr : Keeps [(heap, 32768), (A 0, 10328), (A 2, 10328), (A 1 + 224, 8)] m2 g' := by
          rw [← e0]
          refine Kp.frame.widen fun w hw' => ?_
          obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw'
          have := List.all_eq_true.mp cells cl hc
          have hb : ε.base 0 = heap := Kp.lay.heap
          cases cl with
          | word w r o' v =>
            simp only [payCell, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
            simp only [Cell.range]
            rcases this with (⟨rfl, q⟩ | ⟨rfl | rfl, q⟩) | ⟨⟨rfl, q⟩, rfl⟩
            · exact ⟨_, List.mem_cons_self, by dsimp only; omega⟩
            · exact ⟨(A 0, 10328), by simp, by dsimp only; omega⟩
            · exact ⟨(A 2, 10328), by simp, by dsimp only; omega⟩
            · exact ⟨(A 1 + 224, 8), by simp, by dsimp only; omega⟩
          | gone r o' n =>
            simp only [payCell, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
            obtain ⟨rfl, q⟩ := this
            exact ⟨_, List.mem_cons_self, by simp only [Cell.range]; omega⟩
          | tail => cases this
        have ap0 := ap 0 (.inl rfl)
        have ap2 := ap 2 (.inr rfl)
        have offs : ∀ (o' k : Nat), o' + k ≤ 224 ∨ 232 ≤ o' ∧ o' + k ≤ 10328 → Off [(heap, 32768), (A 0, 10328), (A 2, 10328), (A 1 + 224, 8)] (UInt64.ofNat (A 1 + o')).toNat k := fun o' k h => by
          rw [lit_toNat (by omega)]; intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        refine ⟨⟨E.few, E.run, ?_, fun j hj => ?_, _, after mem.2.1 b2 (by decide) ll l1', ?_⟩, fun j hj => ?_⟩
        rotate_right
        · -- Its owner was not written.
          have ao : aOwner = 40 := rfl
          refine (fr.wd (p := A 1 + (aOwner + 8 * j)) K2.flat (by omega) fun x hx => ?_).trans (K2.wd (p := A 1 + (aOwner + 8 * j)) F (by omega) fun x hx => ?_)
          · have := offs (aOwner + 8 * j) 8 (.inl (by omega)) x hx
            rwa [lit_toNat (by omega)] at this
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> dsimp only <;> omega
        · rw [fr.dg (offs _ _ (by omega)) (by rw [lit_toNat (by omega)]; omega), K2.dg ?_ (by rw [lit_toNat (by omega)]; omega)]
          · exact E.root
          · rw [lit_toNat (by omega)]; intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> dsimp only <;> omega
        · have : taken g' (A 1) j = taken m2 (A 1) j := by
            have away : ¬ In [(heap, 32768), (A 0, 10328), (A 2, 10328), (A 1 + 224, 8)] (UInt64.ofNat (A 1 + (sf bClaimed + j / 8))).toNat := fun ⟨w, hw', p1, p2⟩ => by
              have := offs (sf bClaimed + j / 8) 1 (by omega) w hw'
              omega
            unfold taken; rw [fr.byte _ away]
          rw [this, same_bit j hj, Bool.or_eq_true, E.bits j hj, decide_eq_true_eq]
          show _ ↔ first + j ∈ (first + ix.toNat) :: P.v.claimed
          rw [List.mem_cons, Nat.add_left_cancel_iff, or_comm]
        · show ((was 2 bLeft).val ε - asked.val ε).toNat = still (flows es) first ((first + ix.toNat) :: P.v.claimed)
          rw [vb, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g1)]; omega
      · show _ ≤ ((lam 3).val ε + asked.val ε).toNat
        rw [vp, va, sum g4]; exact Nat.le_refl _
    · obtain ⟨rfl, g1, g4, held, paid⟩ := both pb
      simp only [goesSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at sb
      obtain ⟨⟨⟨⟨fz, lp⟩, z1⟩, z2⟩, z3⟩ := sb
      have none_ : ∀ {o' : Nat}, o' + 8 ≤ 232 → Sym.look .b8 2 o' o.sym.cells = some (.lit 0) → wd g' (A 1 + o') = some 0 := fun {o'} h l => by
        obtain ⟨x, hx⟩ := there (w := .b8) (i := 1) (o := o') (by decide) (by simp only [size]; omega)
        exact after mem.2.1 b2 (by rw [cr.1]; simp only [size]; omega) l ((o1 h).trans hx)
      refine ⟨ya.toNat, run, ⟨lt, fresh⟩, acts, held, paid, .inr ⟨⟨none_ (by decide) z1, none_ (by decide) z2, fun j hj => none_ (by simp only [aOwner]; omega) (z3 j hj)⟩, ?_⟩, tag,
        yp, _, hp, after mem.2.2 b3 (by decide) lp hp', ?_⟩
      · have f := Kp.fact fz
        simp only [Fact.holds, evalJcc64] at f
        have f : (was 2 bLeft).val ε - asked.val ε = 0 := by simpa [V.val, Bop.val] using f
        rw [vb, va] at f
        have f := congrArg UInt64.toNat f
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g1), show (0 : UInt64).toNat = 0 from rfl] at f
        show still (flows es) first ((first + ix.toNat) :: P.v.claimed) = 0
        omega
      · rcases more with rfl | ⟨rfl, f6⟩
        · show _ ≤ ((lam 3).val ε + asked.val ε).toNat
          rw [vp, va, sum g4]; exact Nat.le_refl _
        · have g6 := Kp.fact (f6 o (by simp))
          have := ((lam 2).val ε).toNat_lt
          simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g6
          rw [show (V.bin .sub most (.bin .add (lam 3) asked)).val ε = 0xffffffffffffffff - (yp + ya) by show _ - (V.val ε _ + V.val ε _) = _; rw [vp, va]; rfl,
            UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; have := (yp + ya).toNat_lt; omega), big, sum g4] at g6
          show _ ≤ ((lam 3).val ε + asked.val ε + (lam 2).val ε).toNat
          rw [vp, va, UInt64.toNat_add, sum g4]; omega
  · cases says

/-- Changing the claimed index breaks the handler's read of the path. -/
#tooth tooth_claim_swapped_index : ∀ {S : Runtime} {K : List UInt8 → Nat → UInt64}
    {who A : Nat → Nat} {g m : GuestMem} {D l : Nat} {ix other : UInt64} {to : Dg},
    g.load .b4 (.ofNat (D + cIndex)) = some ix → other ≠ ix → ¬ Looked S K who g m A D l other to := by
  intro S K who A g m D l ix other to read ne looked
  exact ne (Option.some.inj (looked.index.symm.trans read))

/-- The observed entry to a handler. If the instruction is CLAIM, the handler
executes from that entry and returns the machine's memory when it preserves the tag. -/
structure ClaimDispatch (S : Runtime) (start finish g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l : Nat) : Prop where
  began : Began start g c A L D l
  opcode : InputOpcode S start g D l
  ran : start.load .b1 (.ofNat D) = some (.ofNat opClaim) →
    ∃ n g', claim.eval S statements (n + 1) 1 g = .ok g' ∧
      ((at_ tagAt).val g' = some (.ofNat opClaim) → finish = g')

/-- **A `CLAIM` that the deployed program takes is the model's**, in the memory that the machine ends with.
A dispatch exists. For every such dispatch the collision alternative concerns only the recorded batch and
the path shown in this instruction, at its decoded index. The account premises are those of `claim_acts`. -/
theorem vault_claims {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (hK : Hashes S K) {out : Assembled} (b : build = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    (∃ g c A L D l, ClaimDispatch S vm.mem v.mem g c A L D l) ∧
    ∀ g c A L D l, ClaimDispatch S vm.mem v.mem g c A L D l →
      vm.mem.load .b1 (.ofNat D) = some (.ofNat opClaim) → ∀ {who : Nat → Nat}, who = id ∨ who = payerToo → Same 4 A who →
      ∀ {P : Port} {rent now : Nat}, Held P rent g (A 0) → Paid P g (A 0) → Kept' P.v → ∀ {first : Nat} {es : List Exit},
      ((∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
        Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 1 + aKey))) →
        IsBatch K P g (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es) →
      c = 4 ∧ ∃ i to, i = ((g.load .b4 (.ofNat (D + cIndex))).getD 0).toNat ∧
        g.load .b4 (.ofNat (D + cIndex)) = some (.ofNat i) ∧ i < 256 ∧
        to ∈ [dgOf g (.ofNat (A 2 + aKey)), whoever] ∧
        claimRoot K g (A 0) D i to = dgOf g (.ofNat (A 1 + sf bExits)) ∧
        IsBatch K P g (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∧
        (to = dgOf g (.ofNat (A 2 + aKey)) ∧ to ≠ whoever ∨ to = whoever ∧ dgOf g (.ofNat (A 1 + sf bSettler)) = dgOf g (.ofNat (A 2 + aKey))) ∧
        (Collides K (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) es (sibsOf g D) i (claimExit g D to) ∨
          ∃ m, P.v.exits[first + i]? = some (to, m) ∧ first + i ∉ P.v.claimed ∧ Acts H Q N vault now P [(to, m)] (claimedPort P (first + i) m) ∧
            Held (claimedPort P (first + i) m) rent v.mem (A 0) ∧ Paid (claimedPort P (first + i) m) v.mem (A 0) ∧
            (IsBatch K (claimedPort P (first + i) m) v.mem (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∨
              Closed v.mem (A 1) ∧ still (flows es) first (claimedPort P (first + i) m).v.claimed = 0) ∧
            ∃ y y', wd g (A 2 + aLamports) = some y ∧ wd v.mem (A 2 + aLamports) = some y' ∧ y.toNat + m ≤ y'.toNat) := by
  constructor
  · obtain ⟨g, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
    exact ⟨g, c, A, L, D, l, B, opIn, r opClaim claim (by simp only [handlers, List.mem_cons, true_or, or_true])⟩
  intro g c A L D l dispatch t who hw q P rent now hV hP kp first es hrec
  obtain ⟨B, opIn, ran⟩ := dispatch
  obtain ⟨n, g', r, fin⟩ := ran t
  obtain ⟨c4, i, to, E, whom, z⟩ := claim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T hK B r hw q hV hP kp hrec
  obtain ⟨⟨batch, decoded, small, names, root⟩, -, -, index⟩ := E
  refine ⟨c4, i, to, index, decoded, small, names, root, batch, whom, z.imp id fun ⟨m, is, fresh, acts, held, paid, rec, tag, y, y', h1, h2, h3⟩ => ?_⟩
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact tag _ t)]
  exact ⟨m, is, fresh.2, acts, held, paid, rec.imp And.left id, y, y', h1, h2, h3⟩

#assert_std_axioms claim_looks claim_acts tooth_claim_swapped_index vault_claims
end Life

end SolanaLift.Vault
