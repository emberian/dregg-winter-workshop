-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit
import PanZk.Zkvm.Samasika.KeySchedule

/-!
# The key schedule over digests of four words

`KeySchedule` is about any hash of two blocks and any blocks for its labels. Here the blocks are the books': four words, the first
a tag of eight letters, then the label's numbers (`labelBlock`). A chain's steps have the tag and the numbers of
`SamasikaBook.Wots`, so the one-time key of the schedule is the one that book's lanes read.

* `labelBlock_inj`: labels whose numbers are words have different blocks. So two terms of a schedule that coincide
  (`ForwardSecure.Coincide`) do it by the hash and not by their labels.
* `vectors`: known answers for the Rust engine (`solana_squared::samasika_keys`), over a hash that is cheap to write twice.
-/

namespace PanZk.Zkvm.Samasika.Keys

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- `"SSQ/KGGM"`. -/
def ggmTag : Word := 0x4d47474b2f515353#64
/-- `"SSQ/KRHO"`. -/
def rhoTag : Word := 0x4f48524b2f515353#64
/-- `"SSQ/KSEC"`. -/
def secTag : Word := 0x4345534b2f515353#64
/-- `"SSQ/WOTS"`. -/
def stepTag : Word := 0x53544f572f515353#64

/-- The block of a label. -/
def labelBlock : Label → Dg
  | .ggm ht lo => ⟨ggmTag, BitVec.ofNat 64 ht, BitVec.ofNat 64 lo, 0#64⟩
  | .rho p => ⟨rhoTag, BitVec.ofNat 64 p, 0#64, 0#64⟩
  | .sec p n => ⟨secTag, BitVec.ofNat 64 p, BitVec.ofNat 64 n, 0#64⟩
  | .step n k => ⟨stepTag, BitVec.ofNat 64 n, BitVec.ofNat 64 k, 0#64⟩
  | .zero => Dg.zero

/-- The schedule's hash and labels over the books' digests. -/
def keyAlg (H : Comp) : Alg Dg := ⟨H, labelBlock⟩

/-- A label whose numbers are words: every label of a key of at most `2 ^ 63` places. -/
def Label.Small : Label → Prop
  | .ggm ht lo => ht < 2 ^ 64 ∧ lo < 2 ^ 64
  | .rho p => p < 2 ^ 64
  | .sec p n => p < 2 ^ 64 ∧ n < 2 ^ 64
  | .step n k => n < 2 ^ 64 ∧ k < 2 ^ 64
  | .zero => True

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- **Different labels have different blocks.** -/
theorem labelBlock_inj {l l' : Label} (hs : l.Small) (hs' : l'.Small) (e : labelBlock l = labelBlock l') : l = l' := by
  cases l <;> cases l' <;> first
    | rfl
    | (injection e with e₁; exact absurd e₁ (by decide))
    | (obtain ⟨h₁, h₂⟩ := hs
       obtain ⟨h₁', h₂'⟩ := hs'
       injection e with _ e₂ e₃
       rw [ofNat_inj h₁ h₁' e₂, ofNat_inj h₂ h₂' e₃])
    | (injection e with _ e₂; rw [ofNat_inj hs hs' e₂])

/-! ## Known answers -/

/-- A hash for comparing the schedule with the engine's, call by call. It is no hash to use. -/
def toy (a b : Dg) : Dg :=
  let c : List Word := [0x9e3779b97f4a7c15#64, 0xbf58476d1ce4e5b9#64, 0x94d049bb133111eb#64, 0x2545f4914f6cdd1d#64,
    0xd6e8feb86659fd93#64, 0xa0761d6478bd642f#64, 0xe7037ed1a0b428db#64, 0x8ebc6af09c88c6e3#64]
  let t := ((a.words ++ b.words).zip c).foldl (fun t xc => ((t ^^^ xc.1) * xc.2).rotateLeft 23) 1#64
  ⟨t, t * 0x9e3779b97f4a7c15#64 ^^^ 1#64, t * 0xbf58476d1ce4e5b9#64 ^^^ 2#64, t * 0x94d049bb133111eb#64 ^^^ 3#64⟩

/-- One line each. `l kind x y` and the block of a label; then, for a key of sixteen places over `toy`: `f 4 n` and the nodes kept
once the places below `n` are erased (height, first place, seed); `s 4 p` and place `p`'s secret, one-time key and leaf; `r 4` and
the root; `p 4 p` and the siblings of place `p`. -/
def vectors (_ : Unit) : String := Id.run do
  let A := keyAlg toy
  let k : Dg := ⟨11#64, 22#64, 33#64, 44#64⟩
  let w (x : Dg) : String := " ".intercalate (x.words.map fun v => toString v.toNat)
  let mut out := ""
  for (kind, x, y, l) in [(0, 26, 0, Label.ggm 26 0), (0, 3, 67108856, .ggm 3 67108856), (1, 5, 0, .rho 5),
      (1, 67108863, 0, .rho 67108863), (2, 5, 128, .sec 5 128), (2, 67108863, 1, .sec 67108863 1), (3, 128, 1, .step 128 1),
      (3, 1, 3, .step 1 3), (4, 0, 0, .zero)] do
    out := out ++ s!"l {kind} {x} {y} {w (labelBlock l)}\n"
  for n in List.range 17 do
    out := out ++ s!"f 4 {n}" ++ String.join ((frontier A 4 k 0 n).map fun x => s!" {x.ht} {x.lo} {w x.seed}") ++ "\n"
  for p in List.range 16 do
    let σ := leafSeed A 4 k 0 p
    out := out ++ s!"s 4 {p} {w (rho A σ p)} {w (oneTimeKey A σ p)} {w (leaf A σ p)}\n"
  out := out ++ s!"r 4 {w (keyRoot A 4 k)}\n"
  for p in List.range 16 do
    out := out ++ s!"p 4 {p}" ++ String.join ((siblings A 4 k 0 p).map fun x => s!" {w x}") ++ "\n"
  return out

#assert_std_axioms labelBlock_inj

end PanZk.Zkvm.Samasika.Keys
