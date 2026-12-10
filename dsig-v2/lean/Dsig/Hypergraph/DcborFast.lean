import Dsig.Emit.Dcbor

/-! # `Dsig.Hypergraph.DcborFast`: a linear-time compiled `Dcbor.decode`

`Dcbor.arg` used to test `r.length < k` on the whole remaining input at every multi-byte head,
which made `Dcbor.decode` quadratic in the input; it now tests `(r.take k).length < k`, so both are
linear and this module only keeps `decodeFast`'s callers (`SatCheck`, `Dsigc`, `ModelEmit`). `decode_eq_fast` is a `csimp` equality: code compiled with this module imported runs
`decodeFast`, which tests the same condition in `O(k)` (`shorterThan_eq`). Code that does not
import it, and every proof, keep `Dcbor.decode`.
-/
namespace Dsig.Emit.Dcbor

set_option autoImplicit false

/-- `decide (r.length < k)` in `O(k)`. -/
def shorterThan {α : Type} : List α → Nat → Bool
  | _, 0 => false
  | [], _ + 1 => true
  | _ :: r, k + 1 => shorterThan r k

theorem shorterThan_eq {α : Type} : ∀ (r : List α) (k : Nat), shorterThan r k = decide (r.length < k)
  | _, 0 => by simp [shorterThan]
  | [], _ + 1 => by simp [shorterThan]
  | _ :: r, k + 1 => by simp [shorterThan, shorterThan_eq r k]

def argFast (k lo : Nat) (r : List UInt8) : Option (Nat × List UInt8) :=
  if shorterThan r k then none
  else if fromBE (r.take k) < lo then none
  else some (fromBE (r.take k), r.drop k)

theorem arg_eq_fast : @arg = @argFast := by
  funext k lo r
  simp only [arg, argFast, shorterThan_eq, decide_eq_true_eq, take_length_lt_iff]

def decHeadFast : List UInt8 → Option (Nat × Nat × List UInt8)
  | [] => none
  | b :: r =>
    let maj := b.toNat / 32
    let ai := b.toNat % 32
    if ai < 24 then some (maj, ai, r)
    else if ai = 24 then (argFast 1 24 r).map fun (n, r') => (maj, n, r')
    else if ai = 25 then (argFast 2 256 r).map fun (n, r') => (maj, n, r')
    else if ai = 26 then (argFast 4 65536 r).map fun (n, r') => (maj, n, r')
    else if ai = 27 then (argFast 8 4294967296 r).map fun (n, r') => (maj, n, r')
    else none

theorem decHead_eq_fast : @decHead = @decHeadFast := by
  funext bs
  cases bs <;> simp only [decHead, decHeadFast, arg_eq_fast]

def decFast : Nat → Dec
  | 0, _ => none
  | f + 1, bs =>
    match decHeadFast bs with
    | none => none
    | some (maj, n, r) =>
      if maj = 0 then some (.uint n, r)
      else if maj = 1 then some (.nint n, r)
      else if maj = 2 then (if shorterThan r n then none else some (.bytes (r.take n), r.drop n))
      else if maj = 3 then
        (if shorterThan r n then none
         else if isValidUtf8 (r.take n) then some (.text (r.take n), r.drop n)
         else none)
      else if maj = 4 then (decL (decFast f) n r).map fun (xs, r') => (.array xs, r')
      else if maj = 5 then (decM (decFast f) n none r).map fun (kvs, r') => (.map kvs, r')
      else none

theorem dec_eq_fast : ∀ f, dec f = decFast f
  | 0 => rfl
  | f + 1 => by
    funext bs
    simp only [dec, decFast, decHead_eq_fast, dec_eq_fast f, shorterThan_eq, decide_eq_true_eq,
      take_length_lt_iff]
    rcases decHeadFast bs with _ | ⟨maj, n, r⟩ <;> rfl

def decodeFast (bs : List UInt8) : Option Cbor :=
  match decFast bs.length bs with
  | some (v, []) => some v
  | _ => none

@[csimp] theorem decode_eq_fast : @decode = @decodeFast := by
  funext bs
  simp only [decode, decodeFast, dec_eq_fast]
  rcases decFast bs.length bs with _ | ⟨v, _ | ⟨b, r⟩⟩ <;> rfl

end Dsig.Emit.Dcbor
