-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCSound
import Dsig.Crypto.WhirFold

/-! # Frames of the compiled WHIR verifier's tokens, and the base field inside the field

* `PushedWD t t' ys zs`: `t'` is the live token `t` with the words `ys` and a digest beside each
  (`zs`) appended to the word list, and nothing else changed. `pushDM_pushedWD`: a word push that
  ends live. `PushedWD.trans`, `PushedWD.getW`, `PushedWD.getD`: composition, and reads below the
  old length.
* `EmbHom W`: the base field on words is a subfield of `F` through `W.emb`: `fmul` and `finv` are
  the product and the inverse, `1` is one, and `inv2W` is `1 / 2`.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

variable {F Dg S : Type}

/-- `t'` is the live token `t` with the words `ys`, a digest of `zs` beside each, appended to the
word list, and nothing else changed. -/
structure PushedWD (t t' : Tok F Dg S) (ys : List UInt64) (zs : List Dg) : Prop where
  live : t.err = 0
  live' : t'.err = 0
  tr : t'.tr = t.tr
  msg : t'.msg = t.msg
  s : t'.s = t.s
  ws : t'.ws = t.ws ++ ys
  ds : t'.ds = t.ds ++ zs
  len : ys.length = zs.length
  cap : t'.ws.length < cap ∨ ys = []

theorem PushedWD.refl (t : Tok F Dg S) (h : t.err = 0) : PushedWD t t [] [] :=
  ⟨h, h, rfl, rfl, rfl, by simp, by simp, rfl, Or.inr rfl⟩

theorem PushedWD.trans {t t' t'' : Tok F Dg S} {ys ys' : List UInt64} {zs zs' : List Dg}
    (h1 : PushedWD t t' ys zs) (h2 : PushedWD t' t'' ys' zs') : PushedWD t t'' (ys ++ ys') (zs ++ zs') := by
  refine ⟨h1.live, h2.live', h2.tr.trans h1.tr, h2.msg.trans h1.msg, h2.s.trans h1.s,
    by rw [h2.ws, h1.ws, List.append_assoc], by rw [h2.ds, h1.ds, List.append_assoc],
    by simp [h1.len, h2.len], ?_⟩
  rcases h2.cap with h | h
  · exact Or.inl h
  · subst h
    rcases h1.cap with h' | h'
    · left; rw [h2.ws]; simpa using h'
    · right; simp [h']

/-- A word push that ends live pushed its word and its digest onto a live token. -/
theorem pushDM_pushedWD {t : Tok F Dg S} {w : UInt64} {d : Dg} (hl : (pushDM t w d).err = 0) :
    PushedWD t (pushDM t w d) [w] [d] := by
  obtain ⟨h0, h1, he⟩ := pushDM_live hl
  rw [he]
  exact ⟨h0, h0, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl (by simp; omega)⟩

/-- A word below `t`'s length, read after words were pushed, is `t`'s. -/
theorem PushedWD.getW {t t' : Tok F Dg S} {ys : List UInt64} {zs : List Dg} (h : PushedWD t t' ys zs)
    {i : Nat} (hi : i < t.ws.length) : t'.ws.getD i 0 = t.ws.getD i 0 := by
  rw [h.ws, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- A digest below `t`'s length, read after words were pushed, is `t`'s. -/
theorem PushedWD.getD {t t' : Tok F Dg S} {ys : List UInt64} {zs : List Dg} (h : PushedWD t t' ys zs)
    (z : Dg) {i : Nat} (hi : i < t.ds.length) : t'.ds.getD i z = t.ds.getD i z := by
  rw [h.ds, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The digests keep pace with the words. -/
theorem PushedWD.dsLen {t t' : Tok F Dg S} {ys : List UInt64} {zs : List Dg} (h : PushedWD t t' ys zs)
    (hd : t.ds.length = t.ws.length) : t'.ds.length = t'.ws.length := by
  rw [h.ws, h.ds, List.length_append, List.length_append, hd, h.len]

variable [LawfulField F]

/-- **The base field on words is a subfield of `F`** through `emb`: `fmul` and `finv` are the
product and the inverse (zero at zero), `1` is one, and `inv2W` is `1 / 2`. -/
structure EmbHom (W : World F Dg S) : Prop where
  mul : ∀ a b : UInt64, W.emb (W.fmul a b) = mul (W.emb a) (W.emb b)
  inv : ∀ a : UInt64, W.emb (W.finv a) = LawfulField.inv (W.emb a)
  one : W.emb 1 = one
  inv2 : W.emb inv2W = Whir.inv2

end Dsig.Verifier.WhirCModel
