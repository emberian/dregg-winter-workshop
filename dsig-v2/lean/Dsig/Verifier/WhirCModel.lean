-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirC
import Dsig.Piop.Core

/-! # The model instance of the compiled WHIR verifier

`Dsig.Verifier.WhirC` is written over the operations `WhirC.Ops`; this module gives them the
meaning the theorems are about.

* `World F Dg S`: what the model runs over. The field `F` (the Rust's `Ext5`); the base field on
  words (`emb` a word as an element, `fmul`, `finv`); the hash (`leaf0`, `leaf`, `node` on digests
  `Dg`); the transcript on states `S` (`absorbW` a message of words under a label, `absorbD` a
  digest, `drawE` a challenge of `F`, `drawW` a word; `limbs` the words an element is absorbed as).
* `Proof F Dg`: the proof as `WhirProof` holds it (base values as words, the salts as their bytes).
* `Tok`: the transcript's state, the pending message, the scratch lists (the word list with a
  digest beside each word), and the class of the refusal (`0` while there is none). A list that
  would reach `2^32 - 1` entries refuses the evaluation, as the Rust arena does; a refused token
  stays refused.
* `instModel`: `word i` is the statement's entry `i` (zero past them); `pext`, `pword`, `claim`,
  `cpt`, `cval` read the proof and the claims with zero past what they hold; the field operations
  are `F`'s, `mulF h a` the product with `emb a`; the digests are the hash's; `round0`, a caller's
  own check of round `0`'s opening, receives the queried indices and replay coins and returns
  the folded values or an error. The arena checks both slices, the result length and each push.

What the instance assumes of the Rust (`dsig-whir/src/lean_arena.rs`) is that its operations are
these on the values it holds, for the world of `Ext5`, `Fp`, the hash mode and the caller's
transcript.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps

/-- One round of a proof (`RoundProof`, with its `Opening`). -/
structure RoundPf (F Dg : Type) where
  sumcheck : List (F × F)
  mask : Option F
  nextRoot : Option Dg
  nextOod : List F
  base : List UInt64
  ext : List F
  salts : List (List UInt8)
  siblings : List Dg

/-- A proof (`WhirProof`). -/
structure Proof (F Dg : Type) where
  ood : List F
  rounds : List (RoundPf F Dg)
  final : List F
  nonces : List UInt64

/-- The base field on words, the hash and the transcript. -/
structure World (F Dg S : Type) where
  /-- A base-field word as an element. -/
  emb : UInt64 → F
  fmul : UInt64 → UInt64 → UInt64
  finv : UInt64 → UInt64
  /-- The words an element is absorbed as. -/
  limbs : F → List UInt64
  /-- The digest of a leaf of the first tree: in zero-knowledge mode its salt, then its base values,
  then in zero-knowledge mode its mask value (the commitment's nonce is the hash's own). -/
  leaf0 : Option (List UInt8) → List UInt64 → Option F → Dg
  /-- The digest of a later tree's leaf. -/
  leaf : List F → Dg
  node : Dg → Dg → Dg
  /-- The commitment's root. -/
  root0 : Dg
  /-- A digest past what the proof holds. -/
  noDg : Dg
  absorbW : S → UInt64 → List UInt64 → S
  absorbD : S → Dg → S
  drawE : S → F × S
  drawW : S → UInt64 × S
  /-- The caller's closure over the first round spec, opening and root. Its arguments are
  the query indices, sum-check challenges and optional mask challenge, in that order.
  An absent callback refuses. -/
  round0 : List Nat → List F → Option F → Except UInt64 (List F) := fun _ _ _ => .error eShape

/-- The model's token. -/
structure Tok (F Dg S : Type) where
  tr : S
  msg : List UInt64
  s : List F
  ws : List UInt64
  ds : List Dg
  err : UInt64

section model

variable {F Dg S : Type}

/-- The most entries a scratch list holds: one fewer refuses the evaluation. -/
def cap : Nat := 4294967295

/-- The class of a refusal for a full scratch list. -/
def eCapacity : UInt64 := 7

/-- No refusal so far. -/
def Tok.Live (t : Tok F Dg S) : Prop := t.err = 0

instance (t : Tok F Dg S) : Decidable t.Live := inferInstanceAs (Decidable (t.err = 0))

def pushM (t : Tok F Dg S) (h : F) : Tok F Dg S :=
  if t.err = 0 then
    if t.s.length + 1 < cap then { t with s := t.s ++ [h] } else { t with err := eCapacity }
  else t

def pushDM (t : Tok F Dg S) (w : UInt64) (d : Dg) : Tok F Dg S :=
  if t.err = 0 then
    if t.ws.length + 1 < cap then { t with ws := t.ws ++ [w], ds := t.ds ++ [d] }
    else { t with err := eCapacity }
  else t

def failM (t : Tok F Dg S) (c : UInt64) : Tok F Dg S :=
  if t.err = 0 then { t with err := if c = 0 then 1 else c } else t

variable [LawfulField F]

/-- Round `r` of the proof, an empty round past them. -/
def Proof.rd (pf : Proof F Dg) (r : UInt64) : RoundPf F Dg :=
  pf.rounds.getD r.toNat ⟨[], none, none, [], [], [], [], []⟩

/-- A value the proof sends, by kind (`WhirC`'s table), zero past what it holds. -/
def pextM (W : World F Dg S) (pf : Proof F Dg) (k r i : UInt64) : F :=
  if k = 0 then pf.ood.getD i.toNat zero
  else if k = 1 then pf.final.getD i.toNat zero
  else if k = 2 then
    let m := (pf.rd r).sumcheck.getD (i.toNat / 2) (zero, zero)
    if i.toNat % 2 = 0 then m.1 else m.2
  else if k = 3 then (if i = 0 then (pf.rd r).mask.getD zero else zero)
  else if k = 4 then (pf.rd r).nextOod.getD i.toNat zero
  else if k = 5 then (pf.rd r).ext.getD i.toNat zero
  else if k = 6 then (match (pf.rd r).base[i.toNat]? with | some w => W.emb w | none => zero)
  else zero

/-- A word of the proof, by kind, zero past what it holds. -/
def pwordM (pf : Proof F Dg) (k r i : UInt64) : UInt64 :=
  if k = 0 then
    (if i = 0 then UInt64.ofNat pf.ood.length
     else if i = 1 then UInt64.ofNat pf.rounds.length
     else if i = 2 then UInt64.ofNat pf.final.length
     else if i = 3 then UInt64.ofNat pf.nonces.length
     else 0)
  else if k = 1 then pf.nonces.getD r.toNat 0
  else if k = 2 then
    (if r.toNat < pf.rounds.length then
      (if i = 0 then UInt64.ofNat (pf.rd r).sumcheck.length
       else if i = 1 then (if (pf.rd r).mask.isSome then 1 else 0)
       else if i = 2 then (if (pf.rd r).nextRoot.isSome then 1 else 0)
       else if i = 3 then UInt64.ofNat (pf.rd r).nextOod.length
       else if i = 4 then UInt64.ofNat (pf.rd r).base.length
       else if i = 5 then UInt64.ofNat (pf.rd r).ext.length
       else if i = 6 then UInt64.ofNat (pf.rd r).salts.length
       else if i = 7 then UInt64.ofNat (pf.rd r).siblings.length
       else 0)
     else 0)
  else 0

/-- The claims' counts. -/
def claimM (claims : List (List F × F)) (k i : UInt64) : UInt64 :=
  if k = 0 then UInt64.ofNat claims.length
  else if k = 1 then (match claims[i.toNat]? with | some c => UInt64.ofNat c.1.length | none => 0)
  else 0

/-- Claim `i`'s coordinate `j`, zero past them. -/
def cptM (claims : List (List F × F)) (i j : UInt64) : F :=
  (claims.getD i.toNat ([], zero)).1.getD j.toNat zero

/-- Claim `i`'s value, zero past them. -/
def cvalM (claims : List (List F × F)) (i : UInt64) : F := (claims.getD i.toNat ([], zero)).2

/-- Scratch entry `i`, zero past them. -/
def getM (t : Tok F Dg S) (i : UInt64) : F := t.s.getD i.toNat zero

def invM (a : F) : F := LawfulField.inv a

/-- The product with a base-field word. -/
def mulFM (W : World F Dg S) (h : F) (a : UInt64) : F := mul h (W.emb a)

/-- The digest of leaf `k` of round `0`'s opening over its base values `b, …, b + n - 1`, with
the opening's salt `k` and mask value `k` in zero-knowledge mode (`H::leaf0(nonce, salt, values,
mask)`; without zero knowledge neither, whatever `k` is). -/
def leaf0M (W : World F Dg S) (words : List UInt64) (pf : Proof F Dg) (k b n : UInt64) : Dg :=
  W.leaf0 (if words.getD 1 0 = 1 then some ((pf.rd 0).salts.getD k.toNat []) else none)
    (((pf.rd 0).base.drop b.toNat).take n.toNat)
    (if words.getD 1 0 = 1 then some ((pf.rd 0).ext.getD k.toNat zero) else none)

/-- The root round `r`'s opening is checked against. -/
def rootM (W : World F Dg S) (pf : Proof F Dg) (r : UInt64) : Dg :=
  if r = 0 then W.root0 else (pf.rd (r - 1)).nextRoot.getD W.noDg

/-- The arguments of the external check at the offsets supplied by `openCheck`.
The caller of this helper checks both ranges before using the result. -/
def invokeRound0 (W : World F Dg S) (words : List UInt64) (t : Tok F Dg S)
    (qb nq cb : UInt64) : Except UInt64 (List F) :=
  let k := (words.getD 9 0).toNat
  W.round0 ((List.range nq.toNat).map fun j => (t.ws.getD (qb.toNat + j) 0).toNat)
    ((List.range k).map fun j => t.s.getD (cb.toNat + j) zero)
    (if words.getD 1 0 = 1 then some (t.s.getD (cb.toNat + k) zero) else none)

/-- Model of `Arena::round0` on current tokens. On a live arena both endpoints are at most
its list lengths, so checked addition agrees with the tests on natural numbers. An invalid
slice or missing callback is a refusal. -/
def round0M (W : World F Dg S) (words : List UInt64) (t : Tok F Dg S)
    (qb nq cb : UInt64) : Tok F Dg S :=
  if t.err = 0 then
    if qb.toNat + nq.toNat ≤ t.ws.length ∧
        cb.toNat + (words.getD 9 0).toNat + (if words.getD 1 0 = 1 then 1 else 0) ≤ t.s.length then
      match invokeRound0 W words t qb nq cb with
      | .ok vs => if vs.length = nq.toNat then vs.foldl pushM t else failM t eShape
      | .error c => failM t c
    else failM t eShape
  else t

/-- The field `F` as the handles of the evaluation of `words`, `claims` and `pf` in `W`. -/
def V (_ : World F Dg S) (_ : List UInt64) (_ : List (List F × F)) (_ : Proof F Dg) : Type := F

variable [DecidableEq F] [DecidableEq Dg]

/-- **The model instance.** -/
instance instModel (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg) :
    Ops (V W words claims pf) Dg (Tok F Dg S) where
  zero := (zero : F)
  one := (one : F)
  word i := words.getD i.toNat 0
  claim := claimM claims
  cpt := (cptM claims : UInt64 → UInt64 → F)
  cval := (cvalM claims : UInt64 → F)
  pext := (pextM W pf : UInt64 → UInt64 → UInt64 → F)
  pword := pwordM pf
  push := (pushM : Tok F Dg S → F → Tok F Dg S)
  get := (getM : Tok F Dg S → UInt64 → F)
  len t := UInt64.ofNat t.s.length
  pushW t w := pushDM t w W.noDg
  pushD := pushDM
  getW t i := t.ws.getD i.toNat 0
  getD t i := t.ds.getD i.toNat W.noDg
  lenW t := UInt64.ofNat t.ws.length
  msgWord t w := if t.err = 0 then { t with msg := t.msg ++ [w] } else t
  msgExt t h := if t.err = 0 then { t with msg := t.msg ++ W.limbs h } else t
  absorb t l := if t.err = 0 then { t with tr := W.absorbW t.tr l t.msg, msg := [] } else t
  absorbRoot t r :=
    if t.err = 0 then { t with tr := W.absorbD t.tr ((pf.rd r).nextRoot.getD W.noDg) } else t
  drawExt t := if t.err = 0 then pushM { t with tr := (W.drawE t.tr).2 } (W.drawE t.tr).1 else t
  drawWord t :=
    if t.err = 0 then pushDM { t with tr := (W.drawW t.tr).2 } (W.drawW t.tr).1 W.noDg else t
  add := (add : F → F → F)
  sub := (sub : F → F → F)
  mul := (mul : F → F → F)
  inv := (invM : F → F)
  mulF := (mulFM W : F → UInt64 → F)
  isZero := fun (h : F) => if h = (zero : F) then 1 else 0
  fmul := W.fmul
  finv := W.finv
  fail := failM
  bad t := t.err
  leaf0 := leaf0M W words pf
  leafExt t b n := W.leaf ((t.s.drop b.toNat).take n.toNat)
  node := W.node
  sib r j := (pf.rd r).siblings.getD j.toNat W.noDg
  root := rootM W pf
  digEq a b := if a = b then 1 else 0
  round0 := round0M W words

end model

end Dsig.Verifier.WhirCModel
