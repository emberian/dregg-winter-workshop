-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

namespace Dreggference.Finality

/-- An enrolled lane packs Spine, chain, vault, code digest and genesis
validators root. Both ordinary and cross-period publications keep this
lane and the independent observation ceiling. -/
structure Head where
  lane : Nat
  beacon : Nat
  slot : Nat
  block : Nat
  observed : Nat
  deriving Repr, DecidableEq

/-- Signature, attested and finalized are slots. Root commits the attested
header. The execution block belongs to the finalized beacon header. -/
structure Vote where
  signature : Nat
  attested : Nat
  root : Nat
  finalized : Nat
  beacon : Nat
  block : Nat
  count : Nat
  deriving Repr, DecidableEq

/-- The receiver's clock for one network, chosen with its anchor.
`window`: how many beacon slots past the installed head the observation
slot may lie. `fork`: the first slot of the signing fork's first epoch; a
signature slot must come after it, so the fork version the receiver uses
is the one the committee signed under. -/
structure Clock where
  window : Nat
  fork : Nat
  deriving Repr, DecidableEq

/-- Primitive relations instantiated by Fulu.authority. Signing a header,
opening its finalized branch, and handing off to a new roster are different
obligations. `clock` is the network the receiver enrolled. -/
structure Authority where
  current : Head → Nat → Prop
  signed : Nat → Nat → Vote → Prop
  opens : Vote → Prop
  next : Vote → Nat → Prop
  clock : Clock

def Head.install (a : Head) (v : Vote) : Head :=
  { a with beacon := v.beacon, slot := v.finalized, block := v.block }

def Ordered (k : Clock) (a : Head) (previous period : Nat) (v : Vote) : Prop :=
  a.slot < a.observed ∧ a.observed ≤ a.slot + k.window ∧
  previous < v.finalized ∧ v.finalized ≤ v.attested ∧
  v.attested < v.signature ∧ v.signature ≤ a.observed ∧
  v.signature / 8192 = period ∧ v.attested / 8192 = period ∧
  v.finalized / 8192 = period ∧ 1024 ≤ 3 * v.count ∧ v.count ≤ 512 ∧
  k.fork < v.signature

inductive Step (auth : Authority) : Head → Head → Prop where
  | direct {a c v} (committee : auth.current a c)
      (order : Ordered auth.clock a a.slot (a.slot / 8192) v)
      (signature : auth.signed a.lane c v)
      (opening : auth.opens v) : Step auth a (a.install v)
  | rotate {a c v c' w} (committee : auth.current a c)
      (order : Ordered auth.clock a a.slot (a.slot / 8192) v)
      (signature : auth.signed a.lane c v) (opening : auth.opens v)
      (rotation : auth.next v c')
      (later : Ordered auth.clock a v.finalized (a.slot / 8192 + 1) w)
      (successor : auth.signed a.lane c' w)
      (leaf : auth.opens w) : Step auth a (a.install w)

inductive Chain (auth : Authority) : Head → Head → Prop where
  | refl (a : Head) : Chain auth a a
  | snoc {a b c} : Chain auth a b → Step auth b c → Chain auth a c

end Dreggference.Finality
