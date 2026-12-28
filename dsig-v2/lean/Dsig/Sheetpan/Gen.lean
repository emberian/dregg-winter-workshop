import Dsig.Sheetpan.Regions

/-!
# `Dsig.Sheetpan.Gen`: pieces as templates over registration values

A piece's rows depend on values fixed at registration: how many public words
the child statement has, which slots its recorder chose, how many finals it
has. A template is the piece written once for all those values. Every
number in it is an expression `Ex` over the parameter words of a
registration and the variables bound by enclosing loops, and its lists are
built by `Many`: concatenation, a loop over `0 ≤ j < n`, a condition, a
binding, and a loop that carries state and hands its final state on.
A template lists items: extension-field regions, word regions (whose forms
may have as many terms as a parameter says), links, calls of declared
coprocessors (Keccak instances among them), statement words and
assignment-only copies (`Dsig.Sheetpan.Item`).

`Tmpl.piece t ps` is the piece at parameters `ps`. `SPG1` is the byte form
of a template: `dsig-sheetpan/src/lean_piece.rs` decodes it and evaluates it
at registration by exactly these equations, with natural numbers held in
`u64` (an evaluation that would leave `u64` is rejected there). Nothing in
the template language is specific to one piece.
-/

namespace Dsig.Sheetpan.Gen

open Dsig.Sheetpan

set_option autoImplicit false

/-- A natural-number expression. `param e` is parameter word `e` (zero past
    the end), `var i` the `i`-th innermost bound variable (zero if unbound).
    Subtraction truncates at zero, `a / 0 = 0` and `a % 0 = a`, as for `Nat`. -/
inductive Ex where
  | lit (n : Nat)
  | param (i : Ex)
  | var (i : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | mod (a b : Ex)
  | min (a b : Ex)
  /-- `1` if `a < b`, else `0`. -/
  | lt (a b : Ex)
  /-- `1` if bit `b` of `a` is set, else `0`. -/
  | bit (a b : Ex)
  /-- `a` if `c ≠ 0`, else `b`. -/
  | ite (c a b : Ex)
  /-- `a * 2 ^ b`. -/
  | shl (a b : Ex)
  deriving Repr, Inhabited

instance (n : Nat) : OfNat Ex n := ⟨.lit n⟩
instance : Add Ex := ⟨.add⟩
instance : Sub Ex := ⟨.sub⟩
instance : Mul Ex := ⟨.mul⟩
instance : Div Ex := ⟨.div⟩
instance : Mod Ex := ⟨.mod⟩

def Ex.eval (ps env : List Nat) : Ex → Nat
  | .lit n => n
  | .param i => ps.getD (i.eval ps env) 0
  | .var i => env.getD i 0
  | .add a b => a.eval ps env + b.eval ps env
  | .sub a b => a.eval ps env - b.eval ps env
  | .mul a b => a.eval ps env * b.eval ps env
  | .div a b => a.eval ps env / b.eval ps env
  | .mod a b => a.eval ps env % b.eval ps env
  | .min a b => Nat.min (a.eval ps env) (b.eval ps env)
  | .lt a b => if a.eval ps env < b.eval ps env then 1 else 0
  | .bit a b => if (a.eval ps env).testBit (b.eval ps env) then 1 else 0
  | .ite c a b => if c.eval ps env = 0 then b.eval ps env else a.eval ps env
  | .shl a b => a.eval ps env * 2 ^ b.eval ps env

/-- A list of `α` templates. -/
inductive Many (α : Type) where
  | nil
  | one (x : α)
  | app (a b : Many α)
  /-- `body` at `j = 0, …, n - 1`, with `j` bound innermost. -/
  | range (n : Ex) (body : Many α)
  | when (c : Ex) (body : Many α)
  /-- `body` with the value of `v` bound innermost. -/
  | bind (v : Ex) (body : Many α)
  /-- Run `n` steps from state `init`. Step `j` binds `j` innermost and the
      state after it, emits `body`, and moves to the state `next`. Then
      `after` runs with the final state bound. -/
  | iter (n : Ex) (init next : List Ex) (body after : Many α)
  deriving Repr, Inhabited

/-- The loop of `Many.iter`, with the body and the continuation already
    closed over the enclosing variables. -/
def iterRun {β : Type} (f : List Nat → List β) (next : List Nat → List Nat)
    (after : List Nat → List β) : Nat → Nat → List Nat → List β
  | 0, _, s => after s
  | fuel + 1, j, s => f (j :: s) ++ iterRun f next after fuel (j + 1) (next (j :: s))

def Many.eval {α β : Type} (inst : List Nat → List Nat → α → β) (ps : List Nat) :
    List Nat → Many α → List β
  | _, .nil => []
  | env, .one x => [inst ps env x]
  | env, .app a b => a.eval inst ps env ++ b.eval inst ps env
  | env, .range n body => (List.range (n.eval ps env)).flatMap fun j => body.eval inst ps (j :: env)
  | env, .when c body => if c.eval ps env = 0 then [] else body.eval inst ps env
  | env, .bind v body => body.eval inst ps (v.eval ps env :: env)
  | env, .iter n init next body after =>
    iterRun (fun e => body.eval inst ps (e ++ env)) (fun e => next.map (·.eval ps (e ++ env)))
      (fun s => after.eval inst ps (s ++ env)) (n.eval ps env) 0 (init.map (·.eval ps env))

/-- A lane reference whose offset is `pos - neg`. -/
inductive TLane where
  | same
  | shift (pos neg : Ex)
  | child (pos neg : Ex)
  | stride4 (pos neg : Ex)
  | fixed (lane : Ex)
  deriving Repr, Inhabited

structure TTerm where
  slot : Ex
  frob : Ex := 0
  lane : TLane := .same
  gf : Option Ex := none
  deriving Repr, Inhabited

/-- With `sort`, the instantiated form is put in canonical order
    (`Lin.canon`), for forms whose order depends on registration values. -/
structure TLin where
  terms : List TTerm := []
  const : Limbs := {}
  sort : Bool := false
  deriving Repr, Inhabited

structure TRow where
  start : Ex
  count : Ex
  a : TLin := {}
  b : TLin := {}
  c : TLin := {}
  dst : Option Ex := none
  deriving Repr, Inhabited

structure TRegion where
  seg : Ex
  laneVars : Ex
  slotVars : Ex
  packed : UInt64 := 0
  minRowVars : Ex := 0
  tailStart : Ex := 0
  tailEnd : Option Ex := none
  rows : Many TRow
  deriving Repr, Inhabited

structure TLink where
  srcSeg : Ex
  srcBase : Ex := 0
  srcStride : Ex := 0
  dstSeg : Ex
  dstBase : Ex := 0
  dstStride : Ex := 0
  count : Ex := 1
  pairs : Many (Ex × Ex)
  copy : Bool := true
  deriving Repr, Inhabited

/-- A three-word link (`XorLink`): each side is segment, base and stride. -/
structure TXorLink where
  aSeg : Ex
  aBase : Ex := 0
  aStride : Ex := 0
  bSeg : Ex
  bBase : Ex := 0
  bStride : Ex := 0
  cSeg : Ex
  cBase : Ex := 0
  cStride : Ex := 0
  count : Ex := 1
  words : Many (Ex × Ex × Ex)
  deriving Repr, Inhabited

/-- A term of a word form (`WTerm`). -/
structure TWTerm where
  word : Ex
  op : Ex := 0
  lane : TLane := .same
  deriving Repr, Inhabited

/-- A word form (`WLin`). Its terms are a list template, so a form may have
    as many terms as a registration value says. -/
structure TWLin where
  terms : Many TWTerm := .nil
  const : Ex := 0
  deriving Repr, Inhabited

structure TCross where
  seg : Ex
  word : Ex
  wordVars : Ex
  laneVars : Ex
  laneBase : Ex := 0
  op : Ex := 0
  deriving Repr, Inhabited

structure TWRow where
  start : Ex
  count : Ex
  a : TWLin := {}
  b : TWLin := {}
  c : TWLin := {}
  dst : Option Ex := none
  cross : Option TCross := none
  deriving Repr, Inhabited

structure TWRegion where
  seg : Ex
  laneVars : Ex
  wordVars : Ex
  rows : Many TWRow
  deriving Repr, Inhabited

/-- A call template (`Call`): the coprocessor's name is fixed, the ranges
    are a list template of `(base, len)`. -/
structure TCall where
  seg : Ex
  tag : String
  params : List UInt8 := []
  ins : Many (Ex × Ex)
  outs : Many (Ex × Ex)
  stride : Ex := 0
  count : Ex := 1
  deriving Repr, Inhabited

structure TPerm where
  seg : Ex
  src : Ex
  dst : Ex
  stride : Ex := 0
  count : Ex := 1
  deriving Repr, Inhabited

def TPerm.call (p : TPerm) : TCall :=
  { seg := p.seg, tag := keccakP12, ins := .one (p.src, 25), outs := .one (p.dst, 25),
    stride := p.stride, count := p.count }

structure TPublish where
  seg : Ex
  pairs : Many (Ex × Ex)
  deriving Repr, Inhabited

inductive TItem where
  | link (l : TLink)
  | region (r : TRegion)
  | word (r : TWRegion)
  | call (c : TCall)
  | publish (p : TPublish)
  | fill (l : TLink)
  | assign (r : TWRegion)
  | triple (t : TXorLink)
  deriving Repr, Inhabited

/-- Keccak-p instances, as the call they are. -/
def TItem.perm (p : TPerm) : TItem := .call p.call

/-- A piece template. -/
abbrev Tmpl := Many TItem

section inst
variable (ps env : List Nat)

def off (a b : Ex) : Int := (a.eval ps env : Int) - b.eval ps env

def TLane.inst : TLane → LaneRef
  | .same => .same
  | .shift a b => .shift (off ps env a b)
  | .child a b => .child (off ps env a b)
  | .stride4 a b => .stride4 (off ps env a b)
  | .fixed l => .fixed (l.eval ps env)

def TTerm.inst (t : TTerm) : Term :=
  { slot := t.slot.eval ps env, frob := t.frob.eval ps env, lane := t.lane.inst ps env,
    gf := t.gf.map (·.eval ps env) }

def TLin.inst (l : TLin) : Lin :=
  let raw : Lin := { terms := l.terms.map (·.inst ps env), const := l.const }
  if l.sort then raw.canon else raw

def TRow.inst (r : TRow) : Row :=
  { start := r.start.eval ps env, count := r.count.eval ps env, a := r.a.inst ps env,
    b := r.b.inst ps env, c := r.c.inst ps env, dst := r.dst.map (·.eval ps env) }

end inst

def pairInst (ps env : List Nat) (p : Ex × Ex) : Nat × Nat := (p.1.eval ps env, p.2.eval ps env)

def TRegion.inst (ps env : List Nat) (r : TRegion) : Region :=
  { seg := r.seg.eval ps env, laneVars := r.laneVars.eval ps env, slotVars := r.slotVars.eval ps env,
    packed := r.packed, minRowVars := r.minRowVars.eval ps env, tailStart := r.tailStart.eval ps env,
    tailEnd := r.tailEnd.map (·.eval ps env), rows := r.rows.eval TRow.inst ps env }

def TLink.inst (ps env : List Nat) (l : TLink) : Link :=
  { srcSeg := l.srcSeg.eval ps env, srcBase := l.srcBase.eval ps env,
    srcStride := l.srcStride.eval ps env, dstSeg := l.dstSeg.eval ps env,
    dstBase := l.dstBase.eval ps env, dstStride := l.dstStride.eval ps env,
    count := l.count.eval ps env, pairs := l.pairs.eval pairInst ps env, copy := l.copy }

def tripleInst (ps env : List Nat) (p : Ex × Ex × Ex) : Nat × Nat × Nat :=
  (p.1.eval ps env, p.2.1.eval ps env, p.2.2.eval ps env)

def TXorLink.inst (ps env : List Nat) (t : TXorLink) : XorLink :=
  { aSeg := t.aSeg.eval ps env, aBase := t.aBase.eval ps env, aStride := t.aStride.eval ps env,
    bSeg := t.bSeg.eval ps env, bBase := t.bBase.eval ps env, bStride := t.bStride.eval ps env,
    cSeg := t.cSeg.eval ps env, cBase := t.cBase.eval ps env, cStride := t.cStride.eval ps env,
    count := t.count.eval ps env, words := t.words.eval tripleInst ps env }

def TWTerm.inst (ps env : List Nat) (t : TWTerm) : WTerm :=
  { word := t.word.eval ps env, op := t.op.eval ps env, lane := t.lane.inst ps env }

def TWLin.inst (ps env : List Nat) (l : TWLin) : WLin :=
  { terms := l.terms.eval TWTerm.inst ps env, const := l.const.eval ps env }

def TCross.inst (ps env : List Nat) (x : TCross) : Cross :=
  { seg := x.seg.eval ps env, word := x.word.eval ps env, wordVars := x.wordVars.eval ps env,
    laneVars := x.laneVars.eval ps env, laneBase := x.laneBase.eval ps env, op := x.op.eval ps env }

def TWRow.inst (ps env : List Nat) (r : TWRow) : WRow :=
  { start := r.start.eval ps env, count := r.count.eval ps env, a := r.a.inst ps env,
    b := r.b.inst ps env, c := r.c.inst ps env, dst := r.dst.map (·.eval ps env),
    cross := r.cross.map (·.inst ps env) }

def TWRegion.inst (ps env : List Nat) (r : TWRegion) : WRegion :=
  { seg := r.seg.eval ps env, laneVars := r.laneVars.eval ps env,
    wordVars := r.wordVars.eval ps env, rows := r.rows.eval TWRow.inst ps env }

def TCall.inst (ps env : List Nat) (c : TCall) : Call :=
  { seg := c.seg.eval ps env, tag := c.tag, params := c.params,
    ins := c.ins.eval pairInst ps env, outs := c.outs.eval pairInst ps env,
    stride := c.stride.eval ps env, count := c.count.eval ps env }

def TPerm.inst (ps env : List Nat) (p : TPerm) : Perm :=
  { seg := p.seg.eval ps env, src := p.src.eval ps env, dst := p.dst.eval ps env,
    stride := p.stride.eval ps env, count := p.count.eval ps env }

def TPublish.inst (ps env : List Nat) (p : TPublish) : Publish :=
  { seg := p.seg.eval ps env, pairs := p.pairs.eval pairInst ps env }

def TItem.inst (ps env : List Nat) : TItem → Item
  | .link l => .link (l.inst ps env)
  | .region r => .region (r.inst ps env)
  | .word r => .word (r.inst ps env)
  | .call c => .call (c.inst ps env)
  | .publish p => .publish (p.inst ps env)
  | .fill l => .fill (l.inst ps env)
  | .assign r => .assign (r.inst ps env)
  | .triple t => .triple (t.inst ps env)

/-- A Keccak-p template instantiates to its instances' call. -/
@[simp] theorem TItem.inst_perm (ps env : List Nat) (p : TPerm) :
    TItem.inst ps env (.perm p) = .perm (p.inst ps env) := rfl

/-- The piece a template denotes at parameter words `ps`. -/
def Tmpl.piece (t : Tmpl) (ps : List Nat) : Piece := ⟨t.eval TItem.inst ps []⟩

/-! ## Evaluation lemmas -/

section evalLemmas
variable (ps env : List Nat) (a b : Ex)
@[simp] theorem eval_ofNat (n : Nat) : Ex.eval ps env (no_index (OfNat.ofNat n : Ex)) = n := rfl
@[simp] theorem eval_add : (a + b).eval ps env = a.eval ps env + b.eval ps env := rfl
@[simp] theorem eval_sub : (a - b).eval ps env = a.eval ps env - b.eval ps env := rfl
@[simp] theorem eval_mul : (a * b).eval ps env = a.eval ps env * b.eval ps env := rfl
@[simp] theorem eval_div : (a / b).eval ps env = a.eval ps env / b.eval ps env := rfl
@[simp] theorem eval_mod : (a % b).eval ps env = a.eval ps env % b.eval ps env := rfl
end evalLemmas

@[simp] theorem flatMap_single {γ δ : Type} (f : γ → δ) : ∀ l : List γ, l.flatMap (fun j => [f j]) = l.map f
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, flatMap_single f l]

theorem eval_range_one {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat)
    (n : Ex) (x : α) :
    (Many.range n (.one x)).eval inst ps env =
      (List.range (n.eval ps env)).map fun j => inst ps (j :: env) x := by
  simp only [Many.eval]
  exact flatMap_single _ _

/-! ## The `SPG1` encoding

A sequence of little-endian 64-bit words, read only by
`dsig-sheetpan/src/lean_piece.rs`. -/

abbrev Out := Array UInt64

def putNat (o : Out) (n : Nat) : Out := o.push n.toUInt64

def Ex.put (o : Out) : Ex → Out
  | .lit n => putNat (o.push 0) n
  | .param i => i.put (o.push 1)
  | .var i => putNat (o.push 2) i
  | .add a b => b.put (a.put (o.push 3))
  | .sub a b => b.put (a.put (o.push 4))
  | .mul a b => b.put (a.put (o.push 5))
  | .div a b => b.put (a.put (o.push 6))
  | .mod a b => b.put (a.put (o.push 7))
  | .min a b => b.put (a.put (o.push 8))
  | .lt a b => b.put (a.put (o.push 9))
  | .bit a b => b.put (a.put (o.push 10))
  | .ite c a b => b.put (a.put (c.put (o.push 11)))
  | .shl a b => b.put (a.put (o.push 12))

def putOpt (o : Out) : Option Ex → Out
  | none => o.push 0
  | some e => e.put (o.push 1)

def putList (o : Out) (es : List Ex) : Out := es.foldl Ex.put (putNat o es.length)

def Many.put {α : Type} (f : Out → α → Out) : Out → Many α → Out
  | o, .nil => o.push 0
  | o, .one x => f (o.push 1) x
  | o, .app a b => b.put f (a.put f (o.push 2))
  | o, .range n body => body.put f (n.put (o.push 3))
  | o, .when c body => body.put f (c.put (o.push 4))
  | o, .bind v body => body.put f (v.put (o.push 5))
  | o, .iter n init next body after =>
    after.put f (body.put f (putList (putList (n.put (o.push 6)) init) next))

def TLane.put (o : Out) : TLane → Out
  | .same => o.push 0
  | .shift a b => b.put (a.put (o.push 1))
  | .child a b => b.put (a.put (o.push 2))
  | .stride4 a b => b.put (a.put (o.push 3))
  | .fixed l => l.put (o.push 4)

def TTerm.put (o : Out) (t : TTerm) : Out := putOpt (t.lane.put (t.frob.put (t.slot.put o))) t.gf

def TLin.put (o : Out) (l : TLin) : Out :=
  let o := ((((o.push l.const.c0).push l.const.c1).push l.const.c2).push l.const.c3).push l.const.c4
  l.terms.foldl TTerm.put (putNat (o.push (if l.sort then 1 else 0)) l.terms.length)

def TRow.put (o : Out) (r : TRow) : Out :=
  putOpt (r.c.put (r.b.put (r.a.put (r.count.put (r.start.put o))))) r.dst

def TRegion.put (o : Out) (r : TRegion) : Out :=
  let o := r.slotVars.put (r.laneVars.put (r.seg.put o))
  let o := putOpt (r.tailStart.put (r.minRowVars.put (o.push r.packed))) r.tailEnd
  r.rows.put TRow.put o

def TLink.put (o : Out) (l : TLink) : Out :=
  let o := l.srcStride.put (l.srcBase.put (l.srcSeg.put o))
  let o := l.dstStride.put (l.dstBase.put (l.dstSeg.put o))
  let o := (l.count.put o).push (if l.copy then 1 else 0)
  l.pairs.put (fun o p => p.2.put (p.1.put o)) o

def TWTerm.put (o : Out) (t : TWTerm) : Out := t.lane.put (t.op.put (t.word.put o))

def TWLin.put (o : Out) (l : TWLin) : Out := l.terms.put TWTerm.put (l.const.put o)

def TCross.put (o : Out) (x : TCross) : Out :=
  x.op.put (x.laneBase.put (x.laneVars.put (x.wordVars.put (x.word.put (x.seg.put o)))))

def TWRow.put (o : Out) (r : TWRow) : Out :=
  let o := putOpt (r.c.put (r.b.put (r.a.put (r.count.put (r.start.put o))))) r.dst
  match r.cross with
  | none => o.push 0
  | some x => x.put (o.push 1)

def TWRegion.put (o : Out) (r : TWRegion) : Out :=
  r.rows.put TWRow.put (r.wordVars.put (r.laneVars.put (r.seg.put o)))

/-- A length, then one word per byte. -/
def putBytes (o : Out) (bs : List UInt8) : Out :=
  bs.foldl (fun o b => o.push b.toUInt64) (putNat o bs.length)

def TCall.put (o : Out) (c : TCall) : Out :=
  let o := putBytes (putBytes (c.seg.put o) c.tag.toUTF8.toList) c.params
  let pair := fun (o : Out) (q : Ex × Ex) => q.2.put (q.1.put o)
  c.count.put (c.stride.put (c.outs.put pair (c.ins.put pair o)))

def TPublish.put (o : Out) (p : TPublish) : Out :=
  p.pairs.put (fun o q => q.2.put (q.1.put o)) (p.seg.put o)

def TXorLink.put (o : Out) (t : TXorLink) : Out :=
  let o := t.aStride.put (t.aBase.put (t.aSeg.put o))
  let o := t.bStride.put (t.bBase.put (t.bSeg.put o))
  let o := t.cStride.put (t.cBase.put (t.cSeg.put o))
  t.words.put (fun o p => p.2.2.put (p.2.1.put (p.1.put o))) (t.count.put o)

def TItem.put (o : Out) : TItem → Out
  | .link l => l.put (o.push 0)
  | .region r => r.put (o.push 1)
  | .word r => r.put (o.push 2)
  | .call c => c.put (o.push 3)
  | .publish p => p.put (o.push 4)
  | .fill l => l.put (o.push 5)
  | .assign r => r.put (o.push 6)
  | .triple t => t.put (o.push 7)

/-- ASCII `SPG1`, little-endian. -/
def magic : UInt64 := 0x31475053

def Tmpl.words (t : Tmpl) : Out := t.put TItem.put #[magic]

def wordBytes (b : ByteArray) (w : UInt64) : ByteArray :=
  (((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8

def Tmpl.bytes (t : Tmpl) : ByteArray :=
  t.words.foldl wordBytes (ByteArray.emptyWithCapacity (8 * t.words.size))

end Dsig.Sheetpan.Gen
