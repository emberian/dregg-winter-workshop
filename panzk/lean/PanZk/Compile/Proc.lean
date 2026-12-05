import PanZk.Compile.Frag

/-! # Procedure bodies: the fragment with scoped locals and abrupt completion

`Proc.Stmt` extends the compiled fragment with what the panLang translation emits for a
function body: `Dec` (a scoped local), `Return`, `Break`, `Continue` and `Tick`. Expressions are
the fragment's `FExp`.

`Proc.exec` is the unrolled semantics, in the same circuit shape as `mexec`: every statement runs
under an enable bit, and three flags in the state record a pending `Return`, `Break` or
`Continue`. A statement acts only when it is enabled and no flag is pending (`St.run`), so the
statements after an abrupt completion are executed but inert. A loop copy clears `Continue`
after its body, and clears `Break` and disables the remaining copies.

Variables are numbered slots `0 .. nvars - 1`. Which slots are declared is static: `Dec v` puts
`v` in scope for its body and restores the slot afterwards, so `Stmt.WF` carries the scope and
the state carries no "declared" bits. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake

set_option autoImplicit false

inductive Stmt where
  | skip
  | assign (i : Nat) (e : FExp)
  | store (addr val : FExp)
  | seq (a b : Stmt)
  | ite (c : FExp) (t e : Stmt)
  | while (bound : Nat) (c : FExp) (body : Stmt)
  | dec (v : Nat) (e : FExp) (body : Stmt)
  | ret (e : FExp)
  | brk
  | cont
  | tick
  deriving Repr

def Stmt.toCrep : Stmt → Crep.Prog
  | .skip => .Skip
  | .assign i e => .Assign i e.toCrep
  | .store a v => .Store a.toCrep v.toCrep
  | .seq a b => .Seq a.toCrep b.toCrep
  | .ite c t e => .If c.toCrep t.toCrep e.toCrep
  | .while _ c b => .While c.toCrep b.toCrep
  | .dec v e b => .Dec v e.toCrep b.toCrep
  | .ret e => .Return e.toCrep
  | .brk => .Break
  | .cont => .Continue
  | .tick => .Tick

/-- An expression reads only slots in `scope`, and shifts by less than 64. -/
def expWF (L : Layout) (scope : List Nat) : FExp → Prop
  | .const _ => True
  | .var i => i < L.nvars ∧ i ∈ scope
  | .load a => expWF L scope a
  | .op _ a b | .mul a b | .cmp _ a b => expWF L scope a ∧ expWF L scope b
  | .shift _ a n => n < 64 ∧ expWF L scope a

/-- Every variable read or assigned is a slot in scope; `dec v` brings `v` into scope. -/
def Stmt.WF (L : Layout) : List Nat → Stmt → Prop
  | _, .skip | _, .brk | _, .cont | _, .tick => True
  | sc, .assign i e => i < L.nvars ∧ i ∈ sc ∧ expWF L sc e
  | sc, .store a v => expWF L sc a ∧ expWF L sc v
  | sc, .seq a b => a.WF L sc ∧ b.WF L sc
  | sc, .ite c t e => expWF L sc c ∧ t.WF L sc ∧ e.WF L sc
  | sc, .while _ c b => expWF L sc c ∧ b.WF L sc
  | sc, .dec v e b => v < L.nvars ∧ expWF L sc e ∧ b.WF L (v :: sc)
  | sc, .ret e => expWF L sc e

/-- Every loop bound is at least `k` (see `FStmt.Fits`). -/
def Stmt.Fits (k : Nat) : Stmt → Prop
  | .skip | .assign _ _ | .store _ _ | .ret _ | .brk | .cont | .tick => True
  | .seq a b => a.Fits k ∧ b.Fits k
  | .ite _ t e => t.Fits k ∧ e.Fits k
  | .while n _ b => k ≤ n ∧ b.Fits k
  | .dec _ _ b => b.Fits k

/-- The fragment state with the three completion flags and the returned word. -/
structure St where
  m : MSt
  ret : Bool
  rv : Word
  brk : Bool
  cnt : Bool
  deriving Repr

/-- No abrupt completion is pending. -/
def St.run (s : St) : Bool := !s.ret && !s.brk && !s.cnt

/-- The crepLang result a state stands for. -/
def St.result (s : St) : Option CrepResult :=
  if s.ret then some (.Return (.Word s.rv))
  else if s.brk then some .Break
  else if s.cnt then some .Continue
  else none

/-- A loop unrolled `n` times (compare `mloop`). A copy whose body broke disables the rest. -/
def loop (L : Layout) (c : FExp) (body : Bool → St → St) : Nat → Bool → St → St
  | 0, en, s =>
    let g := en && s.run
    let r := c.eval L s.m
    { s with m := { s.m with ok := s.m.ok && (!g || (r.2 && r.1 == 0)) } }
  | n + 1, en, s =>
    let g := en && s.run
    let r := c.eval L s.m
    let live := g && r.1 != 0
    let s1 : St :=
      { s with m := { s.m with
          ok := s.m.ok && (!g || r.2) && (!live || s.m.clock != 0)
          clock := if live then s.m.clock - 1 else s.m.clock } }
    let s2 := body live s1
    let s3 : St := { s2 with cnt := s2.cnt && !live, brk := s2.brk && !live }
    loop L c body n (live && !s2.brk) s3

/-- The unrolled semantics of a procedure body under the enable bit `en`. -/
def exec (L : Layout) : Stmt → Bool → St → St
  | .skip, _, s => s
  | .assign i e, en, s =>
    let g := en && s.run
    let r := e.eval L s.m
    { s with m := { s.m with
        vars := if g then s.m.vars.set i r.1 else s.m.vars
        ok := s.m.ok && (!g || r.2) } }
  | .store a v, en, s =>
    let g := en && s.run
    let ra := a.eval L s.m
    let rv := v.eval L s.m
    { s with m := { s.m with
        mem := selStore g s.m.mem L.base ra.1 rv.1
        ok := s.m.ok && (!g || (ra.2 && rv.2 && (selLoad s.m.mem L.base ra.1).2)) } }
  | .seq a b, en, s => exec L b en (exec L a en s)
  | .ite c t e, en, s =>
    let g := en && s.run
    let r := c.eval L s.m
    let nz := r.1 != 0
    let s0 : St := { s with m := { s.m with ok := s.m.ok && (!g || r.2) } }
    exec L e (g && !nz) (exec L t (g && nz) s0)
  | .while n c b, en, s => loop L c (exec L b) n en s
  | .dec v e b, en, s =>
    let g := en && s.run
    let r := e.eval L s.m
    let s1 : St := { s with m := { s.m with
        vars := if g then s.m.vars.set v r.1 else s.m.vars
        ok := s.m.ok && (!g || r.2) } }
    let s2 := exec L b g s1
    { s2 with m := { s2.m with vars := s2.m.vars.set v (s.m.vars.getD v 0) } }
  | .ret e, en, s =>
    let g := en && s.run
    let r := e.eval L s.m
    { s with
      m := { s.m with ok := s.m.ok && (!g || r.2) }
      ret := s.ret || g
      rv := if g then r.1 else s.rv }
  | .brk, en, s => { s with brk := s.brk || (en && s.run) }
  | .cont, en, s => { s with cnt := s.cnt || (en && s.run) }
  | .tick, en, s =>
    let g := en && s.run
    { s with m := { s.m with
        ok := s.m.ok && (!g || s.m.clock != 0)
        clock := if g then s.m.clock - 1 else s.m.clock } }

/-- The body of the function a program enters: crepLang's `Call none f []` on a function with no
parameters and this body. The call needs a nonzero clock and decrements it, the body runs with
no locals in scope, and it must end in `Return`. -/
def execEntry (L : Layout) (body : Stmt) (s : St) : St :=
  let s1 : St := { s with m := { s.m with
      ok := s.m.ok && s.m.clock != 0
      clock := s.m.clock - 1 } }
  let s2 := exec L body true s1
  { s2 with m := { s2.m with ok := s2.m.ok && s2.ret } }

end PanZk.Compile.Proc
