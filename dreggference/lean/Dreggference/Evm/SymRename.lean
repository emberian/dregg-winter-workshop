-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymExtend
import Dreggference.Evm.SymMatch

/-!
# Renaming observations: one template serves every instance

`rename f` maps every observation index (`Expr.obs`, the return data of a call `Expr.rdsize`,
`Data.rd`, the observations a tree binds) and every memory snapshot index (`Mem.entry`,
`Size.entry`) through `f`. A renamed expression read in an environment is the expression read in
the environment pulled back along `f` (`Expr.eval_rename`, `Env.comap`), and so is a renamed tree's
run (`Tree.run_rename`).

`lift_rename`: in `exec`, lifting from a state renamed by a shift `(b + ·)` gives the renamed tree,
and at a stop the renamed stop. So the instance of a segment template at atom base `b`
(`Seg.segEntryAt b`) is the template (`b = 0`) renamed, and what a receiver proves of the template
holds of every instance in the environment of its frame.
-/

namespace Dreggference.Evm.Sym

open Jaune

set_option autoImplicit false

/-- A copy's source with its call index renamed. -/
def Src.rename (f : Nat → Nat) : Src → Src
  | .rd j => .rd (f j)
  | .out j => .out (f j)
  | s => s

mutual
def Expr.rename (f : Nat → Nat) : Expr → Expr
  | .lit n => .lit n
  | .arg b o => .arg (b.rename f) o
  | .env e => .env e
  | .obs i => .obs (f i)
  | .op1 o a => .op1 o (a.rename f)
  | .op2 o a b => .op2 o (a.rename f) (b.rename f)
  | .op3 o a b c => .op3 o (a.rename f) (b.rename f) (c.rename f)
  | .keccak ws => .keccak (ws.rename f)
  | .load h k => .load (h.rename f) (k.rename f)
  | .word d => .word (d.rename f)
  | .rdsize j => .rdsize (f j)
  | .keccakR h x l => .keccakR (h.rename f) (x.rename f) (l.rename f)
def Data.rename (f : Nat → Nat) : Data → Data
  | .nil => .nil
  | .cons w ws => .cons (w.rename f) (ws.rename f)
  | .part e s l ws => .part (e.rename f) s l (ws.rename f)
  | .cd b o l ws => .cd (b.rename f) o l (ws.rename f)
  | .lit bs ws => .lit bs (ws.rename f)
  | .rd j o l ws => .rd (f j) o l (ws.rename f)
  | .zeros l ws => .zeros l (ws.rename f)
  | .mem h c o l ws => .mem (h.rename f) (c.rename f) o l (ws.rename f)
def Store.rename (f : Nat → Nat) : Store → Store
  | .init => .init
  | .write h k v => .write (h.rename f) (k.rename f) (v.rename f)
def Mem.rename (f : Nat → Nat) : Mem → Mem
  | .zero => .zero
  | .entry b => .entry (f b)
  | .write h c o d => .write (h.rename f) (c.rename f) o (d.rename f)
  | .copy h c s o l => .copy (h.rename f) (c.rename f) (s.rename f) (o.rename f) (l.rename f)
end

def Size.rename (f : Nat → Nat) : Size → Size
  | .lit n => .lit n
  | .entry b => .entry (f b)
  | .after s x l => .after (s.rename f) (x.rename f) l
  | .afterR s x l => .afterR (s.rename f) (x.rename f) (l.rename f)

/-- The environment read through `f`: observation, return data and snapshot `i` are the
environment's `f i`. -/
def Env.comap (env : Env) (f : Nat → Nat) : Env :=
  { env with obs := fun i => env.obs (f i), rd := fun j => env.rd (f j),
             mem := fun b => env.mem (f b), msize := fun b => env.msize (f b) }

@[simp] theorem Env.comap_ctx (env : Env) (f : Nat → Nat) : (env.comap f).ctx = env.ctx := rfl
@[simp] theorem Env.comap_store (env : Env) (f : Nat → Nat) : (env.comap f).store = env.store := rfl
@[simp] theorem Env.comap_obs (env : Env) (f : Nat → Nat) (i : Nat) : (env.comap f).obs i = env.obs (f i) := rfl
@[simp] theorem Env.comap_rd (env : Env) (f : Nat → Nat) (i : Nat) : (env.comap f).rd i = env.rd (f i) := rfl
@[simp] theorem Env.comap_mem (env : Env) (f : Nat → Nat) (i : Nat) : (env.comap f).mem i = env.mem (f i) := rfl
@[simp] theorem Env.comap_msize (env : Env) (f : Nat → Nat) (i : Nat) :
    (env.comap f).msize i = env.msize (f i) := rfl

theorem Src.byte_rename (env : Env) (f : Nat → Nat) (m : Nat → UInt8) (s : Src) (i : Nat) :
    (s.rename f).byte env m i = s.byte (env.comap f) m i := by
  cases s <;> rfl

theorem Src.count_rename (env : Env) (f : Nat → Nat) (s : Src) (n : Nat) :
    (s.rename f).count env n = s.count (env.comap f) n := by
  cases s <;> rfl

theorem Src.rename_comp (f g : Nat → Nat) (s : Src) : (s.rename f).rename g = s.rename (g ∘ f) := by
  cases s <;> rfl

theorem Src.rename_id (s : Src) : s.rename id = s := by
  cases s <;> rfl

mutual
theorem Expr.eval_rename (env : Env) (f : Nat → Nat) : ∀ e : Expr, (e.rename f).eval env = e.eval (env.comap f)
  | .lit _ => rfl
  | .arg b o => by simp only [Expr.rename, Expr.eval, Expr.eval_rename env f b, Env.comap_ctx]
  | .env _ => rfl
  | .obs _ => rfl
  | .op1 o a => by simp only [Expr.rename, Expr.eval, Expr.eval_rename env f a, Env.comap_ctx]
  | .op2 o a b => by simp only [Expr.rename, Expr.eval, Expr.eval_rename env f a, Expr.eval_rename env f b]
  | .op3 o a b c => by
    simp only [Expr.rename, Expr.eval, Expr.eval_rename env f a, Expr.eval_rename env f b,
      Expr.eval_rename env f c]
  | .keccak ws => by simp only [Expr.rename, Expr.eval, Data.bytes_rename env f ws]
  | .load h k => by simp only [Expr.rename, Expr.eval, Store.eval_rename env f h, Expr.eval_rename env f k]
  | .word d => by simp only [Expr.rename, Expr.eval, Data.bytes_rename env f d]
  | .rdsize _ => rfl
  | .keccakR h x l => by
    simp only [Expr.rename, Expr.eval, Mem.byte_rename env f h, Expr.eval_rename env f x,
      Expr.eval_rename env f l]
theorem Data.bytes_rename (env : Env) (f : Nat → Nat) : ∀ d : Data, (d.rename f).bytes env = d.bytes (env.comap f)
  | .nil => rfl
  | .cons w ws => by simp only [Data.rename, Data.bytes, Expr.eval_rename env f w, Data.bytes_rename env f ws]
  | .part e s l ws => by
    simp only [Data.rename, Data.bytes, Expr.eval_rename env f e, Data.bytes_rename env f ws]
  | .cd b o l ws => by
    simp only [Data.rename, Data.bytes, Expr.eval_rename env f b, Data.bytes_rename env f ws, Env.comap_ctx]
  | .lit bs ws => by simp only [Data.rename, Data.bytes, Data.bytes_rename env f ws]
  | .rd j o l ws => by simp only [Data.rename, Data.bytes, Data.bytes_rename env f ws, Env.comap_rd]
  | .zeros l ws => by simp only [Data.rename, Data.bytes, Data.bytes_rename env f ws]
  | .mem h c o l ws => by
    simp only [Data.rename, Data.bytes, Mem.byte_rename env f h, Expr.eval_rename env f c,
      Data.bytes_rename env f ws]
theorem Store.eval_rename (env : Env) (f : Nat → Nat) : ∀ h : Store, (h.rename f).eval env = h.eval (env.comap f)
  | .init => rfl
  | .write h k v => by
    funext x
    simp only [Store.rename, Store.eval, Store.eval_rename env f h, Expr.eval_rename env f k,
      Expr.eval_rename env f v]
theorem Mem.byte_rename (env : Env) (f : Nat → Nat) : ∀ h : Mem, (h.rename f).byte env = h.byte (env.comap f)
  | .zero => rfl
  | .entry _ => rfl
  | .write h c o d => by
    funext j
    simp only [Mem.rename, Mem.byte, Mem.byte_rename env f h, Expr.eval_rename env f c,
      Data.bytes_rename env f d]
  | .copy h c s o l => by
    funext j
    simp only [Mem.rename, Mem.byte, Mem.byte_rename env f h, Expr.eval_rename env f c,
      Expr.eval_rename env f o, Expr.eval_rename env f l, Src.byte_rename, Src.count_rename]
end

theorem Size.eval_rename (env : Env) (f : Nat → Nat) : ∀ s : Size, (s.rename f).eval env = s.eval (env.comap f)
  | .lit _ => rfl
  | .entry _ => rfl
  | .after s x l => by simp only [Size.rename, Size.eval, Size.eval_rename env f s, Expr.eval_rename env f x]
  | .afterR s x l => by
    simp only [Size.rename, Size.eval, Size.eval_rename env f s, Expr.eval_rename env f x,
      Expr.eval_rename env f l]

theorem Mem.range_rename (env : Env) (f : Nat → Nat) (h : Mem) (x l : Expr) :
    Mem.range env (h.rename f) (x.rename f) (l.rename f) = Mem.range (env.comap f) h x l := by
  simp only [Mem.range, Mem.byte_rename, Expr.eval_rename]

mutual
theorem Expr.rename_comp (f g : Nat → Nat) : ∀ e : Expr, (e.rename f).rename g = e.rename (g ∘ f)
  | .lit _ => rfl
  | .arg b o => by simp only [Expr.rename, Expr.rename_comp f g b]
  | .env _ => rfl
  | .obs _ => rfl
  | .op1 o a => by simp only [Expr.rename, Expr.rename_comp f g a]
  | .op2 o a b => by simp only [Expr.rename, Expr.rename_comp f g a, Expr.rename_comp f g b]
  | .op3 o a b c => by
    simp only [Expr.rename, Expr.rename_comp f g a, Expr.rename_comp f g b, Expr.rename_comp f g c]
  | .keccak ws => by simp only [Expr.rename, Data.rename_comp f g ws]
  | .load h k => by simp only [Expr.rename, Store.rename_comp f g h, Expr.rename_comp f g k]
  | .word d => by simp only [Expr.rename, Data.rename_comp f g d]
  | .rdsize _ => rfl
  | .keccakR h x l => by
    simp only [Expr.rename, Mem.rename_comp f g h, Expr.rename_comp f g x, Expr.rename_comp f g l]
theorem Data.rename_comp (f g : Nat → Nat) : ∀ d : Data, (d.rename f).rename g = d.rename (g ∘ f)
  | .nil => rfl
  | .cons w ws => by simp only [Data.rename, Expr.rename_comp f g w, Data.rename_comp f g ws]
  | .part e s l ws => by simp only [Data.rename, Expr.rename_comp f g e, Data.rename_comp f g ws]
  | .cd b o l ws => by simp only [Data.rename, Expr.rename_comp f g b, Data.rename_comp f g ws]
  | .lit bs ws => by simp only [Data.rename, Data.rename_comp f g ws]
  | .rd j o l ws => by simp only [Data.rename, Data.rename_comp f g ws]; rfl
  | .zeros l ws => by simp only [Data.rename, Data.rename_comp f g ws]
  | .mem h c o l ws => by
    simp only [Data.rename, Mem.rename_comp f g h, Expr.rename_comp f g c, Data.rename_comp f g ws]
theorem Store.rename_comp (f g : Nat → Nat) : ∀ h : Store, (h.rename f).rename g = h.rename (g ∘ f)
  | .init => rfl
  | .write h k v => by
    simp only [Store.rename, Store.rename_comp f g h, Expr.rename_comp f g k, Expr.rename_comp f g v]
theorem Mem.rename_comp (f g : Nat → Nat) : ∀ h : Mem, (h.rename f).rename g = h.rename (g ∘ f)
  | .zero => rfl
  | .entry _ => rfl
  | .write h c o d => by
    simp only [Mem.rename, Mem.rename_comp f g h, Expr.rename_comp f g c, Data.rename_comp f g d]
  | .copy h c s o l => by
    simp only [Mem.rename, Mem.rename_comp f g h, Expr.rename_comp f g c, Src.rename_comp,
      Expr.rename_comp f g o, Expr.rename_comp f g l]
end

mutual
theorem Expr.rename_id : ∀ e : Expr, e.rename id = e
  | .lit _ => rfl
  | .arg b o => by simp only [Expr.rename, Expr.rename_id b]
  | .env _ => rfl
  | .obs _ => rfl
  | .op1 o a => by simp only [Expr.rename, Expr.rename_id a]
  | .op2 o a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | .op3 o a b c => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b, Expr.rename_id c]
  | .keccak ws => by simp only [Expr.rename, Data.rename_id ws]
  | .load h k => by simp only [Expr.rename, Store.rename_id h, Expr.rename_id k]
  | .word d => by simp only [Expr.rename, Data.rename_id d]
  | .rdsize _ => rfl
  | .keccakR h x l => by simp only [Expr.rename, Mem.rename_id h, Expr.rename_id x, Expr.rename_id l]
theorem Data.rename_id : ∀ d : Data, d.rename id = d
  | .nil => rfl
  | .cons w ws => by simp only [Data.rename, Expr.rename_id w, Data.rename_id ws]
  | .part e s l ws => by simp only [Data.rename, Expr.rename_id e, Data.rename_id ws]
  | .cd b o l ws => by simp only [Data.rename, Expr.rename_id b, Data.rename_id ws]
  | .lit bs ws => by simp only [Data.rename, Data.rename_id ws]
  | .rd j o l ws => by simp only [Data.rename, Data.rename_id ws]; rfl
  | .zeros l ws => by simp only [Data.rename, Data.rename_id ws]
  | .mem h c o l ws => by simp only [Data.rename, Mem.rename_id h, Expr.rename_id c, Data.rename_id ws]
theorem Store.rename_id : ∀ h : Store, h.rename id = h
  | .init => rfl
  | .write h k v => by simp only [Store.rename, Store.rename_id h, Expr.rename_id k, Expr.rename_id v]
theorem Mem.rename_id : ∀ h : Mem, h.rename id = h
  | .zero => rfl
  | .entry _ => rfl
  | .write h c o d => by simp only [Mem.rename, Mem.rename_id h, Expr.rename_id c, Data.rename_id d]
  | .copy h c s o l => by
    simp only [Mem.rename, Mem.rename_id h, Expr.rename_id c, Src.rename_id, Expr.rename_id o,
      Expr.rename_id l]
end

/-- The shift by `b` has a left inverse, so renaming by it is injective. -/
theorem shift_left_inv (b : Nat) : (fun x => x - b) ∘ (fun x => b + x) = id := by
  funext x; simp

theorem Expr.rename_shift_inj {b : Nat} {e e' : Expr}
    (h : e.rename (b + ·) = e'.rename (b + ·)) : e = e' := by
  have := congrArg (Expr.rename (· - b)) h
  rwa [Expr.rename_comp, Expr.rename_comp, shift_left_inv, Expr.rename_id, Expr.rename_id] at this

theorem Expr.rename_shift_eq_iff {b : Nat} {e e' : Expr} :
    e.rename (b + ·) = e'.rename (b + ·) ↔ e = e' :=
  ⟨Expr.rename_shift_inj, fun h => h ▸ rfl⟩

def Tree.rename (f : Nat → Nat) : Tree → Tree
  | .charge n k => .charge n (k.rename f)
  | .grow n s rs k => .grow n (s.rename f) (rs.map fun r => (r.1.rename f, r.2)) (k.rename f)
  | .sload key k => .sload (key.rename f) (k.rename f)
  | .sstore key v k => .sstore (key.rename f) (v.rename f) (k.rename f)
  | .log ts d k => .log (ts.map (·.rename f)) (d.rename f) (k.rename f)
  | .branch c nz z => .branch (c.rename f) (nz.rename f) (z.rename f)
  | .guard c d k => .guard (c.rename f) d (k.rename f)
  | .eff op args out k => .eff op (args.map (·.rename f)) (out.map f) (k.rename f)
  | .extcopy args s j k => .extcopy (args.map (·.rename f)) (s.rename f) (f j) (k.rename f)
  | .call op args s input i n k =>
    .call op (args.map (·.rename f)) (s.rename f) (input.rename f) (f i) n (k.rename f)
  | .ret d n => .ret (d.rename f) n
  | .revert d n => .revert (d.rename f) n
  | .stop => .stop
  | .selfdestruct x s => .selfdestruct (x.rename f) (s.rename f)
  | .invalid => .invalid
  | .growR n w b len s rs k =>
    .growR n w b (len.rename f) (s.rename f) (rs.map fun r => (r.1.rename f, r.2.rename f)) (k.rename f)
  | .logR ts h x l k => .logR (ts.map (·.rename f)) (h.rename f) (x.rename f) (l.rename f) (k.rename f)
  | .callR op args s h i k => .callR op (args.map (·.rename f)) (s.rename f) (h.rename f) (f i) (k.rename f)
  | .retR h x l => .retR (h.rename f) (x.rename f) (l.rename f)
  | .revertR h x l => .revertR (h.rename f) (x.rename f) (l.rename f)

theorem map_eval_rename (env : Env) (f : Nat → Nat) (l : List Expr) :
    (l.map (·.rename f)).map (Expr.eval env) = l.map (Expr.eval (env.comap f)) := by
  simp [Expr.eval_rename]

/-- **A renamed tree runs as the tree in the environment read through `f`.** -/
theorem Tree.run_rename (env : Env) (f : Nat → Nat) :
    ∀ (t : Tree) (e : Frame.State), (t.rename f).run env e = t.run (env.comap f) e := by
  intro t
  induction t <;> intro e <;>
    simp only [Tree.rename, Tree.run, List.map_map, Function.comp_def, Expr.eval_rename,
      Size.eval_rename, Data.bytes_rename, Mem.byte_rename, Mem.range_rename, Env.comap_ctx, Env.comap_rd,
      Env.comap_obs, *] <;> rfl

/-- The symbolic state renamed: its expressions, memory, size and storage, its next observation
index and its return data's call. -/
def SymState.rename (f : Nat → Nat) (σ : SymState) : SymState :=
  { σ with stack := σ.stack.map (·.rename f), mem := σ.mem.rename f, msize := σ.msize.rename f,
           store := σ.store.rename f, obs := f σ.obs, rd := σ.rd.map f }

/-- **A frame state is the renamed symbolic state in `env` exactly when it is the symbolic state in
the environment read through `f`.** -/
theorem match_rename_iff (env : Env) (f : Nat → Nat) (σ : SymState) (s : Frame.State) :
    Match env (σ.rename f) s ↔ Match (env.comap f) σ s := by
  constructor
  · intro h
    exact { stack := by rw [h.stack]; simp [SymState.rename, Expr.eval_rename]
            len := by simpa [SymState.rename] using h.len
            mem := by rw [h.mem]; simp [SymState.rename, Mem.byte_rename]
            size := by rw [h.size]; simp [SymState.rename, Size.eval_rename]
            aligned := by simpa [SymState.rename, Size.eval_rename] using h.aligned
            store := fun hc k => by
              have := h.store (by simpa [SymState.rename] using hc) k
              simpa [SymState.rename, Store.eval_rename] using this
            rd := fun j hj => by
              have := h.rd (f j) (by simp [SymState.rename, hj])
              simpa using this }
  · intro h
    exact { stack := by rw [h.stack]; simp [SymState.rename, Expr.eval_rename]
            len := by simpa [SymState.rename] using h.len
            mem := by rw [h.mem]; simp [SymState.rename, Mem.byte_rename]
            size := by rw [h.size]; simp [SymState.rename, Size.eval_rename]
            aligned := by simpa [SymState.rename, Size.eval_rename] using h.aligned
            store := fun hc k => by
              have := h.store (by simpa [SymState.rename] using hc) k
              simpa [SymState.rename, Store.eval_rename] using this
            rd := fun j hj => by
              simp only [SymState.rename, Option.map_eq_some_iff] at hj
              obtain ⟨j', hj', rfl⟩ := hj
              simpa using h.rd j' hj' }

/-- **A renamed tree describes the run from the renamed state in `env` exactly when the tree
describes it from the state in the environment read through `f`.** -/
theorem cont_rename_iff (env : Env) (f : Nat → Nat) (σ : SymState) (t : Tree) :
    Cont env (σ.rename f) (t.rename f) ↔ Cont (env.comap f) σ t := by
  constructor
  · intro h s hs
    have := h s ((match_rename_iff env f σ s).2 hs)
    simpa [SymState.rename, Tree.run_rename] using this
  · intro h s hs
    have := h s ((match_rename_iff env f σ s).1 hs)
    simpa [SymState.rename, Tree.run_rename] using this

/-! ## The lifter commutes with a shift of the observations -/

section Shift

variable (b : Nat)

@[simp] theorem Expr.rename_shift_eq_iff' {e e' : Expr} :
    e.rename (fun x => b + x) = e'.rename (fun x => b + x) ↔ e = e' :=
  Expr.rename_shift_eq_iff

theorem Data.mkPart_rename (e : Expr) (s l : Nat) (ws : Data) :
    (Data.mkPart e s l ws).rename (b + ·) = Data.mkPart (e.rename (b + ·)) s l (ws.rename (b + ·)) := by
  unfold Data.mkPart Data.wordPart
  cases ws <;> simp only [Data.rename] <;> (repeat' split) <;> simp_all [Data.rename]

theorem Data.wordPart_rename (e : Expr) (s l : Nat) (ws : Data) :
    (Data.wordPart e s l ws).rename (b + ·) = Data.wordPart (e.rename (b + ·)) s l (ws.rename (b + ·)) := by
  unfold Data.wordPart; (repeat' split) <;> simp [Data.rename]

theorem Data.mkCd_rename (c : Expr) (o l : Nat) (ws : Data) :
    (Data.mkCd c o l ws).rename (b + ·) = Data.mkCd (c.rename (b + ·)) o l (ws.rename (b + ·)) := by
  unfold Data.mkCd
  cases ws <;> simp only [Data.rename] <;> (repeat' split) <;> simp_all [Data.rename]

theorem Data.mkRd_rename (j o l : Nat) (ws : Data) :
    (Data.mkRd j o l ws).rename (b + ·) = Data.mkRd (b + j) o l (ws.rename (b + ·)) := by
  unfold Data.mkRd
  cases ws <;> simp only [Data.rename] <;> (repeat' split) <;> simp_all [Data.rename]

theorem Data.mkLit_rename (bs : List UInt8) (ws : Data) :
    (Data.mkLit bs ws).rename (b + ·) = Data.mkLit bs (ws.rename (b + ·)) := by
  unfold Data.mkLit
  cases bs <;> cases ws <;> simp [Data.rename]

theorem Data.mkZeros_rename (l : Nat) (ws : Data) :
    (Data.mkZeros l ws).rename (b + ·) = Data.mkZeros l (ws.rename (b + ·)) := by
  unfold Data.mkZeros
  cases ws <;> simp only [Data.rename] <;> (repeat' split) <;> simp_all [Data.rename]

theorem Data.mkMem_rename (h : Mem) (c : Expr) (o l : Nat) (ws : Data) :
    (Data.mkMem h c o l ws).rename (b + ·) =
      Data.mkMem (h.rename (b + ·)) (c.rename (b + ·)) o l (ws.rename (b + ·)) := by
  unfold Data.mkMem; (repeat' split) <;> simp [Data.rename]

theorem Data.cat_rename : ∀ (d e : Data),
    (d.cat e).rename (b + ·) = (d.rename (b + ·)).cat (e.rename (b + ·))
  | .nil, _ => rfl
  | .cons w ws, e => by simp only [Data.cat, Data.rename, Data.cat_rename ws e]
  | .part x s l ws, e => by simp only [Data.cat, Data.rename, Data.mkPart_rename, Data.cat_rename ws e]
  | .cd c o l ws, e => by simp only [Data.cat, Data.rename, Data.mkCd_rename, Data.cat_rename ws e]
  | .lit bs ws, e => by simp only [Data.cat, Data.rename, Data.mkLit_rename, Data.cat_rename ws e]
  | .rd j o l ws, e => by simp only [Data.cat, Data.rename, Data.mkRd_rename, Data.cat_rename ws e]
  | .zeros l ws, e => by simp only [Data.cat, Data.rename, Data.mkZeros_rename, Data.cat_rename ws e]
  | .mem h c o l ws, e => by simp only [Data.cat, Data.rename, Data.mkMem_rename, Data.cat_rename ws e]

theorem Data.slice_rename : ∀ (d : Data) (a l : Nat),
    (d.slice a l).rename (b + ·) = (d.rename (b + ·)).slice a l
  | .nil, a, l => by
    show (Data.nil.slice a l).rename _ = Data.nil.slice a l
    rw [Data.slice]; split <;> rfl
  | .cons w ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkPart_rename, Data.slice_rename ws]
  | .part x s n ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkPart_rename, Data.slice_rename ws]
  | .cd c o n ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkCd_rename, Data.slice_rename ws]
  | .lit bs ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkLit_rename, Data.slice_rename ws]
  | .rd j o n ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkRd_rename, Data.slice_rename ws]
  | .zeros n ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkZeros_rename, Data.slice_rename ws]
  | .mem h c o n ws, a, l => by
    rw [Data.slice, Data.rename, Data.slice]
    (repeat' split) <;> simp only [Data.rename, Data.mkMem_rename, Data.slice_rename ws]

@[simp] theorem Expr.rename_eq_lit {f : Nat → Nat} {e : Expr} {n : Nat} : e.rename f = .lit n ↔ e = .lit n := by
  cases e <;> simp [Expr.rename]

theorem mk_rename (cfg : Cfg) (e : Expr) : mk cfg (e.rename (b + ·)) = (mk cfg e).rename (b + ·) := by
  cases e with
  | op1 o a =>
    cases a <;> simp only [Expr.rename, mk] <;> (repeat' split) <;> simp_all [Expr.rename]
  | op2 o a c =>
    cases a <;> cases c <;> simp only [Expr.rename, mk] <;> (repeat' split) <;> simp_all [Expr.rename]
  | env x =>
    cases x <;> simp only [Expr.rename, mk] <;> (repeat' split) <;> simp_all [Expr.rename]
  | _ => simp only [Expr.rename, mk]

theorem Data.size_rename : ∀ d : Data, (d.rename (b + ·)).size = d.size
  | .nil => rfl
  | .cons _ ws | .part _ _ _ ws | .cd _ _ _ ws | .lit _ ws | .rd _ _ _ ws | .zeros _ ws | .mem _ _ _ _ ws => by
    simp only [Data.rename, Data.size, Data.size_rename ws]

theorem wordOf_rename (d : Data) : wordOf (d.rename (b + ·)) = (wordOf d).rename (b + ·) := by
  cases d with
  | cons w ws => cases ws <;> simp [Data.rename, wordOf, Expr.rename]
  | cd c o l ws =>
    cases ws <;> simp only [Data.rename, wordOf, Expr.rename] <;> (repeat' split) <;> simp_all [Expr.rename, Data.rename]
  | zeros l ws =>
    cases ws <;> simp only [Data.rename, wordOf, Expr.rename] <;> (repeat' split) <;> simp_all [Expr.rename, Data.rename]
  | lit bs ws =>
    cases ws <;> simp only [Data.rename, wordOf, Expr.rename] <;> (repeat' split) <;> simp_all [Expr.rename, Data.rename]
  | _ => simp [Data.rename, wordOf, Expr.rename]

theorem offBase_rename (x : Expr) : offBase (x.rename (b + ·)) = (offBase x).rename (b + ·) := by
  cases x <;> rfl

theorem offDisp_rename (x : Expr) : offDisp (x.rename (b + ·)) = offDisp x := by
  cases x <;> rfl

theorem Mem.put_rename (h : Mem) (x : Expr) (d : Data) :
    (h.put x d).rename (b + ·) = (h.rename (b + ·)).put (x.rename (b + ·)) (d.rename (b + ·)) := by
  simp only [Mem.put, Mem.rename, offBase_rename, offDisp_rename]

theorem readLit_rename : ∀ (h : Mem) (off len : Nat),
    (readLit h off len).rename (b + ·) = readLit (h.rename (b + ·)) off len
  | .zero, off, len => by simp only [readLit, Mem.rename, Data.mkZeros_rename]; rfl
  | .entry _, off, len => by simp only [readLit, Mem.rename, Data.mkMem_rename]; rfl
  | .write h c o d, off, len => by
    cases c with
    | lit n =>
      simp only [Mem.rename, Expr.rename, readLit]
      simp only [Data.size_rename]
      (repeat' split) <;>
        simp_all [Data.rename, Data.cat_rename, Data.slice_rename, readLit_rename h,
          Data.mkMem_rename, Mem.rename, Expr.rename] <;> (try (exfalso; omega))
    | _ => simp [Mem.rename, Expr.rename, readLit, Data.mkMem_rename, Data.rename]
  | .copy h c s o l, off, len => by simp only [readLit, Mem.rename, Data.mkMem_rename]; rfl

theorem readSym_rename (h : Mem) (x : Expr) (len : Nat) :
    (readSym h x len).rename (b + ·) = readSym (h.rename (b + ·)) (x.rename (b + ·)) len := by
  cases h with
  | zero => simp only [readSym, Mem.rename, Data.mkZeros_rename]; rfl
  | entry _ => simp only [readSym, Mem.rename, Data.mkMem_rename]; rfl
  | write h c o d =>
    cases o with
    | zero =>
      simp only [readSym, Mem.rename, Expr.rename_shift_eq_iff', Data.size_rename]
      split <;> simp [Data.slice_rename, Data.mkMem_rename, Mem.rename, Data.rename]
    | succ o => simp only [readSym, Mem.rename, Data.mkMem_rename]; rfl
  | copy h c s o l => simp only [readSym, Mem.rename, Data.mkMem_rename]; rfl

theorem readAt_rename (h : Mem) (x : Expr) (len : Nat) :
    (readAt h x len).rename (b + ·) = readAt (h.rename (b + ·)) (x.rename (b + ·)) len := by
  cases x with
  | lit o => simp only [readAt, Expr.rename, readLit_rename]
  | _ => simp only [readAt, Expr.rename, readSym_rename]

theorem Size.grow_rename (sz : Size) (x : Expr) (l : Nat) :
    (sz.grow x l).rename (b + ·) = (sz.rename (b + ·)).grow (x.rename (b + ·)) l := by
  unfold Size.grow
  cases sz <;> cases x <;> simp only [Size.rename, Expr.rename] <;> (repeat' split) <;>
    simp_all [Size.rename, Expr.rename]

theorem Size.grows_rename : ∀ (sz : Size) (rs : List (Expr × Nat)),
    (sz.grows rs).rename (b + ·) = (sz.rename (b + ·)).grows (rs.map fun r => (r.1.rename (b + ·), r.2))
  | sz, [] => rfl
  | sz, (x, l) :: rs => by
    simp only [Size.grows, List.map_cons, Size.grows_rename _ rs, Size.grow_rename]

theorem Size.growR_rename (sz : Size) (x l : Expr) :
    (sz.growR x l).rename (b + ·) = (sz.rename (b + ·)).growR (x.rename (b + ·)) (l.rename (b + ·)) := by
  cases l <;> simp only [Size.growR, Expr.rename, Size.grow_rename] <;> rfl

theorem rdCopyR_rename (j : Nat) (o n : Expr) (g w : Nat) (sz : Size) (rs : List (Expr × Expr)) (k : Tree) :
    (rdCopyR j o n (.growR g w 0 n sz rs) k).rename (b + ·) =
      rdCopyR (b + j) (o.rename (b + ·)) (n.rename (b + ·))
        (.growR g w 0 (n.rename (b + ·)) (sz.rename (b + ·)) (rs.map fun r => (r.1.rename (b + ·), r.2.rename (b + ·))))
        (k.rename (b + ·)) := rfl

theorem litRanges_rename : ∀ rs : List (Expr × Nat),
    litRanges (rs.map fun r => (r.1.rename (b + ·), r.2)) = litRanges rs
  | [] => rfl
  | (x, l) :: rs => by cases x <;> simp [litRanges, Expr.rename, litRanges_rename rs]

theorem chargeMem_rename (n : Nat) (sz : Size) (rs : List (Expr × Nat)) (k : Tree) :
    (chargeMem n sz rs k).rename (b + ·) =
      chargeMem n (sz.rename (b + ·)) (rs.map fun r => (r.1.rename (b + ·), r.2)) (k.rename (b + ·)) := by
  unfold chargeMem
  rw [litRanges_rename]
  cases sz <;> cases litRanges rs <;> simp [Tree.rename, Size.rename]

theorem Code.copy_rename (c : Code) (o n : Nat) : (c.copy o n).rename (b + ·) = c.copy o n := by
  simp [Code.copy, Data.mkLit_rename, Data.mkZeros_rename, Data.rename]

theorem rdCopy_rename (j o n g : Nat) (sz : Size) (rs : List (Expr × Nat)) (k : Tree) :
    (rdCopy j o n (chargeMem g sz rs) k).rename (b + ·) =
      rdCopy (b + j) o n (chargeMem g (sz.rename (b + ·)) (rs.map fun r => (r.1.rename (b + ·), r.2)))
        (k.rename (b + ·)) := by
  unfold rdCopy
  split <;> simp [Tree.rename, Expr.rename, chargeMem_rename]

theorem range'_shift (s m : Nat) : List.range' (b + s) m = (List.range' s m).map (b + ·) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [List.range'_succ, ih (s + 1), Nat.add_assoc]

theorem takeN_rename (f : Nat → Nat) : ∀ (n : Nat) (s args rest : List Expr),
    takeN n s = some (args, rest) →
      takeN n (s.map (·.rename f)) = some (args.map (·.rename f), rest.map (·.rename f))
  | 0, s, args, rest, h => by
    simp only [takeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, [], _, _, h => by simp [takeN] at h
  | n + 1, x :: s, args, rest, h => by
    simp only [takeN] at h
    cases hs : takeN n s with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨a, r⟩ := p
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, takeN, takeN_rename f n s a r hs, List.map]

theorem swap_rename (f : Nat → Nat) {l l' : List Expr} {n : Nat} (h : List.swap l n = some l') :
    List.swap (l.map (·.rename f)) n = some (l'.map (·.rename f)) := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.swap] at h
    cases hy : xs[n]? with
    | none => rw [hy] at h; cases h
    | some y =>
      rw [hy] at h
      cases h
      simp [List.swap, List.getElem?_map, hy, List.map_set]

/-- Closes a match case of the renamed stack whose hypothesis says the renamed stack has no
earlier pattern's shape: it has, with the renamed words. -/
local macro "rename_absurd" : tactic => `(tactic| (exfalso; rename_i hx; first
  | exact hx _ _ _ rfl | exact hx _ _ _ _ rfl | exact hx _ _ _ _ _ rfl
  | exact hx _ _ _ rfl rfl rfl | exact hx _ _ _ _ rfl rfl rfl rfl
  | exact hx _ _ _ _ _ rfl rfl rfl rfl rfl))

@[simp] theorem byteLenE_rename (f : Nat → Nat) : ∀ (k : Nat) (y : Expr),
    (byteLenE k y).rename f = byteLenE k (y.rename f)
  | 0, _ => rfl
  | k + 1, y => by simp [byteLenE, Expr.rename, byteLenE_rename f k]

/-- **One plain instruction from a renamed state**: the renamed next state, and a node that maps
renamed continuations to the renamed tree. -/
theorem plainStep_rename {cfg : Cfg} {σ σ' : SymState} {op : PlainOp} {node : Tree → Tree}
    (h : plainStep cfg none σ op = .ok (node, σ')) :
    ∃ node', plainStep cfg none (σ.rename (b + ·)) op = .ok (node', σ'.rename (b + ·)) ∧
      ∀ k, node' (k.rename (b + ·)) = (node k).rename (b + ·) := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold plainStep at h ⊢
  simp only [SymState.rename] at h ⊢
  split at h <;> (repeat' split at h) <;> (try cases h) <;> (try contradiction)
  all_goals
    first
    | (simp only [List.map_cons]
       split
       · rename_i hx; simp_all
       · rename_i hx; simp_all
       · refine ⟨_, ?_, fun _ => rfl⟩
         simp only [Except.ok.injEq, Prod.mk.injEq, true_and, SymState.mk.injEq]
         refine ⟨?_, ?_, trivial⟩
         · simp only [byteLenE_rename, List.map_nil]
         · rw [← mk_rename]; rfl)
    | (simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename]; done)
    | (simp [List.getElem?_map, *]; simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename]; done)
    | (rw [swap_rename _ ‹List.swap _ _ = some _›]; simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename]; done)
    | (simp only [List.map_cons, ‹effSpec _ = some (_, _)›]
       rw [takeN_rename _ _ _ _ _ ‹takeN _ _ = some _›]
       simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename, List.map_append, List.map_map, Function.comp_def, List.length_map, *])
    | (simp only [List.map_cons, Expr.rename]
       rw [takeN_rename _ _ _ _ _ ‹takeN _ _ = some _›]
       simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename, List.map_map, Function.comp_def])
    | (simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Data.mkZeros_rename, Data.mkLit_rename,
        Mem.rename, Size.rename, Code.copy_rename, Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift,
        Src.rename, Size.growR_rename, rdCopyR_rename]; done)
    | (simp only [List.map_cons]
       split
       all_goals (try split)
       all_goals (try rename_absurd)
       all_goals (try rw [takeN_rename _ _ _ _ _ ‹takeN _ _ = some _›])
       all_goals simp_all [Expr.rename, Data.rename, Tree.rename, Mem.rename, Size.rename,
        Store.rename, Src.rename, Size.growR_rename, rdCopyR_rename, Nat.add_assoc, List.map_map,
        Function.comp_def]
       done)
    | (simp only [List.map_cons]
       split
       all_goals (try rename_absurd)
       all_goals (try (simp only [List.cons.injEq] at *))
       all_goals (try (first
         | obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
         | obtain ⟨rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _ ∧ _›
         | obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›))
       all_goals (try rw [takeN_rename _ _ _ _ _ ‹takeN _ _ = some _›])
       all_goals simp_all [Expr.rename, Data.rename, Tree.rename, Mem.rename, Size.rename,
        Store.rename, Src.rename, Size.growR_rename, rdCopyR_rename, Nat.add_assoc, List.map_map,
        Function.comp_def])

/-- **A halt from a renamed state** ends with the renamed tree. -/
theorem haltStep_rename {σ : SymState} {l : HaltOp} {t : Tree} (h : haltStep σ l = .ok t) :
    haltStep (σ.rename (b + ·)) l = .ok (t.rename (b + ·)) := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold haltStep at h ⊢
  simp only [SymState.rename] at h ⊢
  split at h <;> (repeat' split at h) <;> (try cases h) <;> (try contradiction)
  all_goals (try (simp only [List.map_cons]; split <;> (try rename_absurd) <;> simp_all [Expr.rename, Tree.rename]; done))
  all_goals simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename]

/-- **A message call from a renamed state.** -/
theorem callStep_rename {σ σ' : SymState} {op : MessageOp} {m : Nat} {node : Tree → Tree}
    (h : callStep none σ op m = .ok (node, σ')) :
    ∃ node', callStep none (σ.rename (b + ·)) op m = .ok (node', σ'.rename (b + ·)) ∧
      ∀ k, node' (k.rename (b + ·)) = (node k).rename (b + ·) := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold callStep at h ⊢
  simp only [SymState.rename] at h ⊢
  split at h
  · cases h
  · rename_i args rest ht
    rw [takeN_rename _ _ _ _ _ ht]
    split at h
    all_goals (try split at h)
    all_goals (try cases h)
    all_goals (try (simp only [callRStep, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h))
    all_goals simp only [← List.map_drop, ‹List.drop _ args = _›, List.map_cons, List.map_nil, Expr.rename]
    all_goals first
      | (simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename, callRStep]
         split <;> simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename, callRStep]
         done)
      | (split
         all_goals (try rename_absurd)
         all_goals simp_all [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename, callRStep])

/-- **A creation from a renamed state.** -/
theorem createStep_rename {σ σ' : SymState} {op : MessageOp} {m : Nat} {node : Tree → Tree}
    (h : createStep σ op m = .ok (node, σ')) :
    ∃ node', createStep (σ.rename (b + ·)) op m = .ok (node', σ'.rename (b + ·)) ∧
      ∀ k, node' (k.rename (b + ·)) = (node k).rename (b + ·) := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold createStep at h ⊢
  simp only [SymState.rename] at h ⊢
  split at h
  · cases h
  · rename_i args rest ht
    rw [takeN_rename _ _ _ _ _ ht]
    split at h <;> (try cases h)
    all_goals simp only [List.map_cons]
    all_goals first
      | (simp [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename]; done)
      | (split
         all_goals (try rename_absurd)
         all_goals simp_all [Expr.rename, Data.rename, Tree.rename, ← mk_rename, ← wordOf_rename, ← offBase_rename,
        offDisp_rename, readAt_rename, Mem.put_rename, Size.grow_rename, Size.grows_rename, chargeMem_rename,
        Data.mkCd_rename, Data.mkPart_rename, Data.mkRd_rename, Mem.rename, Size.rename, Code.copy_rename,
        Nat.add_assoc, rdCopy_rename, Store.rename, range'_shift, Src.rename, Size.growR_rename, rdCopyR_rename])

/-- The lift from the renamed state against the lift from `σ`: the renamed tree, and at a fuel
stop a fuel stop at the renamed state whose tree before it maps renamed continuations to the
renamed tree. -/
def RnR : Except Stuck Tree → Except Stuck Tree → Prop
  | .ok t, r => r = .ok (t.rename (b + ·))
  | .error st, r => st.why = .fuel → ∃ st', r = .error st' ∧ st'.why = .fuel ∧ st'.pc = st.pc ∧
      st'.state = st.state.rename (b + ·) ∧ ∀ k, st'.pre (k.rename (b + ·)) = (st.pre k).rename (b + ·)

theorem RnR.wrap {r r' : Except Stuck Tree} {f f' : Tree → Tree}
    (hf : ∀ k, f' (k.rename (b + ·)) = (f k).rename (b + ·)) (h : RnR b r r') :
    RnR b (Sym.wrap f r) (Sym.wrap f' r') := by
  cases r with
  | ok t => simp only [RnR] at h; subst h; simp only [Sym.wrap, RnR, hf]
  | error st =>
    intro hfu
    obtain ⟨st', rfl, h1, h2, h3, h4⟩ := h hfu
    exact ⟨_, rfl, h1, h2, h3, fun k => by simp only [Function.comp, h4, hf]⟩

theorem RnR.of_why {e : Stuck} (h : e.why ≠ .fuel) (f : Tree → Tree) (r : Except Stuck Tree) :
    RnR b (Sym.wrap f (.error e)) r := fun hf => absurd hf h

theorem RnR.andThen {K : SymState → Except Stuck Tree} {n n' : Nat} {f f' : Tree → Tree}
    {σ' σ'' : SymState} (hσ : σ'' = σ'.rename (b + ·))
    (hf : ∀ k, f' (k.rename (b + ·)) = (f k).rename (b + ·))
    (h : RnR b (K σ') (K (σ'.rename (b + ·)))) :
    RnR b (Sym.andThen none n σ' K f) (Sym.andThen none n' σ'' K f') := by
  subst hσ
  exact RnR.wrap b hf h

/-- **The renaming lemma.** In `exec`, the lift from a state whose observation and snapshot
indices are shifted by `b` is the lift from the state with its tree shifted, and where the lift
from the state runs out of fuel, the lift from the shifted state runs out of fuel at the shifted
state with the shifted tree before it. Universal in the code (any `getOp`, `jumpOk`), the
configuration and the state. -/
theorem lift_rename (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) :
    ∀ (fuel : Nat) (σ : SymState),
      RnR b (lift cfg getOp jumpOk none fuel σ) (lift cfg getOp jumpOk none fuel (σ.rename (b + ·))) := by
  intro fuel
  induction fuel with
  | zero => intro σ hf; exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ fuel ih =>
    intro σ
    have hpc : (σ.rename (b + ·)).pc = σ.pc := rfl
    simp only [lift, hpc]
    cases hop : getOp σ.pc with
    | none => rfl
    | some o =>
      rcases o with l | n | j
      · simp only [conc_none]
        cases hh : haltStep σ l with
        | ok t => rw [haltStep_rename b hh]; rfl
        | error e => exact RnR.of_why b (haltStep_why hh) _ _
      · cases n with
        | plain op =>
          simp only [conc_none]
          cases hp : plainStep cfg none σ op with
          | ok r =>
            obtain ⟨node, σ'⟩ := r
            obtain ⟨node', hd, hn⟩ := plainStep_rename b hp
            simp only [hd]
            exact RnR.andThen b rfl (fun k => by simp [hn]) (ih _)
          | error e => exact RnR.of_why b (plainStep_why hp) _ _
        | push bs le =>
          simp only
          split
          · intro hf; simp [SymState.stuck] at hf
          · have hl : (σ.rename (b + ·)).stack.length = σ.stack.length := by simp [SymState.rename]
            split
            · rw [if_pos (by rw [hl]; assumption)]
              exact RnR.andThen b rfl (fun k => by simp [Tree.rename]) (ih _)
            · intro hf; simp [SymState.stuck] at hf
        | message x =>
          simp only
          cases hx : callArity x with
          | some m =>
            simp only [conc_none]
            cases hp : callStep none σ x m with
            | ok r =>
              obtain ⟨node, σ'⟩ := r
              obtain ⟨node', hd, hn⟩ := callStep_rename b hp
              simp only [hd]
              exact RnR.andThen b rfl (fun k => by simp [hn]) (ih _)
            | error e => exact RnR.of_why b (callStep_why hp) _ _
          | none =>
            simp only
            cases hy : createArity x with
            | none => intro hf; simp [SymState.stuck] at hf
            | some m =>
              simp only [conc_none]
              cases hp : createStep σ x m with
              | ok r =>
                obtain ⟨node, σ'⟩ := r
                obtain ⟨node', hd, hn⟩ := createStep_rename b hp
                simp only [hd]
                exact RnR.andThen b rfl (fun k => by simp [hn]) (ih _)
              | error e => exact RnR.of_why b (createStep_why hp) _ _
        | dupn _ => intro hf; simp [SymState.stuck] at hf
        | swapn _ => intro hf; simp [SymState.stuck] at hf
        | exchange _ => intro hf; simp [SymState.stuck] at hf
      · cases j with
        | jumpdest =>
          exact RnR.andThen b rfl (fun k => by simp [Tree.rename]) (ih _)
        | jump =>
          obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
          simp only [SymState.rename] at hop ⊢
          rcases stk with _ | ⟨dx, rest⟩
          · intro hf; simp [SymState.stuck] at hf
          simp only [List.map_cons, wordAt, Option.map_none]
          cases dx with
          | lit d =>
            simp only [Expr.rename, litOf]
            split
            · exact RnR.andThen b rfl (fun k => by simp [Tree.rename]) (ih _)
            · intro hf; simp [SymState.stuck] at hf
          | _ => intro hf; simp [SymState.stuck, litOf] at hf
        | jumpi =>
          obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
          simp only [SymState.rename] at hop ⊢
          rcases stk with _ | ⟨dx, _ | ⟨c, rest⟩⟩
          · intro hf; simp [SymState.stuck] at hf
          · intro hf; simp [SymState.stuck] at hf
          simp only [List.map_cons, wordAt, Option.map_none]
          cases c with
          | lit cv =>
            simp only [Expr.rename, taken]
            cases hb : (cv % W != 0) with
            | false =>
              simp only
              exact RnR.andThen b rfl (fun k => by simp [Tree.rename, guardCond]) (ih _)
            | true =>
              simp only
              cases dx with
                | lit d =>
                  simp only [Expr.rename, litOf]
                  split
                  · exact RnR.andThen b rfl (fun k => by simp [Tree.rename, guardCond]) (ih _)
                  · intro hf; simp [SymState.stuck] at hf
                | _ => intro hf; simp [SymState.stuck, litOf] at hf
          | _ =>
            simp only [Expr.rename, taken, Option.map_none]
            cases dx with
            | lit d =>
              simp only [Expr.rename]
              split
              · rename_i hj
                have hA := RnR.andThen b (n := obs) (n' := b + obs) (f := id) (f' := id)
                  (K := lift cfg getOp jumpOk none fuel)
                  (σ' := ⟨d % W, rest, mem, msize, store, obs, rd, called⟩) rfl (fun _ => rfl) (ih _)
                have hB := RnR.andThen b (n := obs) (n' := b + obs) (f := id) (f' := id)
                  (K := lift cfg getOp jumpOk none fuel)
                  (σ' := ⟨pc + 1, rest, mem, msize, store, obs, rd, called⟩) rfl (fun _ => rfl) (ih _)
                simp only [SymState.rename] at hA hB
                generalize andThen none obs ⟨d % W, rest, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = A at hA ⊢
                generalize andThen none obs ⟨pc + 1, rest, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = B at hB ⊢
                generalize andThen none (b + obs) ⟨d % W, rest.map (·.rename (b + ·)), _, _, _, b + obs, _, called⟩
                  (lift cfg getOp jumpOk none fuel) id = A' at hA ⊢
                generalize andThen none (b + obs) ⟨pc + 1, rest.map (·.rename (b + ·)), _, _, _, b + obs, _, called⟩
                  (lift cfg getOp jumpOk none fuel) id = B' at hB ⊢
                cases A with
                | error e =>
                  intro hf
                  obtain ⟨e', rfl, h1, h2, h3, h4⟩ := hA (by simpa [Sym.wrap] using hf)
                  exact ⟨_, rfl, h1, h2, h3, fun k => by simp [h4, Tree.rename, Expr.rename]⟩
                | ok nz =>
                  simp only [RnR] at hA
                  subst hA
                  cases B with
                  | ok z => simp only [RnR] at hB; subst hB; simp [RnR, Tree.rename, Expr.rename]
                  | error e =>
                    intro hf
                    obtain ⟨e', rfl, h1, h2, h3, h4⟩ := hB (by simpa [Sym.wrap] using hf)
                    exact ⟨_, rfl, h1, h2, h3, fun k => by simp [h4, Tree.rename, Expr.rename]⟩
              · intro hf; simp [SymState.stuck] at hf
            | _ => intro hf; simp [SymState.stuck] at hf

end Shift

end Dreggference.Evm.Sym
