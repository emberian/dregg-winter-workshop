-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Sym
import Dsig.Tactics.StdAxioms

/-!
# What a lifted term reads of the entry storage

A lifted expression reads the recipient's storage at frame entry (`Env.store`) only through its
loads (`Expr.load`), each at the key its key expression evaluates to. `Expr.loads env e` lists those
keys, read in `env`, for every load in `e` (also the loads a store's or a memory's writes contain),
and likewise for byte strings, stores, memories, sizes and trees (`Tree.loads`).

`Expr.eval_store`, `Data.bytes_store`, `Size.eval_store`, `Tree.run_store`: two environments that
differ only in the entry storage, and agree at every key a term loads, read the term the same way,
and a tree runs the same way on every frame state. So a frame statement may read its tree in an
environment whose entry storage is published words (the frame's record reads), and apply to every
state whose storage holds those words at the loaded keys.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

mutual
/-- The entry-storage keys an expression loads, read in `env`. -/
def Expr.loads (env : Env) : Expr → List U256
  | .lit _ | .env _ | .obs _ | .rdsize _ => []
  | .arg b _ => b.loads env
  | .op1 _ a => a.loads env
  | .op2 _ a b => a.loads env ++ b.loads env
  | .op3 _ a b c => a.loads env ++ b.loads env ++ c.loads env
  | .keccak ws => ws.loads env
  | .load h k => k.eval env :: (h.loads env ++ k.loads env)
  | .word d => d.loads env
  | .keccakR h x l => h.loads env ++ x.loads env ++ l.loads env
def Data.loads (env : Env) : Data → List U256
  | .nil => []
  | .cons w ws => w.loads env ++ ws.loads env
  | .part e _ _ ws => e.loads env ++ ws.loads env
  | .cd b _ _ ws => b.loads env ++ ws.loads env
  | .lit _ ws => ws.loads env
  | .rd _ _ _ ws => ws.loads env
  | .zeros _ ws => ws.loads env
  | .mem h c _ _ ws => h.loads env ++ c.loads env ++ ws.loads env
def Store.loads (env : Env) : Store → List U256
  | .init => []
  | .write h k v => h.loads env ++ k.loads env ++ v.loads env
def Mem.loads (env : Env) : Mem → List U256
  | .zero => []
  | .entry _ => []
  | .write h c _ d => h.loads env ++ c.loads env ++ d.loads env
  | .copy h c _ o l => h.loads env ++ c.loads env ++ o.loads env ++ l.loads env
end

def Size.loads (env : Env) : Size → List U256
  | .lit _ => []
  | .entry _ => []
  | .after s x _ => s.loads env ++ x.loads env
  | .afterR s x l => s.loads env ++ x.loads env ++ l.loads env

/-- The keys a list of expressions loads. -/
def Expr.loadsAll (env : Env) (es : List Expr) : List U256 := es.flatMap (Expr.loads env)

/-- The entry-storage keys a tree loads, read in `env`, in every node and on both sides of every
branch. -/
def Tree.loads (env : Env) : Tree → List U256
  | .charge _ k => k.loads env
  | .grow _ s rs k => s.loads env ++ Expr.loadsAll env (rs.map Prod.fst) ++ k.loads env
  | .sload key k => key.loads env ++ k.loads env
  | .sstore key val k => key.loads env ++ val.loads env ++ k.loads env
  | .log topics data k => Expr.loadsAll env topics ++ data.loads env ++ k.loads env
  | .branch c nz z => c.loads env ++ nz.loads env ++ z.loads env
  | .guard c _ k => c.loads env ++ k.loads env
  | .eff _ args _ k => Expr.loadsAll env args ++ k.loads env
  | .extcopy args msize _ k => Expr.loadsAll env args ++ msize.loads env ++ k.loads env
  | .call _ args msize input _ _ k =>
    Expr.loadsAll env args ++ msize.loads env ++ input.loads env ++ k.loads env
  | .ret data _ => data.loads env
  | .revert data _ => data.loads env
  | .stop => []
  | .selfdestruct donee msize => donee.loads env ++ msize.loads env
  | .invalid => []
  | .growR _ _ _ len s rs k =>
    len.loads env ++ s.loads env ++ Expr.loadsAll env (rs.map Prod.fst) ++
      Expr.loadsAll env (rs.map Prod.snd) ++ k.loads env
  | .logR topics h x l k =>
    Expr.loadsAll env topics ++ h.loads env ++ x.loads env ++ l.loads env ++ k.loads env
  | .callR _ args msize h _ k => Expr.loadsAll env args ++ msize.loads env ++ h.loads env ++ k.loads env
  | .retR h x l => h.loads env ++ x.loads env ++ l.loads env
  | .revertR h x l => h.loads env ++ x.loads env ++ l.loads env

/-- `σ` agrees with the environment's entry storage at the keys `ks`. -/
def StoreAt (env : Env) (σ : U256 → U256) (ks : List U256) : Prop := ∀ k ∈ ks, σ k = env.store k

theorem StoreAt.left {env : Env} {σ : U256 → U256} {a b : List U256} (h : StoreAt env σ (a ++ b)) :
    StoreAt env σ a := fun k hk => h k (List.mem_append_left _ hk)

theorem StoreAt.right {env : Env} {σ : U256 → U256} {a b : List U256} (h : StoreAt env σ (a ++ b)) :
    StoreAt env σ b := fun k hk => h k (List.mem_append_right _ hk)

theorem Src.byte_store (env : Env) (σ : U256 → U256) (s : Src) :
    s.byte { env with store := σ } = s.byte env := by
  cases s <;> rfl

theorem Src.count_store (env : Env) (σ : U256 → U256) (s : Src) :
    s.count { env with store := σ } = s.count env := by
  cases s <;> rfl

mutual
/-- **An expression reads the entry storage only at its loads.** -/
theorem Expr.eval_store (env : Env) (σ : U256 → U256) : ∀ e : Expr, StoreAt env σ (e.loads env) →
    e.eval { env with store := σ } = e.eval env
  | .lit _, _ => rfl
  | .env _, _ => rfl
  | .obs _, _ => rfl
  | .rdsize _, _ => rfl
  | .arg b _, h => by simp only [Expr.eval, Expr.eval_store env σ b h]
  | .op1 _ a, h => by simp only [Expr.eval, Expr.eval_store env σ a h]
  | .op2 _ a b, h => by
    simp only [Expr.loads] at h
    simp only [Expr.eval, Expr.eval_store env σ a h.left, Expr.eval_store env σ b h.right]
  | .op3 _ a b c, h => by
    simp only [Expr.loads] at h
    simp only [Expr.eval, Expr.eval_store env σ a h.left.left, Expr.eval_store env σ b h.left.right,
      Expr.eval_store env σ c h.right]
  | .keccak ws, h => by simp only [Expr.eval, Data.bytes_store env σ ws h]
  | .word d, h => by simp only [Expr.eval, Data.bytes_store env σ d h]
  | .load hs k, h => by
    simp only [Expr.loads] at h
    have hk : StoreAt env σ (k.loads env) := fun x hx => h x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    have hh : StoreAt env σ (hs.loads env) := fun x hx => h x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    simp only [Expr.eval, Expr.eval_store env σ k hk]
    exact Store.eval_store env σ hs hh _ (h _ (List.mem_cons_self ..))
  | .keccakR hm x l, h => by
    simp only [Expr.loads] at h
    simp only [Expr.eval, Mem.byte_store env σ hm h.left.left, Expr.eval_store env σ x h.left.right,
      Expr.eval_store env σ l h.right]
theorem Data.bytes_store (env : Env) (σ : U256 → U256) : ∀ d : Data, StoreAt env σ (d.loads env) →
    d.bytes { env with store := σ } = d.bytes env
  | .nil, _ => rfl
  | .cons w ws, h => by
    simp only [Data.loads] at h
    simp only [Data.bytes, Expr.eval_store env σ w h.left, Data.bytes_store env σ ws h.right]
  | .part e _ _ ws, h => by
    simp only [Data.loads] at h
    simp only [Data.bytes, Expr.eval_store env σ e h.left, Data.bytes_store env σ ws h.right]
  | .cd b _ _ ws, h => by
    simp only [Data.loads] at h
    simp only [Data.bytes, Expr.eval_store env σ b h.left, Data.bytes_store env σ ws h.right]
  | .lit _ ws, h => by simp only [Data.bytes, Data.bytes_store env σ ws h]
  | .rd _ _ _ ws, h => by simp only [Data.bytes, Data.bytes_store env σ ws h]
  | .zeros _ ws, h => by simp only [Data.bytes, Data.bytes_store env σ ws h]
  | .mem hm c _ _ ws, h => by
    simp only [Data.loads] at h
    simp only [Data.bytes, Mem.byte_store env σ hm h.left.left, Expr.eval_store env σ c h.left.right,
      Data.bytes_store env σ ws h.right]
theorem Store.eval_store (env : Env) (σ : U256 → U256) : ∀ h : Store, StoreAt env σ (h.loads env) →
    ∀ x, σ x = env.store x → h.eval { env with store := σ } x = h.eval env x
  | .init, _, _, hx => hx
  | .write hs k v, h, x, hx => by
    simp only [Store.loads] at h
    simp only [Store.eval, Expr.eval_store env σ k h.left.right, Expr.eval_store env σ v h.right,
      Store.eval_store env σ hs h.left.left x hx]
theorem Mem.byte_store (env : Env) (σ : U256 → U256) : ∀ h : Mem, StoreAt env σ (h.loads env) →
    h.byte { env with store := σ } = h.byte env
  | .zero, _ => rfl
  | .entry _, _ => rfl
  | .write hm c _ d, h => by
    simp only [Mem.loads] at h
    funext j
    simp only [Mem.byte, Mem.byte_store env σ hm h.left.left, Expr.eval_store env σ c h.left.right,
      Data.bytes_store env σ d h.right]
  | .copy hm c s o l, h => by
    simp only [Mem.loads] at h
    funext j
    simp only [Mem.byte, Mem.byte_store env σ hm h.left.left.left, Expr.eval_store env σ c h.left.left.right,
      Expr.eval_store env σ o h.left.right, Expr.eval_store env σ l h.right, Src.count_store]
    rfl
end

theorem Size.eval_store (env : Env) (σ : U256 → U256) : ∀ s : Size, StoreAt env σ (s.loads env) →
    s.eval { env with store := σ } = s.eval env
  | .lit _, _ => rfl
  | .entry _, _ => rfl
  | .after s x _, h => by
    simp only [Size.loads] at h
    simp only [Size.eval, Size.eval_store env σ s h.left, Expr.eval_store env σ x h.right]
  | .afterR s x l, h => by
    simp only [Size.loads] at h
    simp only [Size.eval, Size.eval_store env σ s h.left.left, Expr.eval_store env σ x h.left.right,
      Expr.eval_store env σ l h.right]

theorem Mem.range_store (env : Env) (σ : U256 → U256) (h : Mem) (x l : Expr)
    (hl : StoreAt env σ (h.loads env ++ x.loads env ++ l.loads env)) :
    Mem.range { env with store := σ } h x l = Mem.range env h x l := by
  simp only [Mem.range, Mem.byte_store env σ h hl.left.left, Expr.eval_store env σ x hl.left.right,
    Expr.eval_store env σ l hl.right]

theorem Expr.map_eval_store (env : Env) (σ : U256 → U256) (es : List Expr)
    (h : StoreAt env σ (Expr.loadsAll env es)) :
    es.map (·.eval { env with store := σ }) = es.map (·.eval env) := by
  apply List.map_congr_left
  intro e he
  exact Expr.eval_store env σ e (fun k hk => h k (List.mem_flatMap.mpr ⟨e, he, hk⟩))

/-- **A tree runs the same in two environments that agree at its loads.** -/
theorem Tree.run_store (env : Env) (σ : U256 → U256) :
    ∀ (t : Tree) (e : Frame.State), StoreAt env σ (t.loads env) →
      t.run { env with store := σ } e = t.run env e := by
  intro t
  induction t with
  | charge n k ih => intro e h; simp only [Tree.run, ih _ h]
  | grow n s rs k ih =>
    intro e h
    simp only [Tree.loads] at h
    have hr : rs.map (fun r => ((r.1.eval { env with store := σ }).toNat, r.2)) =
        rs.map (fun r => ((r.1.eval env).toNat, r.2)) := by
      apply List.map_congr_left
      intro r hr
      rw [Expr.eval_store env σ r.1 (fun k hk => h.left.right k
        (List.mem_flatMap.mpr ⟨r.1, List.mem_map_of_mem hr, hk⟩))]
    simp only [Tree.run, Size.eval_store env σ s h.left.left, hr, ih _ h.right]
  | sload key k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.eval_store env σ key h.left]
    split <;> simp only [ih _ h.right]
  | sstore key v k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.eval_store env σ key h.left.left, Expr.eval_store env σ v h.left.right]
    split <;> simp only [ih _ h.right]
  | log ts d k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ ts h.left.left, Data.bytes_store env σ d h.left.right,
      ih _ h.right]
  | branch c nz z ihnz ihz =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.eval_store env σ c h.left.left, ihnz _ h.left.right, ihz _ h.right]
  | guard c d k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.eval_store env σ c h.left, ih _ h.right]
  | eff op args out k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ args h.left]
    split <;> simp only [ih _ h.right]
  | extcopy args msize j k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ args h.left.left, Size.eval_store env σ msize h.left.right]
    split <;> simp only [ih _ h.right]
  | call op args msize input i n k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ args h.left.left.left,
      Size.eval_store env σ msize h.left.left.right, Data.bytes_store env σ input h.left.right]
    split
    · rfl
    · split <;> simp only [ih _ h.right]
    · split
      · rfl
      · split <;> simp only [ih _ h.right]
  | ret d len => intro e h; simp only [Tree.run, Data.bytes_store env σ d h]
  | revert d len => intro e h; simp only [Tree.run, Data.bytes_store env σ d h]
  | stop => intro e h; rfl
  | selfdestruct donee msize =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.eval_store env σ donee h.left, Size.eval_store env σ msize h.right]
  | invalid => intro e h; rfl
  | growR n w b len s rs k ih =>
    intro e h
    simp only [Tree.loads] at h
    have hr : rs.map (fun r => ((r.1.eval { env with store := σ }).toNat, (r.2.eval { env with store := σ }).toNat)) =
        rs.map (fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)) := by
      apply List.map_congr_left
      intro r hr
      rw [Expr.eval_store env σ r.1 (fun k hk => h.left.left.right k
        (List.mem_flatMap.mpr ⟨r.1, List.mem_map_of_mem hr, hk⟩)),
        Expr.eval_store env σ r.2 (fun k hk => h.left.right k
        (List.mem_flatMap.mpr ⟨r.2, List.mem_map_of_mem hr, hk⟩))]
    simp only [Tree.run, Expr.eval_store env σ len h.left.left.left.left,
      Size.eval_store env σ s h.left.left.left.right, hr, ih _ h.right]
  | logR ts hm x l k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ ts h.left.left.left.left,
      Mem.range_store env σ hm x l (fun q hq => by
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · exact h.left.left.left.right q hq
        · exact h.left.left.right q hq
        · exact h.left.right q hq), ih _ h.right]
  | callR op args msize hm i k ih =>
    intro e h
    simp only [Tree.loads] at h
    simp only [Tree.run, Expr.map_eval_store env σ args h.left.left.left,
      Size.eval_store env σ msize h.left.left.right, Mem.byte_store env σ hm h.left.right]
    split
    · rfl
    · split <;> simp only [ih _ h.right]
    · split
      · rfl
      · split <;> simp only [ih _ h.right]
  | retR hm x l => intro e h; simp only [Tree.run, Tree.loads] at h ⊢; rw [Mem.range_store env σ hm x l h]
  | revertR hm x l => intro e h; simp only [Tree.run, Tree.loads] at h ⊢; rw [Mem.range_store env σ hm x l h]

#assert_std_axioms Expr.eval_store Data.bytes_store Store.eval_store Mem.byte_store Size.eval_store
  Tree.run_store

/-! ## The gas words are read by nothing a tree's run evaluates -/

mutual
@[simp] theorem Expr.eval_gas (env : Env) (g : GasWords) : ∀ e : Expr, e.eval { env with gas := g } = e.eval env
  | .lit _ => rfl
  | .env _ => rfl
  | .obs _ => rfl
  | .rdsize _ => rfl
  | .arg b _ => by simp only [Expr.eval, Expr.eval_gas env g b]
  | .op1 _ a => by simp only [Expr.eval, Expr.eval_gas env g a]
  | .op2 _ a b => by simp only [Expr.eval, Expr.eval_gas env g a, Expr.eval_gas env g b]
  | .op3 _ a b c => by simp only [Expr.eval, Expr.eval_gas env g a, Expr.eval_gas env g b, Expr.eval_gas env g c]
  | .keccak ws => by simp only [Expr.eval, Data.bytes_gas env g ws]
  | .word d => by simp only [Expr.eval, Data.bytes_gas env g d]
  | .load h k => by simp only [Expr.eval, Expr.eval_gas env g k, Store.eval_gas env g h]
  | .keccakR h x l => by simp only [Expr.eval, Mem.byte_gas env g h, Expr.eval_gas env g x, Expr.eval_gas env g l]
@[simp] theorem Data.bytes_gas (env : Env) (g : GasWords) : ∀ d : Data, d.bytes { env with gas := g } = d.bytes env
  | .nil => rfl
  | .cons w ws => by simp only [Data.bytes, Expr.eval_gas env g w, Data.bytes_gas env g ws]
  | .part e _ _ ws => by simp only [Data.bytes, Expr.eval_gas env g e, Data.bytes_gas env g ws]
  | .cd b _ _ ws => by simp only [Data.bytes, Expr.eval_gas env g b, Data.bytes_gas env g ws]
  | .lit _ ws => by simp only [Data.bytes, Data.bytes_gas env g ws]
  | .rd _ _ _ ws => by simp only [Data.bytes, Data.bytes_gas env g ws]
  | .zeros _ ws => by simp only [Data.bytes, Data.bytes_gas env g ws]
  | .mem h c _ _ ws => by simp only [Data.bytes, Mem.byte_gas env g h, Expr.eval_gas env g c, Data.bytes_gas env g ws]
@[simp] theorem Store.eval_gas (env : Env) (g : GasWords) : ∀ h : Store, h.eval { env with gas := g } = h.eval env
  | .init => rfl
  | .write h k v => by
    funext x
    simp only [Store.eval, Expr.eval_gas env g k, Expr.eval_gas env g v, Store.eval_gas env g h]
@[simp] theorem Mem.byte_gas (env : Env) (g : GasWords) : ∀ h : Mem, h.byte { env with gas := g } = h.byte env
  | .zero => rfl
  | .entry _ => rfl
  | .write h c _ d => by
    funext j
    simp only [Mem.byte, Mem.byte_gas env g h, Expr.eval_gas env g c, Data.bytes_gas env g d]
  | .copy h c s o l => by
    funext j
    simp only [Mem.byte, Mem.byte_gas env g h, Expr.eval_gas env g c, Expr.eval_gas env g o, Expr.eval_gas env g l]
    cases s <;> rfl
end

@[simp] theorem Size.eval_gas (env : Env) (g : GasWords) : ∀ s : Size, s.eval { env with gas := g } = s.eval env
  | .lit _ => rfl
  | .entry _ => rfl
  | .after s x _ => by simp only [Size.eval, Size.eval_gas env g s, Expr.eval_gas env g x]
  | .afterR s x l => by simp only [Size.eval, Size.eval_gas env g s, Expr.eval_gas env g x, Expr.eval_gas env g l]

@[simp] theorem Mem.range_gas (env : Env) (g : GasWords) (h : Mem) (x l : Expr) :
    Mem.range { env with gas := g } h x l = Mem.range env h x l := by
  simp only [Mem.range, Mem.byte_gas, Expr.eval_gas]

/-- **A tree's run does not read the gas words** (`Env.gas`, read only by `SymGas.Tree.meter`). -/
theorem Tree.run_gas (env : Env) (g : GasWords) : ∀ (t : Tree) (e : Frame.State),
    t.run { env with gas := g } e = t.run env e := by
  intro t
  induction t with
  | branch c nz z ihnz ihz => intro e; simp only [Tree.run, Expr.eval_gas, ihnz, ihz]
  | _ => intro e; simp [Tree.run, List.map_map, Function.comp_def, *]

#assert_std_axioms Expr.eval_gas Tree.run_gas

end Dreggference.Evm.Sym
