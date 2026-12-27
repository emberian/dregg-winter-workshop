import PanZk.ZkLean.ZkLeanRegionsLevel
import PanZk.ZkLean.ZkLeanHashOf

/-!
# `PanZk.ZkLean.ZkLeanRegionsExpr`: `R_6` (`check_expr_leaf`) and `R_7` (`check_expr_node`)

`ExprRow` is one row of the expression table as the two regions check it: children opened at
strictly smaller handles, the summary bits recomputed from theirs, the hash of a node block over
the children's hashes. Two rows consult the environment instead: a constant marked as a constructor
normal form shows its constructor leaf, and an opaque closed subterm is a leaf of its own.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-! ## Summary bits of an expression word -/

abbrev eTag (w : BitVec 64) : BitVec 64 := w &&& 0xFF#64
abbrev eFv (w : BitVec 64) : BitVec 64 := (w >>> 8) &&& 1#64
abbrev eLp (w : BitVec 64) : BitVec 64 := (w >>> 9) &&& 1#64
abbrev eNf (w : BitVec 64) : BitVec 64 := (w >>> 10) &&& 1#64
abbrev eRng (w : BitVec 64) : BitVec 64 := (w >>> 16) &&& 0xFFFF#64
abbrev eFvb (w : BitVec 64) : BitVec 64 := w >>> 32

/-- `sub1Sat`. -/
abbrev decW (x : BitVec 64) : BitVec 64 := if ¬ x = 0#64 then x - 1#64 else 0#64

/-- The summary fields of `w`: loose range, free-variable bit and bound, parameter bit. -/
def Sums (w rng fv fvb lp : BitVec 64) : Prop := eRng w = rng ∧ eFv w = fv ∧ eFvb w = fvb ∧ eLp w = lp

/-- The hashed block of an expression row with word `w`. -/
def ENode (H : Sponge64) (Q : Block64 → Prop) (w w2 w3 w4 w5 w6 w7 : BitVec 64) (h : Hash256) : Prop :=
  Q (domExprNode, w &&& 0xFFFFFFFF#64, w2, w3, w4, w5, w6, w7) ∧
  h = H (domExprNode, w &&& 0xFFFFFFFF#64, w2, w3, w4, w5, w6, w7)

/-- `R_2` opened the environment root at the hash of `leaf`. -/
def EnvLeaf (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (b : BitVec 64)
    (leaf : Block64) : Prop :=
  Q leaf ∧ ∃ elPtr reqPtr idx path ret : BitVec 64, readHash4 mem elPtr = H leaf ∧
    readHash4 mem reqPtr = ((mem (b + 10#64)).1 &&& 0xFF#64 ||| idx <<< 16, path, b, 0#64) ∧
    Called CallOk 2#64 elPtr reqPtr ret

/-- One row of the expression table at handle `idx`: data record `D = (word, d1, children, aux)` and
hash `h`. `Open` and `OpenL` relate expression and level handles to the records they opened to;
`Leaf` says that a block is a leaf of the environment. -/
inductive ExprRow (H : Sponge64) (Q : Block64 → Prop) (Open OpenL : BitVec 64 → BitVec 64 → Prop)
    (Leaf : Block64 → Prop) (mem : Heap) (idx : Nat) (D h : Hash256) : Prop where
  | bvar (tag : eTag D.1 = 0#64) (lt : D.2.1.toNat < 65535)
      (sums : Sums D.1 (D.2.1 + 1#64) 0#64 0#64 0#64) (nf : eNf D.1 = 0#64)
      (node : ENode H Q D.1 D.2.1 0#64 0#64 0#64 0#64 0#64 h)
  | fvar (tag : eTag D.1 = 1#64) (lt : D.2.1.toNat < 4294967295)
      (sums : Sums D.1 0#64 1#64 (D.2.1 + 1#64) 0#64) (nf : eNf D.1 = 0#64)
      (node : ENode H Q D.1 D.2.1 0#64 0#64 0#64 0#64 0#64 h)
  | sort (p : BitVec 64) (tag : eTag D.1 = 2#64) (op : OpenL (hi32 D.2.2.2) p) (lvl : (recTag mem p).toNat < 5)
      (sums : Sums D.1 0#64 0#64 0#64 (recHp mem p)) (nf : eNf D.1 = 0#64)
      (node : ENode H Q D.1 (mem (p + 2#64)).1 (mem (p + 2#64)).2 (mem (p + 2#64 ^^^ 1#64)).1
        (mem (p + 2#64 ^^^ 1#64)).2 0#64 0#64 h)
  | const (p : BitVec 64) (tag : eTag D.1 = 3#64) (op : OpenL (hi32 D.2.2.2) p)
      (lst : recTag mem p = 5#64 ∨ recTag mem p = 6#64)
      (sums : Sums D.1 0#64 0#64 0#64 (recHp mem p))
      (nf : eNf D.1 = 0#64 ∨ (recVal mem p = 0#64 ∧
        ∃ x : Hash256, Leaf (domEnvLeaf, 0#64, D.2.1, 0x300#64, x.1, x.2.1, x.2.2.1, x.2.2.2)))
      (node : ENode H Q D.1 D.2.1 (recVal mem p) (mem (p + 2#64)).1 (mem (p + 2#64)).2
        (mem (p + 2#64 ^^^ 1#64)).1 (mem (p + 2#64 ^^^ 1#64)).2 h)
  | lit (tag : eTag D.1 = 8#64) (sums : Sums D.1 0#64 0#64 0#64 0#64) (nf : eNf D.1 = 0#64)
      (node : ENode H Q D.1 D.2.1 0#64 0#64 0#64 0#64 0#64 h)
  | closedLeaf (tag : eTag D.1 = 10#64) (sums : Sums D.1 0#64 0#64 0#64 0#64) (nf : eNf D.1 = 0#64)
      (leaf : Leaf (domEnvLeaf, 4#64, 0#64, D.1 &&& 0xFFFFFFFF#64, h.1, h.2.1, h.2.2.1, h.2.2.2))
  | app (p q : BitVec 64) (tag : eTag D.1 = 4#64)
      (lt₁ : (lo32 D.2.2.1).toNat < idx) (lt₂ : (hi32 D.2.2.1).toNat < idx)
      (op₁ : Open (lo32 D.2.2.1) p) (op₂ : Open (hi32 D.2.2.1) q)
      (sums : Sums D.1 (maxW (eRng (mem p).1) (eRng (mem q).1)) (eFv (mem p).1 ||| eFv (mem q).1)
        (maxW (eFvb (mem p).1) (eFvb (mem q).1)) (eLp (mem p).1 ||| eLp (mem q).1))
      (nf : eNf D.1 = eNf (mem p).1 &&& eNf (mem q).1)
      (pair : Q (hashPairBlock (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))))
      (node : ∀ x, x = hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64)) →
        ENode H Q D.1 x.1 x.2.1 x.2.2.1 x.2.2.2 0#64 0#64 h)
  | binder (pi : Bool) (p q : BitVec 64) (tag : eTag D.1 = if pi then 6#64 else 5#64)
      (lt₁ : (lo32 D.2.2.1).toNat < idx) (lt₂ : (hi32 D.2.2.1).toNat < idx)
      (op₁ : Open (lo32 D.2.2.1) p) (op₂ : Open (hi32 D.2.2.1) q)
      (sums : Sums D.1 (maxW (eRng (mem p).1) (decW (eRng (mem q).1))) (eFv (mem p).1 ||| eFv (mem q).1)
        (maxW (eFvb (mem p).1) (eFvb (mem q).1)) (eLp (mem p).1 ||| eLp (mem q).1))
      (nf : eNf D.1 = 0#64)
      (pair : Q (hashPairBlock (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))))
      (node : ∀ x, x = hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64)) →
        ENode H Q D.1 x.1 x.2.1 x.2.2.1 x.2.2.2 0#64 0#64 h)
  | letE (p q r : BitVec 64) (tag : eTag D.1 = 7#64)
      (lt₁ : (lo32 D.2.2.1).toNat < idx) (lt₂ : (hi32 D.2.2.1).toNat < idx) (lt₃ : (lo32 D.2.2.2).toNat < idx)
      (op₁ : Open (lo32 D.2.2.1) p) (op₂ : Open (hi32 D.2.2.1) q) (op₃ : Open (lo32 D.2.2.2) r)
      (sums : Sums D.1 (maxW (maxW (eRng (mem p).1) (eRng (mem q).1)) (decW (eRng (mem r).1)))
        (eFv (mem p).1 ||| eFv (mem q).1 ||| eFv (mem r).1)
        (maxW (maxW (eFvb (mem p).1) (eFvb (mem q).1)) (eFvb (mem r).1))
        (eLp (mem p).1 ||| eLp (mem q).1 ||| eLp (mem r).1))
      (nf : eNf D.1 = 0#64)
      (pair : Q (hashPairBlock (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))))
      (pair' : ∀ x, x = hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64)) →
        Q (hashPairBlock x (readHash4 mem (r + 2#64))))
      (node : ∀ x, x = hashPair H (hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64)))
          (readHash4 mem (r + 2#64)) →
        ENode H Q D.1 x.1 x.2.1 x.2.2.1 x.2.2.2 0#64 0#64 h)
  | proj (p : BitVec 64) (tag : eTag D.1 = 9#64) (lt₁ : (lo32 D.2.2.1).toNat < idx) (op₁ : Open (lo32 D.2.2.1) p)
      (sums : Sums D.1 (eRng (mem p).1) (eFv (mem p).1) (eFvb (mem p).1) (eLp (mem p).1))
      (nf : eNf D.1 = 0#64)
      (node : ENode H Q D.1 D.2.1 (hi32 D.2.2.2) (mem (p + 2#64)).1 (mem (p + 2#64)).2
        (mem (p + 2#64 ^^^ 1#64)).1 (mem (p + 2#64 ^^^ 1#64)).2 h)

/-- The certificate cell `(data, hash)` that `R_6` and `R_7` return for the item at `itemPtr`. -/
def ExprCert (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap)
    (itemPtr b ret : BitVec 64) : Prop :=
  ExprRow H Q (fun c p => Called CallOk 12#64 c b p) (fun c p => Called CallOk 12#64 (lvlArg c) b p)
    (EnvLeaf H Q CallOk mem b) mem (lo32 (mem itemPtr).1).toNat
    (readHash4 mem (mem ret).1) (readHash4 mem (mem ret).2)

/-- The two allocations of `R_6` link the scoped hash reply and the request
for this bundle to the very pointers used by the successful `R_2` call. -/
theorem EnvLeaf.of_open {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop}
    {mem : Heap} {b el req idx path ret f f' u v w x : BitVec 64} {leaf : Block64}
    (hashed : ScopedSemSponge H Q
      ([leaf.1, leaf.2.1, leaf.2.2.1, leaf.2.2.2.1, leaf.2.2.2.2.1, leaf.2.2.2.2.2.1,
        leaf.2.2.2.2.2.2.1, leaf.2.2.2.2.2.2.2] ++ [u, v, w, x]))
    (data : mem el = (u, v) ∧ mem (el ^^^ 1#64) = (w, x))
    (request : mem req = ((mem (b + 10#64)).1 &&& 0xFF#64 ||| idx <<< 16, path) ∧
      mem (req ^^^ 1#64) = (b, 0#64))
    (call : CallOk ⟨2#64, el, req, f, ret, f', 0#64, []⟩) :
    EnvLeaf H Q CallOk mem b leaf :=
  ⟨hashed.1, el, req, idx, path, ret, (readHash4_of_alloc data.1 data.2).trans hashed.2,
    readHash4_of_alloc request.1 request.2, f, f', call⟩

/-- For application and binder nodes the second sponge query takes the four
words of the first reply. Both blocks belong to the same query scope. -/
theorem ENode.of_pair {H : Sponge64} {Q : Block64 → Prop} {a b : Hash256}
    {w p0 p1 p2 p3 h0 h1 h2 h3 : BitVec 64}
    (pair : ScopedSemSponge H Q
      ([a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2] ++ [p0, p1, p2, p3]))
    (node : ScopedSemSponge H Q
      ([domExprNode, w &&& 0xFFFFFFFF#64, p0, p1, p2, p3, 0#64, 0#64] ++ [h0, h1, h2, h3])) :
    Q (hashPairBlock a b) ∧
      ∀ x, x = hashPair H a b → ENode H Q w x.1 x.2.1 x.2.2.1 x.2.2.2 0#64 0#64 (h0, h1, h2, h3) := by
  obtain ⟨hq, hp⟩ := pair_block (a := a) (b := b) pair
  refine ⟨hq, ?_⟩
  rintro x rfl
  rw [← hp]
  exact node

/-- **`R_6` certifies a leaf row.** -/
theorem zlCheckExprLeafSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (itemPtr b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckExprLeafSrc itemPtr b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprLeafSrc itemPtr b fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    ExprCert H Q CallOk mem itemPtr b (evalSrc zlCheckExprLeafSrc itemPtr b fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlCheckExprLeafSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    itemPtr b fuelIn rs (fun ret => ExprCert H Q CallOk mem itemPtr b ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  unfold ExprCert
  rw [halloc157]
  dsimp only
  rw [readHash4_of_alloc halloc155.1 halloc155.2, readHash4_of_alloc halloc156.1 halloc156.2]
  clear hok hlog he3 he15 he17 he19 he21 he23 halloc155 halloc156 halloc157
  have hnf0 : ¬ (mem itemPtr).2 &&& 255#64 = 3#64 → eNf (mem itemPtr).2 = 0#64 :=
    fun h => Classical.not_not.mp fun h' => h (hn12 h')
  clear hn12
  generalize hT : (mem itemPtr).2 &&& 255#64 = T at *
  rcases hn1 with ((h | h) | h | h) | h | h <;> rw [h] at hT <;>
    zl_fire [h] at hnf0 hn4 hn5 hn6 hn7 he2 hn8 hn9 hn10 hn11 hn13 he14 he16 he18 he20 he22 ⊢
  · exact .bvar hT hn6 ⟨hn8, hn9, hn10, hn11⟩ hnf0 he22
  · exact .fvar hT hn7 ⟨hn8, hn9, hn10, hn11⟩ hnf0 he22
  · exact .sort v57 hT ⟨_, _, he2⟩ hn4 ⟨hn8, hn9, hn10, hn11⟩ hnf0 he22
  · refine .const v57 hT ⟨_, _, he2⟩ hn5 ⟨hn8, hn9, hn10, hn11⟩ ?_ he22
    by_cases hz : (mem itemPtr).2 >>> 10 &&& 1#64 = 0#64
    · exact Or.inl hz
    · zl_fire [hz] at hn13 he14 he16 he18 he20
      refine Or.inr ⟨hn13, readHash4 mem (mem (itemPtr + 3#64)).2, ?_⟩
      exact EnvLeaf.of_open (idx := (mem (itemPtr + 3#64)).1) he14 he16 he18 he20
  · exact .lit hT ⟨hn8, hn9, hn10, hn11⟩ hnf0 he22
  · refine .closedLeaf hT ⟨hn8, hn9, hn10, hn11⟩ hnf0 ?_
    exact EnvLeaf.of_open (idx := (mem (itemPtr + 3#64)).1) he14 he16 he18 he20

/-- **`R_7` certifies a compound row.** -/
theorem zlCheckExprNodeSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (itemPtr b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckExprNodeSrc itemPtr b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprNodeSrc itemPtr b fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    ExprCert H Q CallOk mem itemPtr b (evalSrc zlCheckExprNodeSrc itemPtr b fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlCheckExprNodeSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    itemPtr b fuelIn rs (fun ret => ExprCert H Q CallOk mem itemPtr b ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  unfold ExprCert
  rw [halloc168]
  dsimp only
  rw [readHash4_of_alloc halloc166.1 halloc166.2, readHash4_of_alloc halloc167.1 halloc167.2]
  clear hok hlog he6 he8 he15 he17 halloc166 halloc167 halloc168
  generalize hT : (mem itemPtr).2 &&& 255#64 = T at *
  rcases hn1 with ((h | h | h) | h) | h <;> rw [h] at hT <;>
    zl_fire [h] at hn3 hn4 he5 he7 hn9 hn10 hn11 hn12 hn13 he14 he16 hhash165
  · obtain ⟨hq, hn⟩ := ENode.of_pair (w := (mem itemPtr).2)
      (a := readHash4 mem (v62 + 2#64)) (b := readHash4 mem (v63 + 2#64)) he14 hhash165
    exact .app v62 v63 hT hn2 hn3 ⟨_, _, hcall60⟩ ⟨_, _, he5⟩ ⟨hn9, hn11, hn10, hn12⟩ hn13 hq hn
  · obtain ⟨hq, hn⟩ := ENode.of_pair (w := (mem itemPtr).2)
      (a := readHash4 mem (v62 + 2#64)) (b := readHash4 mem (v63 + 2#64)) he14 hhash165
    exact .binder false v62 v63 hT hn2 hn3 ⟨_, _, hcall60⟩ ⟨_, _, he5⟩ ⟨hn9, hn11, hn10, hn12⟩ hn13 hq hn
  · obtain ⟨hq, hn⟩ := ENode.of_pair (w := (mem itemPtr).2)
      (a := readHash4 mem (v62 + 2#64)) (b := readHash4 mem (v63 + 2#64)) he14 hhash165
    exact .binder true v62 v63 hT hn2 hn3 ⟨_, _, hcall60⟩ ⟨_, _, he5⟩ ⟨hn9, hn11, hn10, hn12⟩ hn13 hq hn
  · obtain ⟨hq, hp⟩ := pair_block (a := readHash4 mem (v62 + 2#64)) (b := readHash4 mem (v63 + 2#64)) he14
    obtain ⟨hq', hp'⟩ := pair_block (a := (v159, v160, v161, v162)) (b := readHash4 mem (v64 + 2#64)) he16
    refine .letE v62 v63 v64 hT hn2 hn3 hn4 ⟨_, _, hcall60⟩ ⟨_, _, he5⟩ ⟨_, _, he7⟩
      ⟨hn9, hn11, hn10, hn12⟩ hn13 hq ?_ ?_
    · rintro x rfl; rw [← hp]; exact hq'
    · rintro x rfl; rw [← hp, ← hp']; exact hhash165
  · exact .proj v62 hT hn2 ⟨_, _, hcall60⟩ ⟨hn9, hn11, hn10, hn12⟩ hn13 hhash165

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckExprLeafSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckExprNodeSrc_eval_sound
