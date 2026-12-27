-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.HolographicEnv

/-!
# Public ports and the private array of a theorem run

The two full hash outputs in a step of the public fold suffice to recover the previous
six-word state, direction, slot, schema and *low* commitment. No injectivity assumption
on a truncated hash is needed. The low commitment in turn binds the payload.

The same array supplies the leaves of R_24. A successful R_8 port opening therefore
refers to a port of this very fold, including when the tree has padding.
-/

namespace PanZk.ZkLean.HolographicEnv

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false
set_option maxRecDepth 8192

structure Port where
  importing : Bool
  schema : BitVec 64
  commit : Digest48
  deriving DecidableEq

namespace Ports

abbrev W := BitVec 64
abbrev Key := W × W × Hash256

def dir (p : Port) (i : Nat) : W :=
  (if p.importing then 1#64 else 0#64) ||| BitVec.ofNat 64 i <<< 1

def key (p : Port) : Key := (if p.importing then 1#64 else 0#64, p.schema, p.commit.lo)

theorem dir_bit (p : Port) (i : Nat) :
    dir p i &&& 1#64 = if p.importing then 1#64 else 0#64 := by
  unfold dir
  generalize BitVec.ofNat 64 i = w
  split <;> rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD] <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft] <;> rfl

/-- Rust's `fold_bus_port_commits`, starting at slot `i`. -/
def fold (H : Sponge64) : List Port → Nat → BusAcc → BusAcc
  | [], _, a => a
  | p :: ps, i, a => fold H ps (i+1) (busNext H a (dir p i) p.schema p.commit)

/-- The two full-output queries per slot used to identify a port. -/
def blocks (H : Sponge64) : List Port → Nat → BusAcc → List Block64
  | [], _, _ => []
  | p :: ps, i, a => busFirstBlock a (dir p i) p.schema :: busNextBlock H a (dir p i) p.schema p.commit ::
      blocks H ps (i+1) (busNext H a (dir p i) p.schema p.commit)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap}

/-- A reverse list allows us to compare the last step first. -/
inductive Log (H : Sponge64) (Q : Block64 → Prop) : BusAcc → List Key → Prop where
  | nil : Log H Q zeroAcc []
  | step {a ks d s c} : Log H Q a ks → Q (busFirstBlock a d s) → Q (busNextBlock H a d s c) →
      Log H Q (busNext H a d s c) ((d &&& 1#64, s, c.lo) :: ks)

theorem Log.unique (inj : SpongeInjOn H Q) (nz : ¬ ZeroPreimageAmong H Q)
    {a b : BusAcc} {xs ys : List Key} (l : Log H Q a xs) (r : Log H Q b ys) (eq : a = b) :
    xs = ys := by
  induction l generalizing b ys with
  | nil =>
    cases r with
    | nil => rfl
    | step _ _ q => exact (nz ⟨_, q, (congrArg Prod.fst eq).symm⟩).elim
  | @step a ks d s c _ q1 q2 ih =>
    cases r with
    | nil => exact (nz ⟨_, q2, congrArg Prod.fst eq⟩).elim
    | @step b ls e t f r r1 r2 =>
      have pair : H (busNextBlock H a d s c) = H (busNextBlock H b e t f) := congrArg Prod.fst eq
      obtain ⟨u, v, w, x, i, j, k, m⟩ := block64_eq (inj _ _ q2 r2 pair)
      have first : H (busFirstBlock a d s) = H (busFirstBlock b e t) := hash256_of_words u v w x
      obtain ⟨a0,a1,a2,a3,a4,a5,hd,hs⟩ := block64_eq (inj _ _ q1 r1 first)
      have ha : a = b := Prod.ext (hash256_of_words a0 a1 a2 a3) (Prod.ext a4 a5)
      have hc : c.lo = f.lo := hash256_of_words i j k m
      rw [show d = e from hd, show s = t from hs, hc, ih r ha]

theorem publicLog (ps : List Port) (i : Nat) {a : BusAcc} {ks : List Key}
    (l : Log H Q a ks) (q : ∀ x ∈ blocks H ps i a, Q x) :
    ∃ ys, Log H Q (fold H ps i a) ys ∧ ∀ k, k ∈ ys ↔ k ∈ ks ∨ ∃ p ∈ ps, key p = k := by
  induction ps generalizing i a ks with
  | nil => exact ⟨ks, l, by simp⟩
  | cons p ps ih =>
    simp only [blocks, List.mem_cons, forall_eq_or_imp] at q
    obtain ⟨ys, log, mem⟩ := ih (i+1) (.step l q.1 q.2.1) q.2.2
    refine ⟨ys, log, fun k => ?_⟩
    rw [mem, List.mem_cons, dir_bit]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, key]
    grind

abbrev state (mem : Heap) (st : W) := busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1
abbrev ptr (mem : Heap) (arr : W) (j : Nat) := portPtr mem arr (BitVec.ofNat 64 j)
def privateKey (H : Sponge64) (mem : Heap) (p : W) : Key :=
  ((mem p).1 &&& 1#64, (mem p).2, (portCommit H mem p).lo)

theorem privateLog (n : Nat) {a st r : W} (len : (hi32 a).toNat - (lo32 a).toNat = n)
    (call : Called (Ran H Q mem) 3#64 a st r) {ks : List Key} (l : Log H Q (state mem st) ks) :
    ∃ ys, Log H Q (state mem r) ys ∧ ∀ k, k ∈ ys ↔ k ∈ ks ∨
      ∃ j, (lo32 a).toNat ≤ j ∧ j < (hi32 a).toNat ∧ privateKey H mem (ptr mem (mem st).1 j) = k := by
  induction n generalizing a st ks with
  | zero =>
    have h := ran_region (k := 3) rfl (by decide) (zlBusPortChainSrc_eval_sound H Q mem _) call
    rw [h.1 (by omega)]
    exact ⟨ks, l, fun _ => ⟨Or.inl, fun h => h.elim id fun ⟨_,h1,h2,_⟩ => by omega⟩⟩
  | succ n ih =>
    have h := ran_region (k := 3) rfl (by decide) (zlBusPortChainSrc_eval_sound H Q mem _) call
    obtain ⟨_, st', lo, hi, eq, next, q1, q2, tail⟩ := h.2 (by omega)
    have hn := hi32_bound a
    have hi1 : (lo32 a + 1#64).toNat = (lo32 a).toNat + 1 := by rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
    obtain ⟨u,v⟩ := pack32_unpack (lo32 a + 1#64) (hi32 a)
    have el : lo32 (packW (lo32 a + 1#64) (hi32 a)) = lo32 a + 1#64 := u.trans (lo32_of_lt (by omega))
    have eh : hi32 (packW (lo32 a + 1#64) (hi32 a)) = hi32 a := v.trans (lo32_of_lt hn)
    have arr : (mem st').1 = (mem st).1 := congrArg (fun h : Hash256 => h.1) eq
    have elo : (mem st').2 = lo := congrArg (fun h : Hash256 => h.2.1) eq
    have ehi : (mem (st' ^^^ 1#64)).1 = hi := congrArg (fun h : Hash256 => h.2.2.1) eq
    have ll : Log H Q (state mem st') (privateKey H mem (portPtr mem (mem st).1 (lo32 a)) :: ks) := by
      rw [state, elo, ehi, next]
      exact .step l q1 q2
    obtain ⟨ys, log, hy⟩ := ih (by rw [el, eh, hi1]; omega) tail ll
    refine ⟨ys, log, fun k => ?_⟩
    rw [hy, el, eh, hi1, arr, List.mem_cons]
    constructor
    · rintro ((rfl | hk) | ⟨j,hj,ht,hk⟩)
      · exact .inr ⟨_, (Nat.le_refl _), by omega, by rw [ptr, bv64_ofNat_toNat]⟩
      · exact .inl hk
      · exact .inr ⟨j, by omega, ht, hk⟩
    · rintro (hk | ⟨j,hj,ht,hk⟩)
      · exact .inl (.inr hk)
      · by_cases he : j = (lo32 a).toNat
        · rw [he, ptr, bv64_ofNat_toNat] at hk
          exact .inl (.inl hk.symm)
        · exact .inr ⟨j, by omega, ht, hk⟩


abbrev atSlot (mem : Heap) (b : W) (j : Nat) := ptr mem (portArray mem b) j
def portBlock (mem : Heap) (p : W) : Block64 :=
  (domDrgLinkB, (mem p).1, (mem p).2, (mem (p + 2#64)).1, (mem (p + 2#64)).2,
    (mem (p + 2#64 ^^^ 1#64)).1, (mem (p + 2#64 ^^^ 1#64)).2, 0#64)

/-- Read R_24 as a Merkle tree. Only membership is needed, so collect the possible
non-padding leaves without computing their offsets in the two subtrees. -/
theorem tree_of_call (d : Nat) {a b r : W}
    (call : Called (Ran H Q mem) 24#64 a b r)
    (dep : ((a >>> 8) &&& 0xFF#64).toNat = d)
    (bound : ((a >>> 16) &&& 0xFFFFFFFF#64).toNat + 2 ^ d ≤ 2 ^ 30) :
    ∃ tree : MerkleTree H d, readHash4 mem r = tree.root ∧ (∀ x ∈ merkleTreeBlocks tree, Q x) ∧
      ∀ i < 2 ^ d, tree.getLeaf i = zeroHash256 ∨
        ∃ j, j < (nPort mem b).toNat ∧ Q (portBlock mem (atSlot mem b j)) ∧
          tree.getLeaf i = H (portBlock mem (atSlot mem b j)) := by
  induction d generalizing a r with
  | zero =>
    obtain ⟨_, _, leaf, pad⟩ := ran_portTree call
    have hz : (a >>> 8) &&& 0xFF#64 = 0#64 := BitVec.eq_of_toNat_eq dep
    refine ⟨.leaf (readHash4 mem r), rfl, by simp [merkleTreeBlocks], fun _ _ => ?_⟩
    by_cases h : ((a >>> 16) &&& 0xFFFFFFFF#64).toNat < (nPort mem b).toNat
    · refine .inr ⟨_, h, ?_⟩
      rw [atSlot, ptr, bv64_ofNat_toNat]
      exact (leaf hz h).2
    · exact .inl (pad hz h)
  | succ d ih =>
    obtain ⟨hd, branch, _⟩ := ran_portTree call
    let D := (a >>> 8) &&& 0xFF#64
    let I := (a >>> 16) &&& 0xFFFFFFFF#64
    have ne : D ≠ 0#64 := fun h => by change D.toNat = _ at dep; rw [h] at dep; simp at dep
    obtain ⟨l,r',cl,cr,q,eq⟩ := branch ne
    have sd : (D - 1#64).toNat = d := by
      change D.toNat = _ at dep
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    have lt : d < 30 := by omega
    have pow : (pow2Shift5Val (D - 1#64)).toNat = 2 ^ d := by rw [pow2Shift5Val_toNat (by omega), sd]
    change I.toNat + 2 ^ (d+1) ≤ _ at bound
    rw [Nat.pow_succ] at bound
    have right : (I + pow2Shift5Val (D - 1#64)).toNat = I.toNat + 2 ^ d := by rw [BitVec.toNat_add]; omega
    have unpack : ∀ j : W, j.toNat < 2 ^ 31 →
        let u := (D - 1#64) <<< 8 ||| j <<< 16
        ((u >>> 8) &&& 0xFF#64).toNat = d ∧ ((u >>> 16) &&& 0xFFFFFFFF#64).toNat = j.toNat := by
      intro j hj
      have h := (pack_kind_depth_base 0 (D - 1#64).toNat j.toNat (by decide) (by omega) hj).2
      rw [bv64_ofNat_toNat, bv64_ofNat_toNat, BitVec.zero_or] at h
      exact ⟨(congrArg BitVec.toNat h.1).trans sd, congrArg BitVec.toNat h.2⟩
    have ul := unpack I (by omega)
    have ur := unpack (I + pow2Shift5Val (D - 1#64)) (by omega)
    obtain ⟨L,hl,ql,ml⟩ := ih cl ul.1 (by rw [ul.2]; omega)
    obtain ⟨R,hr,qr,mr⟩ := ih cr ur.1 (by rw [ur.2]; omega)
    rw [hl,hr] at q eq
    refine ⟨.branch L R, eq, ?_, fun i hi => ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact q
      · exact (List.mem_append.mp hx).elim (ql x) (qr x)
    · rw [MerkleTree.getLeaf]
      split
      · exact ml i ‹_›
      · rw [Nat.pow_succ] at hi
        exact mr _ (by omega)

/-- A port opening cannot be a padding slot. -/
theorem port_of_open (inj : SpongeInjOn H Q) (nz : ¬ ZeroPreimageAmong H Q)
    {b r : W} {x : Block64}
    (call : Called (Ran H Q mem) 24#64 (portDepth mem b <<< 8) b r)
    (root : readHash4 mem r = readHash4 mem (b + 8#64))
    (h : PortLeaf H Q (Ran H Q mem) mem b x) :
    ∃ j, j < (nPort mem b).toNat ∧ x = portBlock mem (atSlot mem b j) := by
  have e : ((portDepth mem b <<< 8) >>> 8) &&& 0xFF#64 = portDepth mem b ∧
      ((portDepth mem b <<< 8) >>> 16) &&& 0xFFFFFFFF#64 = 0#64 := by
    unfold portDepth
    generalize (mem (b + 10#64)).1 >>> 32 = w
    have ht : (w &&& 0xFF#64).toNat < 256 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    constructor <;> apply BitVec.eq_of_toNat_eq
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0xFF#64).toNat = 2^8-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0xFFFFFFFF#64).toNat = 2^32-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_zero]
      omega
  have hd := (ran_portTree call).1
  rw [e.1] at hd
  obtain ⟨tree,ht,qt,leaves⟩ := tree_of_call _ call (congrArg BitVec.toNat e.1)
    (by rw [e.2, BitVec.toNat_zero, Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hd))
  obtain ⟨qx,el,req,idx,path,ret,hel,hreq,hc⟩ := h
  obtain ⟨i,p,hl,hi,hb,hr⟩ := ran_open hc
  have r1 : (mem req).1 = portDepth mem b ||| idx <<< 16 := congrArg Prod.fst hreq
  have r2 : (mem (req ^^^ 1#64)).1 = b + 8#64 := congrArg (·.2.2.1) hreq
  rw [r1, portDepth, req_depth] at hl hi
  rw [r2, ← root, ht, hel] at hr
  rw [hel] at hb
  have hh := merkleClimb_sound_on inj tree (H x) i p qt hb hl hi hr
  rcases leaves i hi with hz | ⟨j,hj,qj,he⟩
  · exact (nz ⟨_, qx, hh.trans hz⟩).elim
  · exact ⟨j,hj,inj _ _ qx qj (hh.trans he)⟩

/-- R_3 and the public fold describe the same ports. -/
theorem ports_of_call (inj : SpongeInjOn H Q) (nz : ¬ ZeroPreimageAmong H Q)
    {b st r : W} {ps : List Port} (call : Called (Ran H Q mem) 3#64 (packW 0#64 (nPort mem b)) st r)
    (arr : (mem st).1 = portArray mem b) (seed : state mem st = zeroAcc)
    (q : ∀ x ∈ blocks H ps 0 zeroAcc, Q x) (pin : state mem r = fold H ps 0 zeroAcc) :
    (∀ j, j < (nPort mem b).toNat → BusPortOk H Q mem (BitVec.ofNat 64 j) (atSlot mem b j)
      (readHash4 mem (mem (st ^^^ 1#64)).2)) ∧
    ∀ k, (∃ p ∈ ps, key p = k) ↔ ∃ j, j < (nPort mem b).toNat ∧ privateKey H mem (atSlot mem b j) = k := by
  have hlt : (nPort mem b).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (mem (b + 10#64)).2.isLt
    omega
  obtain ⟨u,v⟩ := pack32_unpack 0#64 (nPort mem b)
  have el : lo32 (packW 0#64 (nPort mem b)) = 0#64 := u
  have eh : hi32 (packW 0#64 (nPort mem b)) = nPort mem b := v.trans (lo32_of_lt hlt)
  have ok := (ran_bus _ rfl call).1
  rw [el, eh, arr] at ok
  obtain ⟨xs, lx, hx⟩ := privateLog _ rfl call (ks := []) (by rw [seed]; exact .nil)
  obtain ⟨ys, ly, hy⟩ := publicLog _ _ .nil q
  rw [el, eh, arr, lx.unique inj nz ly pin] at hx
  exact ⟨fun j hj => ok j (Nat.zero_le _) hj, fun k => by
    simpa only [List.not_mem_nil, false_or, BitVec.toNat_zero, Nat.zero_le, true_and] using (hy k).symm.trans (hx k)⟩

end Ports
end PanZk.ZkLean.HolographicEnv

#assert_std_axioms
  PanZk.ZkLean.HolographicEnv.Ports.ports_of_call
  PanZk.ZkLean.HolographicEnv.Ports.port_of_open
