import RvLift.Arx.Image
import RvLift.Arx.Mem
import Dsig.Piop.MemTwist
import Dsig.Tactics.StdAxioms

/-!
# The memory port's contract

A whole run's port accesses (`PW`: key, word read, word written), in order, are what the plan
publishes to one memory argument. The argument's cells are the aligned eight-byte words of the
image (`Elf.cell`); it holds the keys `Elf.portKey` allows (aligned, no byte of a non-writable
segment in the cell). Its contract is `PortValid`: with access `j` at time `j + 1`, the accesses are
consistent memory in the sense of `Dsig.Piop.MemCheck.Valid`, from the image's cells on a list of
allowed keys. Two arguments discharge it: Twist, by `Dsig.Piop.MemTwist.valid_of_reads` (time is
position), and the offline check, by `Dsig.Compiler.SlabMemory.MemLayout.holds_of_sat` with the
time words the positions.

`portRun_of_valid`: the contract gives `PortRun`, the form the lifter's soundness reads: each access
reads its cell's word in the image after the earlier accesses' writes, at an allowed key. The step:
per key, the accesses in time order are the accesses in list order (both strictly increasing in
time, so a permutation of one is the other: `List.Perm.eq_of_pairwise`), and the first reads the
cell's value (`VChain`).
-/

namespace RvLift

open RvLift.Isa

/-- The image's cell at `k`: the eight bytes from `k`. -/
def Elf.cell (e : Elf) (k : Word) : Word := Mem.read64 e.imageByte k

/-- A key the port holds: aligned, and no byte of its cell in a non-writable segment. -/
def Elf.portKey (e : Elf) (k : Word) : Bool :=
  k &&& 7 == 0 && (List.range 8).all fun i => (e.romByte (k + BitVec.ofNat 64 i)).isNone

end RvLift

namespace RvLift.Arx

open RvLift RvLift.Isa RvLift.Isa.Mem Dsig.Piop.MemCheck Dsig.Piop.MemTwist

set_option autoImplicit false

/-- An access as one of Twist's. -/
def PW.top (o : PW) : TOp Word 64 := ⟨o.key, o.rd, o.wr⟩

/-- **The port's contract**: the accesses, access `j` at time `j + 1`, are consistent memory from
the image's cells on a list of keys the port holds. -/
def PortValid (e : Elf) (ops : List PW) : Prop :=
  ∃ (ks : List Word) (fin : List (Word × Word)), (∀ k ∈ ks, e.portKey k = true) ∧
    Valid (entries ks e.cell) (accs 0 (ops.map PW.top)) fin

theorem vchain_time {c : Option Word} {b : Nat} : ∀ {L : List (Access Word Word)} {f : Option Word},
    VChain c b L f → L.Pairwise (fun x y => x.time < y.time) ∧ ∀ a ∈ L, b < a.time
  | [], _, _ => ⟨List.Pairwise.nil, by simp⟩
  | a :: L, f, h => by
    obtain ⟨-, hb, hr⟩ := h
    obtain ⟨p, q⟩ := vchain_time hr
    refine ⟨List.Pairwise.cons (fun x hx => q x hx) p, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb
    · exact Nat.lt_trans hb (q x hx)

theorem vchain_lower {c : Option Word} : ∀ {L : List (Access Word Word)} {b b' : Nat} {f : Option Word},
    b' ≤ b → VChain c b L f → VChain c b' L f
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, hb, h => ⟨h.1, Nat.lt_of_le_of_lt hb h.2.1, h.2.2⟩

theorem accs_time : ∀ (t0 : Nat) (ops : List (TOp Word 64)),
    (accs t0 ops).Pairwise (fun x y => x.time < y.time)
  | _, [] => List.Pairwise.nil
  | t0, o :: t => by
    simp only [accs]
    exact List.Pairwise.cons (fun a ha => time_accs (t0 + 1) t a ha) (accs_time (t0 + 1) t)

/-- With accesses in strictly increasing time, a key's chain in `Valid` is its accesses in order. -/
theorem chain_of_valid {init fin : List (Word × Word)} {t0 : Nat} {ops : List (TOp Word 64)}
    (h : Valid init (accs t0 ops) fin) (k : Word) :
    VChain (lookup init k) 0 (accOf (accs t0 ops) k) (lookup fin k) := by
  obtain ⟨L, hp, hc⟩ := h k
  have h1 := (vchain_time hc).1
  have h2 : (accOf (accs t0 ops) k).Pairwise (fun x y => x.time < y.time) :=
    (accs_time t0 ops).filter _
  have := List.Perm.eq_of_pairwise (le := fun x y : Access Word Word => x.time < y.time)
    (fun a b _ _ hab hba => absurd (Nat.lt_trans hab hba) (Nat.lt_irrefl _)) h1 h2 hp
  rw [← this]; exact hc

theorem aligned_toNat {x : Word} (h : x &&& 7 = 0) : x.toNat % 8 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

theorem read64_write64_cell (P : Mem) {k k' : Word} (w : Word) (hk : k &&& 7 = 0) (hk' : k' &&& 7 = 0)
    (hne : k ≠ k') : (P.write64 k w).read64 k' = P.read64 k' := by
  have a := aligned_toNat hk
  have b := aligned_toNat hk'
  have hn : k.toNat ≠ k'.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have := k.isLt; have := k'.isLt
  apply read64_write64_of_disjoint <;> simp only [BitVec.toNat_sub] <;> omega

/-- The step of `portRun_of_valid`, from any cell values `m` the byte memory `P` holds. -/
theorem portRun_of_chains (ok : Word → Bool) : ∀ (ops : List PW) (t0 : Nat) (m : Word → Option Word) (P : Mem),
    (∀ k v, m k = some v → ok k = true ∧ k &&& 7 = 0 ∧ P.read64 k = v) →
    (∀ k, ∃ f, VChain (m k) 0 (accOf (accs t0 (ops.map PW.top)) k) f) →
    PortRun ok P ops
  | [], _, _, _, _, _ => trivial
  | o :: t, t0, m, P, hm, hc => by
    obtain ⟨f, hf⟩ := hc o.key
    simp only [List.map_cons, accs, accOf, List.filter_cons, PW.top, decide_true, ↓reduceIte] at hf
    obtain ⟨h1, -, h3⟩ := hf
    obtain ⟨hok, hal, hrd⟩ := hm _ _ h1
    refine ⟨hok, hal, hrd.symm, ?_⟩
    refine portRun_of_chains ok t (t0 + 1) (fun k => if k = o.key then some o.wr else m k) _ ?_ ?_
    · intro k v hv
      by_cases hk : k = o.key
      · subst hk
        simp only [↓reduceIte, Option.some.injEq] at hv; subst hv
        exact ⟨hok, hal, read64_write64 _ _ _⟩
      · simp only [hk, ↓reduceIte] at hv
        obtain ⟨a, b, c⟩ := hm k v hv
        exact ⟨a, b, by rw [read64_write64_cell _ _ hal b (Ne.symm hk), c]⟩
    · intro k
      by_cases hk : k = o.key
      · subst hk
        exact ⟨f, by simpa [accOf] using vchain_lower (Nat.zero_le _) h3⟩
      · obtain ⟨f', hf'⟩ := hc k
        refine ⟨f', ?_⟩
        simp only [hk, ↓reduceIte]
        simpa [List.map_cons, accs, accOf, List.filter_cons, PW.top, Ne.symm hk] using hf'

/-- **The contract gives the run of the accesses**: each reads its cell's word in the image after
the earlier writes, at a key the port holds. -/
theorem portRun_of_valid {e : Elf} {ops : List PW} (h : PortValid e ops) : PortRun e.portKey e.imageByte ops := by
  obtain ⟨ks, fin, hks, hv⟩ := h
  refine portRun_of_chains e.portKey ops 0 (lookup (entries ks e.cell)) e.imageByte ?_
    (fun k => ⟨_, chain_of_valid hv k⟩)
  intro k v hk
  rw [lookup_entries] at hk
  split at hk
  · rename_i hm
    simp only [Option.some.injEq] at hk; subst hk
    have hp := hks k hm
    refine ⟨hp, ?_, rfl⟩
    simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq] at hp
    exact hp.1
  · cases hk

#assert_std_axioms portRun_of_valid portRun_of_chains chain_of_valid read64_write64_cell

end RvLift.Arx
