import Dsig.Piop.MemCheck
import Trjitt.Decompile.SymExec

/-!
# The read/write table a path's computed-address accesses become

The symbolic executor follows a load or store whose address is not a constant by taking a value
for the address (`Sym.addrOf`), which makes a data value a guard of the path. Its replacement,
stated here before the executor is grown to it: a region a path ever addresses through a computed
address is *dynamic*, and every access of a dynamic region, constant address or not, is one record
of the block's read/write table (`Dsig.Piop.MemCheck`, the `memtable` seat):

* key: one word, `run << 48 | (address &&& ~7)`: the run and the 8-byte cell of the VM address
  (stack `0x2…`, heap `0x3…`, input regions `0x4…` in bits 32-35); the access's offset in the cell
  is a condition of the path (`address &&& 7` is a constant), the cell is not;
* time: `(activation << 16) ||| (2 * position + 1)`, rising along the run;
* read word: a new atom of the path; written word: the read word for a load, the read word with
  the stored bytes put in for a store.

What the executor's result then assumes of memory is `TableChains`: in program order, each record
of a key reads the word the previous record of that key wrote, the first one the key's initial word
(zero for stack and heap cells, the account image for input cells). `table_chains` shows that the
table's checks give exactly that: `Dsig.Piop.MemCheck.valid_of_checks` concludes `Valid`, which
asks only for SOME time-ordered chain of each key's accesses, and with the records listed in
program order at rising times that chain is the program order (`chain_of_valid`).

Open, for the executor (trjitt `Sym.step`): records for every access of a dynamic region, and
`run_sound` for every environment in which `TableChains` holds of the run's records; then the
lowering commits each record's key, time, read and written words as lane words of
`Dsig.Compiler.SlabMemory.MemLayout`.
-/

namespace SolanaLift.Path.Table
open Dsig.Piop.MemCheck Trjitt.Decompile.Sym

set_option autoImplicit false

section generic
variable {K V : Type}

/-- A chain's times rise strictly, and every one is above the start. -/
theorem vchain_sorted : ∀ {c : Option V} {t0 : Nat} {L : List (Access K V)} {f : Option V},
    VChain c t0 L f → (∀ a ∈ L, t0 < a.time) ∧ L.Pairwise (fun a b => a.time < b.time)
  | _, _, [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | _, _, a :: t, _, ⟨_, ht, hch⟩ => by
    obtain ⟨h1, h2⟩ := vchain_sorted hch
    refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ht
    · exact Nat.lt_trans ht (h1 b hb)

/-- Two lists of one multiset, each strictly increasing in time, are equal. -/
theorem eq_of_perm_sorted : ∀ {L M : List (Access K V)}, L.Perm M →
    L.Pairwise (fun a b => a.time < b.time) → M.Pairwise (fun a b => a.time < b.time) → L = M
  | [], _, h, _, _ => (List.perm_nil.mp h.symm).symm
  | a :: L, [], h, _, _ => absurd h.length_eq (by simp)
  | a :: L, b :: M, h, hL, hM => by
    rw [List.pairwise_cons] at hL hM
    have hab : a = b := by
      rcases List.mem_cons.mp (h.subset (List.mem_cons_self ..)) with e | ha
      · exact e
      · rcases List.mem_cons.mp (h.symm.subset (List.mem_cons_self ..)) with e | hb
        · exact e.symm
        · exact absurd (Nat.lt_trans (hM.1 a ha) (hL.1 b hb)) (Nat.lt_irrefl _)
    subst hab
    rw [eq_of_perm_sorted (List.perm_cons a |>.mp h) hL.2 hM.2]

variable [DecidableEq K]

/-- **What a table proof gives a program-ordered trace.** When the accesses are listed in program
order at strictly rising times (`hs`), `Valid` is the chain of each key in program order: every
access of a key reads the value its previous access in the list wrote, the first one the key's
initial value, and the key's final value is the last write.

Who discharges the hypotheses: `hv` is `valid_of_checks`, from the table's balance and order
checks; `hs` is a fact of how the path's records are timed (activation, then position). -/
theorem chain_of_valid {init : List (K × V)} {acc : List (Access K V)} {fin : List (K × V)}
    (hv : Valid init acc fin) (hs : acc.Pairwise (fun a b => a.time < b.time)) (k : K) :
    VChain (lookup init k) 0 (accOf acc k) (lookup fin k) := by
  obtain ⟨L, hL, hch⟩ := hv k
  rw [← eq_of_perm_sorted hL (vchain_sorted hch).2 (hs.sublist List.filter_sublist)]
  exact hch

end generic

/-- One record of a path's table, as expressions over the path's atoms: key word, time, word read
and word written. -/
structure Rec where
  key : E
  time : Nat
  rd : E
  wr : E
  deriving Repr, DecidableEq

/-- The table's access a record is under the environment `ρ` (`src`, the checker's word, is the
time of the write it reads, `0` for the initial word). -/
def Rec.eval (ρ : Env) (src : Nat) (r : Rec) : Access UInt64 UInt64 :=
  { key := r.key.eval ρ, time := r.time, src, rd := r.rd.eval ρ, wr := r.wr.eval ρ }

/-- The table's accesses are the path's records under `ρ`, in order. -/
def Matches (ρ : Env) : List Rec → List (Access UInt64 UInt64) → Prop
  | [], [] => True
  | r :: rs, a :: as => a = r.eval ρ a.src ∧ Matches ρ rs as
  | _, _ => False

/-- What a path's result assumes of memory: in program order, each record of a key reads the word
the previous record of that key wrote, the first one the key's initial word. -/
def TableChains (init : List (UInt64 × UInt64)) (acc : List (Access UInt64 UInt64)) : Prop :=
  ∀ k, ∃ f, VChain (lookup init k) 0 (accOf acc k) f

theorem matches_times {ρ : Env} : ∀ {recs : List Rec} {acc : List (Access UInt64 UInt64)},
    Matches ρ recs acc → acc.map (·.time) = recs.map (·.time)
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | r :: rs, a :: as, ⟨h, hr⟩ => by
    rw [List.map_cons, List.map_cons, matches_times hr, congrArg Access.time h]
    rfl

/-- **The table's checks give what a path's result assumes of memory.** For accesses that are a
path's records under `ρ` (`hm`), listed at strictly rising times (`hs`), a valid table (`hv`) has
every key's records chained in program order.

Who discharges the hypotheses: `hv` is `Dsig.Piop.MemCheck.valid_of_checks` (the receiver's
balance and order checks, with the initial keys distinct); `hm` is how the prover lays the records
into the table's lanes; `hs` is the records' timing, a computation on the path. -/
theorem table_chains {ρ : Env} {init : List (UInt64 × UInt64)} {recs : List Rec}
    {acc : List (Access UInt64 UInt64)} {fin : List (UInt64 × UInt64)}
    (hm : Matches ρ recs acc) (hs : recs.Pairwise (fun a b => a.time < b.time))
    (hv : Valid init acc fin) : TableChains init acc := by
  have hs' : acc.Pairwise (fun a b => a.time < b.time) := by
    have h := (List.pairwise_map (l := recs) (f := (·.time)) (R := (· < ·))).mpr hs
    rw [← matches_times hm] at h
    exact List.pairwise_map.mp h
  exact fun k => ⟨_, chain_of_valid hv hs' k⟩

end SolanaLift.Path.Table
