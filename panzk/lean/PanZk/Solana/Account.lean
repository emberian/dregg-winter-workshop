import Std

/-!
# Solana accounts and account changes, in the form the Accounts Lattice Hash consumes

This module is the interface between the two halves of a proof of Solana:

* the leaves (one proof per transaction of a program's lifted logic) state which accounts a
  transaction changed, as an `Effect`;
* the consensus half (`Solana.Chain` and what builds on it) takes the changes
  of a whole bank, hashes each old and new account into the lattice, and proves the bank hash.

The only byte format here is `image`: the preimage Agave feeds to BLAKE3 for one live account
(SIMD-0215, `lt_hash` of an account): the lamports as eight little-endian bytes, the data, one
byte for the executable flag, the 32-byte owner, the 32-byte address. Rent epoch is not hashed.
An account with zero lamports is absent and contributes no image; `Change.old = none` or
`Change.new = none` says so.

`image_injective`: an image determines its address and every field, so a statement about images
is a statement about accounts. `run_net`: for changes that run in order from one state to another
(each starting from the value the previous one left), any additive measure of the changes equals
the same measure of the net change table, which is what lets a block's table be assembled from
transaction effects.
-/

namespace PanZk.Solana

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- `k` little-endian bytes of `n`. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leBytes k (n / 256)

@[simp] theorem leBytes_length (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem leBytes_injective : ∀ (k a b : Nat), a < 256 ^ k → b < 256 ^ k →
    leBytes k a = leBytes k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, h => by
    simp only [leBytes, List.cons.injEq] at h
    have low : a % 256 = b % 256 := by
      have := congrArg UInt8.toNat h.1
      simpa [UInt8.toNat_ofNat', Nat.mod_mod] using this
    have high := leBytes_injective k (a / 256) (b / 256)
      (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) h.2
    omega

/-- A live account. `owner` is the 32-byte address of the owning program. -/
structure Account where
  lamports : UInt64
  data : Bytes
  executable : Bool
  owner : Bytes
  deriving DecidableEq, Repr

/-- Agave's `MAX_PERMITTED_DATA_LENGTH`. -/
def maxData : Nat := 10 * 1024 * 1024

structure Account.WF (a : Account) : Prop where
  live : 0 < a.lamports.toNat
  owner : a.owner.length = 32
  data : a.data.length ≤ maxData

def flagByte (b : Bool) : UInt8 := if b then 1 else 0

theorem flagByte_injective {a b : Bool} (h : flagByte a = flagByte b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [flagByte] at h)

/-- The bytes hashed into the lattice for the live account `a` at address `key`. -/
def image (key : Bytes) (a : Account) : Bytes :=
  leBytes 8 a.lamports.toNat ++ a.data ++ [flagByte a.executable] ++ a.owner ++ key

theorem image_length (key : Bytes) (a : Account) (hk : key.length = 32) (ho : a.owner.length = 32) :
    (image key a).length = 73 + a.data.length := by
  simp [image, hk, ho]; omega

/-- An image determines the address and the account. -/
theorem image_injective {k k' : Bytes} {a a' : Account}
    (hk : k.length = 32) (hk' : k'.length = 32)
    (ho : a.owner.length = 32) (ho' : a'.owner.length = 32)
    (h : image k a = image k' a') : k = k' ∧ a = a' := by
  unfold image at h
  obtain ⟨h1, hkey⟩ := List.append_inj' h (hk.trans hk'.symm)
  obtain ⟨h2, hown⟩ := List.append_inj' h1 (ho.trans ho'.symm)
  obtain ⟨h3, hflag⟩ := List.append_inj' h2 rfl
  obtain ⟨hlam, hdata⟩ := List.append_inj h3 (by simp)
  have lam : a.lamports = a'.lamports :=
    UInt64.toNat_inj.1 (leBytes_injective 8 _ _ a.lamports.toNat_lt a'.lamports.toNat_lt hlam)
  have flag : a.executable = a'.executable := flagByte_injective (List.cons.inj hflag).1
  refine ⟨hkey, ?_⟩
  cases a; cases a'
  simp_all

/-- One address before and after. `none` is absence (zero lamports). -/
structure Change where
  key : Bytes
  old : Option Account
  new : Option Account
  deriving DecidableEq, Repr

/-- A well-formed change: a 32-byte address and live accounts on both sides. A read is a change
with `old = new`: a leaf that reads an account it does not write puts it in its effect that way,
so `run` checks what it read against the bank and writes nothing, and it adds nothing to the
lattice. A bank's table holds only real changes (`Table.Ok.changed`). -/
structure Change.WF (c : Change) : Prop where
  key : c.key.length = 32
  old : ∀ a, c.old = some a → a.WF
  new : ∀ a, c.new = some a → a.WF

def Change.pre (c : Change) : Option Bytes := c.old.map (image c.key)
def Change.post (c : Change) : Option Bytes := c.new.map (image c.key)

/-- The live images a list of changes removes from the lattice, in order. -/
def pre (cs : List Change) : List Bytes := cs.filterMap Change.pre
/-- The live images a list of changes adds to the lattice, in order. -/
def post (cs : List Change) : List Bytes := cs.filterMap Change.post

/-- The accounts of a bank: every address is absent or holds a live account. -/
abbrev State := Bytes → Option Account

def State.write (s : State) (c : Change) : State :=
  fun k => if k = c.key then c.new else s k

/-- Apply changes in order. Each must start from the value the state holds. -/
def run (s : State) : List Change → Option State
  | [] => some s
  | c :: cs => if s c.key = c.old then run (s.write c) cs else none

/-- What one transaction did to the accounts: its changes in execution order. A leaf proof's
public statement determines this list (under whatever digest the join of leaves uses). -/
structure Effect where
  changes : List Change
  deriving DecidableEq, Repr

/-- The changes of a block's transactions, in block order. -/
def flatten (es : List Effect) : List Change := es.flatMap Effect.changes

/-- The net change table between two states over the addresses `keys`: one row per address whose
value differs. With `keys` strictly increasing this is the table the bank proof hashes. -/
def netTable (keys : List Bytes) (s s' : State) : List Change :=
  keys.filterMap fun k => if s k = s' k then none else some ⟨k, s k, s' k⟩

theorem run_untouched {s s' : State} {cs : List Change} (h : run s cs = some s') (k : Bytes)
    (hk : ∀ c ∈ cs, c.key ≠ k) : s' k = s k := by
  induction cs generalizing s with
  | nil => simp [run] at h; rw [h]
  | cons c cs ih =>
    simp only [run] at h
    split at h
    · rw [ih h (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc'))]
      simp [State.write, Ne.symm (hk c (List.mem_cons_self))]
    · contradiction

/-- A run is read-your-writes at every step: the changes of a block, taken transaction by
transaction, agree with the bank's own sequence of states. -/
theorem run_append {s : State} {cs ds : List Change} :
    run s (cs ++ ds) = (run s cs).bind (fun m => run m ds) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, run]
    split
    · exact ih
    · rfl

theorem sum_single (f : Bytes → Int) (keys : List Bytes) (nodup : keys.Nodup) (x : Bytes)
    (mem : x ∈ keys) (zero : ∀ k, k ≠ x → f k = 0) : (keys.map f).sum = f x := by
  induction keys with
  | nil => cases mem
  | cons k ks ih =>
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases e : k = x
    · subst e
      have rest : (ks.map f).sum = 0 := by
        clear ih mem nodup nd
        induction ks with
        | nil => rfl
        | cons j js ihj =>
          have ne : j ≠ k := fun e => notin (e ▸ List.mem_cons_self)
          have tail := ihj (fun m => notin (List.mem_cons_of_mem _ m))
          simp only [List.map_cons, List.sum_cons, zero j ne, tail]
          rfl
      omega
    · have tail := ih nd (by
        rcases List.mem_cons.mp mem with m | m
        · exact absurd m.symm e
        · exact m)
      rw [zero k e, tail]
      omega

theorem sum_split (f g : Bytes → Int) (keys : List Bytes) :
    (keys.map fun k => f k + g k).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- For any additive measure `v` of an optional account at an address (in the bank proof, one
coordinate of the lattice vector of its image, zero when absent), the signed sum over the changes
of a run telescopes to the difference between the last and first states over any duplicate-free
list of addresses that covers the changes. -/
theorem run_telescope (v : Bytes → Option Account → Int) {s s' : State} {cs : List Change}
    (h : run s cs = some s') (keys : List Bytes) (nodup : keys.Nodup)
    (cover : ∀ c ∈ cs, c.key ∈ keys) :
    (cs.map fun c => v c.key c.new - v c.key c.old).sum =
      (keys.map fun k => v k (s' k) - v k (s k)).sum := by
  induction cs generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst h
    have zero : (keys.map fun k => v k (s k) - v k (s k)) = keys.map fun _ => (0 : Int) :=
      List.map_congr_left (fun k _ => Int.sub_self _)
    rw [zero]
    clear nodup cover zero
    induction keys with
    | nil => rfl
    | cons k ks ih => simpa using ih
  | cons c cs ih =>
    simp only [run] at h
    split at h
    · rename_i start
      have rest := ih h (fun d hd => cover d (List.mem_cons_of_mem _ hd))
      have one := sum_single (fun k => v k ((s.write c) k) - v k (s k)) keys nodup c.key
        (cover c List.mem_cons_self) (fun k ne => by simp [State.write, ne])
      simp only [State.write, ↓reduceIte, start] at one
      have parts := sum_split (fun k => v k (s' k) - v k ((s.write c) k))
        (fun k => v k ((s.write c) k) - v k (s k)) keys
      have same : (keys.map fun k => v k (s' k) - v k (s k)) =
          keys.map fun k => (v k (s' k) - v k ((s.write c) k)) +
            (v k ((s.write c) k) - v k (s k)) :=
        List.map_congr_left (fun k _ => by omega)
      simp only [State.write] at rest parts same
      simp only [List.map_cons, List.sum_cons, rest, same, parts, one]
      omega
    · contradiction

/-- The same sum read off the net table: rows whose value did not change contribute zero. -/
theorem netTable_sum (v : Bytes → Option Account → Int) (keys : List Bytes) (s s' : State) :
    ((netTable keys s s').map fun c => v c.key c.new - v c.key c.old).sum =
      (keys.map fun k => v k (s' k) - v k (s k)).sum := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [netTable, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    split
    · rename_i same
      split at same
      · rename_i eq
        rw [ih, eq]; omega
      · contradiction
    · rename_i row same
      split at same
      · contradiction
      · cases same
        simp only [List.map_cons, List.sum_cons, ih]

/-- **The join of transaction effects.** If the changes of a block's transactions run from `s`
to `s'`, their signed sum equals the signed sum of the block's net change table. -/
theorem run_net (v : Bytes → Option Account → Int) {s s' : State} {cs : List Change}
    (h : run s cs = some s') (keys : List Bytes) (nodup : keys.Nodup)
    (cover : ∀ c ∈ cs, c.key ∈ keys) :
    (cs.map fun c => v c.key c.new - v c.key c.old).sum =
      ((netTable keys s s').map fun c => v c.key c.new - v c.key c.old).sum := by
  rw [run_telescope v h keys nodup cover, netTable_sum]

end PanZk.Solana
