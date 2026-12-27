import PanZk.Solana.Blake3
import PanZk.Solana.Table
import Dsig.Prelude.CollisionIn

/-!
# An authenticated map from Solana addresses to account commitments

Agave's bank hash commits to the accounts through the lattice hash, a set hash: it cannot open
one account, so a proof cannot show against it that a transaction read the balance an account
held. This module states the map a proof carries beside it, from a trusted checkpoint on.

**What the map holds (`Val`).** For a live account at address `k`, the root node of the BLAKE3
tree of its image and the image's length (`valOf`). Its lattice hash follows from the root node
alone (`Fold.latticeOut`), and the image's other chunks are fixed by the stored tree, so a bank
re-hashes only the chunks a transaction changed. An absent account maps to `none`.

**The commitment (`root`).** A sparse Merkle tree of depth 256 over the address bits: leaf `k`
is `leafHash (m k)`, a node hashes its two children. The two hash functions are parameters; the
fold instantiates them with the Keccak-based hashes its recursion proves cheaply. `path_sound`:
a path that evaluates to the root from leaf value `v` at address `k` shows `m k = v`, and
evaluating the same siblings from any `v'` gives the root of the map updated at `k`, or two
inputs hashed along the path collide under `leafHash` or `node`.

**Consistency with the lattice (`Consistent`, `consistent_write`).** A map and a lattice vector
are consistent when some account state has the map's values and the vector is the sum of the
lattice hashes of its live images. Writing one account's new value into the map while subtracting
the old image's lattice hash and adding the new one's keeps them consistent; so does a run of
such writes, which is how a bank's changes move from the parent bank's map and vector to the
child's.
-/

namespace PanZk.Solana.AccountMap

open PanZk.Solana.Blake3 (Output rootOutput lattice)
open PanZk.Solana.BankSlab (Raw)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- What the map stores for a live account. -/
structure Val where
  root : Output
  len : Nat

/-- The value of an account image. -/
def valOf (img : Bytes) : Val := ⟨rootOutput img, img.length⟩

/-- The eight bits of a byte, most significant first. -/
def byteBits (b : UInt8) : List Bool := (List.range 8).reverse.map fun j => b.toNat.testBit j

/-- The address bits, most significant first: 256 for an address. -/
def bits (k : Bytes) : List Bool := k.flatMap byteBits

/-- A byte from its bits, most significant first. -/
def ofBits (l : List Bool) : UInt8 := UInt8.ofNat (l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)

/-- Bytes from bits, eight at a time. -/
def fromBits : List Bool → Bytes
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    ofBits [b0, b1, b2, b3, b4, b5, b6, b7] :: fromBits rest
  | _ => []

set_option maxRecDepth 100000 in
theorem ofBits_byteBits_lt : ∀ n, n < 256 → ofBits (byteBits (UInt8.ofNat n)) = UInt8.ofNat n := by
  decide

theorem ofBits_byteBits (b : UInt8) : ofBits (byteBits b) = b := by
  have := ofBits_byteBits_lt b.toNat b.toNat_lt
  simpa using this

theorem fromBits_bits : ∀ k : Bytes, fromBits (bits k) = k
  | [] => rfl
  | b :: k => by
    have e : bits (b :: k) = byteBits b ++ bits k := by simp [bits]
    rw [e]
    unfold byteBits
    simp only [List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
      List.reverse_nil, List.map_cons, List.map_nil, List.cons_append]
    rw [fromBits]
    congr 1
    · exact ofBits_byteBits b
    · exact fromBits_bits k

theorem bits_injective {k k' : Bytes} (h : bits k = bits k') : k = k' := by
  rw [← fromBits_bits k, h, fromBits_bits]

theorem bits_length (k : Bytes) : (bits k).length = 8 * k.length := by
  induction k with
  | nil => rfl
  | cons b k ih => simp [bits, byteBits] at ih ⊢; omega

/-! ## The sparse Merkle tree -/

section Tree
variable {D : Type} (leafHash : Option Val → D) (node : D → D → D)

/-- The root of the subtree below the bit prefix `p` (most significant bit first) for a map
given on bit strings, `d` levels above the leaves. -/
def rootAt : Nat → (List Bool → Option Val) → List Bool → D
  | 0, m, p => leafHash (m p.reverse)
  | d + 1, m, p => node (rootAt d m (false :: p)) (rootAt d m (true :: p))

/-- The root of a map on bit strings: the tree of depth 256 below the empty prefix. -/
def root (m : List Bool → Option Val) : D := rootAt leafHash node 256 m []

/-- Evaluate a path: the leaf hash and the siblings from the root down, along `path`. -/
def eval : List Bool → D → List D → D
  | [], h, _ => h
  | _ :: _, h, [] => h
  | b :: path, h, s :: sibs => if b then node s (eval path h sibs) else node (eval path h sibs) s

/-- The child pairs `node` hashes while evaluating `path` from leaf hash `h` with `sibs`. -/
def evalInputs : List Bool → D → List D → List (D × D)
  | [], _, _ => []
  | _ :: _, _, [] => []
  | b :: path, h, s :: sibs =>
    (if b then (s, eval node path h sibs) else (eval node path h sibs, s)) ::
      evalInputs path h sibs

/-- The child pairs `node` hashes along `path` inside the tree of `m` below prefix `p` at depth `d`. -/
def rootPathInputs : Nat → (List Bool → Option Val) → List Bool → List Bool → List (D × D)
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | d + 1, m, p, b :: path =>
    (rootAt leafHash node d m (false :: p), rootAt leafHash node d m (true :: p)) ::
      rootPathInputs d m (b :: p) path

/-- The map on bit strings updated at `q`. -/
def setAt (m : List Bool → Option Val) (q : List Bool) (v : Option Val) : List Bool → Option Val :=
  fun p => if p = q then v else m p

/-- A subtree none of whose leaves is `q` does not see an update at `q`. -/
theorem rootAt_set_other : ∀ {d : Nat} {m : List Bool → Option Val} {p q : List Bool}
    {v' : Option Val}, (∀ r, ¬ (p.reverse ++ r = q)) →
    rootAt leafHash node d m p = rootAt leafHash node d (setAt m q v') p
  | 0, m, p, q, v', h => by
    simp only [rootAt, setAt]
    have ne : ¬ (p.reverse = q) := by simpa using h []
    simp only [ne, ↓reduceIte]
  | d + 1, m, p, q, v', h => by
    simp only [rootAt]
    rw [← rootAt_set_other (p := false :: p) (fun r e => h (false :: r) (by simpa using e)),
      ← rootAt_set_other (p := true :: p) (fun r e => h (true :: r) (by simpa using e))]

/-- **Opening and updating.** If the path along `path` (of length `d`) from leaf value `v`
evaluates to the root of the subtree below prefix `p`, then the map holds `v` at
`p.reverse ++ path`, and the same siblings evaluate from any `v'` to the root of the map updated
there; or the two leaf values collide under `leafHash`, or two child pairs along the path collide
under `node`. -/
theorem path_sound [DecidableEq D] : ∀ (d : Nat) (m : List Bool → Option Val) (p path : List Bool)
    (v : Option Val) (sibs : List D), path.length = d → sibs.length = d →
    eval node path (leafHash v) sibs = rootAt leafHash node d m p →
    (m (p.reverse ++ path) = v ∧ ∀ v', eval node path (leafHash v') sibs =
      rootAt leafHash node d (setAt m (p.reverse ++ path) v') p) ∨
    Dsig.CollisionIn leafHash [v, m (p.reverse ++ path)] ∨
    Dsig.CollisionIn (fun q : D × D => node q.1 q.2)
      (evalInputs node path (leafHash v) sibs ++ rootPathInputs leafHash node d m p path)
  | 0, m, p, path, v, sibs, hp, _, h => by
    cases path with
    | cons _ _ => simp at hp
    | nil =>
      simp only [eval, rootAt] at h
      by_cases e : m p.reverse = v
      · refine .inl ⟨by simpa using e, fun v' => ?_⟩
        simp [eval, rootAt, setAt]
      · refine .inr (.inl (Dsig.CollisionIn.intro (by simp) (by simp) (Ne.symm e) ?_))
        simpa using h
  | d + 1, m, p, path, v, sibs, hp, hs, h => by
    cases path with
    | nil => simp at hp
    | cons b path =>
      cases sibs with
      | nil => simp at hs
      | cons s sibs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hp hs
        simp only [eval, rootAt] at h
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases e : (eval node path (leafHash v) sibs, s) =
              (rootAt leafHash node d m (false :: p), rootAt leafHash node d m (true :: p))
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            rcases path_sound d m (false :: p) path v sibs hp hs e1 with ⟨get, upd⟩ | cl | cn
            · refine .inl ⟨by simpa using get, fun v' => ?_⟩
              simp only [eval, rootAt, Bool.false_eq_true, ↓reduceIte]
              rw [upd v', e2]
              congr 1
              · simp
              · apply rootAt_set_other leafHash node
                intro q hq
                simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hq
                exact absurd (List.append_cancel_left hq) (by simp)
            · exact .inr (.inl (by simpa using cl))
            · refine .inr (.inr (cn.mono fun q hq => ?_))
              simp only [evalInputs, rootPathInputs, Bool.false_eq_true, ↓reduceIte]
              rcases List.mem_append.1 hq with hq | hq
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
          · refine .inr (.inr (Dsig.CollisionIn.intro ?_ ?_ e h))
            · simp [evalInputs]
            · exact List.mem_append_right _ List.mem_cons_self
        | true =>
          simp only [↓reduceIte] at h
          by_cases e : (s, eval node path (leafHash v) sibs) =
              (rootAt leafHash node d m (false :: p), rootAt leafHash node d m (true :: p))
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            rcases path_sound d m (true :: p) path v sibs hp hs e2 with ⟨get, upd⟩ | cl | cn
            · refine .inl ⟨by simpa using get, fun v' => ?_⟩
              simp only [eval, rootAt, ↓reduceIte]
              rw [upd v', e1]
              congr 1
              · apply rootAt_set_other leafHash node
                intro q hq
                simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hq
                exact absurd (List.append_cancel_left hq) (by simp)
              · simp
            · exact .inr (.inl (by simpa using cl))
            · refine .inr (.inr (cn.mono fun q hq => ?_))
              simp only [evalInputs, rootPathInputs, ↓reduceIte]
              rcases List.mem_append.1 hq with hq | hq
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
          · refine .inr (.inr (Dsig.CollisionIn.intro ?_ ?_ e h))
            · simp [evalInputs]
            · exact List.mem_append_right _ List.mem_cons_self

end Tree

/-! ## Consistency with the lattice vector -/

open PanZk.Solana (Account image)

/-- Lattice coordinate `i` of the account at `k`, zero when absent. -/
def latAcc (k : Bytes) (a : Option Account) (i : Fin 1024) : Int :=
  match a with
  | none => 0
  | some a => (lattice (image k a) i).val

/-- The map's value for the account at `k`. -/
def entry (k : Bytes) (a : Option Account) : Option Val := a.map fun a => valOf (image k a)

/-- The lattice hash depends on an account only through its stored value. -/
theorem latAcc_of_entry {k : Bytes} {a b : Option Account} (h : entry k a = entry k b) (i : Fin 1024) :
    latAcc k a i = latAcc k b i := by
  cases a <;> cases b <;> simp_all [entry, latAcc, valOf, lattice, Blake3.xofBlock]

/-- A map and a lattice vector agree: some account state, whose live accounts lie in a
duplicate-free list of 32-byte addresses, has the map's values at the addresses' bits and none
elsewhere, and the vector is the sum of its accounts' lattice hashes. -/
def Consistent (M : List Bool → Option Val) (raw : Raw) : Prop :=
  ∃ (S : PanZk.Solana.State) (keys : List Bytes), keys.Nodup ∧ (∀ k, S k ≠ none → k ∈ keys) ∧
    (∀ k ∈ keys, k.length = 32) ∧
    (∀ k, k.length = 32 → M (bits k) = entry k (S k)) ∧
    (∀ bs, (∀ k, k.length = 32 → bits k ≠ bs) → M bs = none) ∧
    ∀ i, ((raw i).val : Int) = (keys.map fun k => latAcc k (S k) i).sum % 65536

theorem sum_update (f g : Bytes → Int) (keys : List Bytes) (nodup : keys.Nodup) (k : Bytes)
    (mem : k ∈ keys) (same : ∀ k', k' ≠ k → g k' = f k') :
    (keys.map g).sum = (keys.map f).sum - f k + g k := by
  have parts := PanZk.Solana.sum_split f (fun k' => g k' - f k') keys
  have one := PanZk.Solana.sum_single (fun k' => g k' - f k') keys nodup k mem
    (fun k' ne => by simp [same k' ne])
  have e : (keys.map g) = keys.map fun k' => f k' + (g k' - f k') :=
    List.map_congr_left (fun _ _ => by omega)
  rw [e, parts, one]; omega

/-- **Writing one account keeps the map and the vector consistent.** If the map holds
`entry k old` at `k`, and the vector moves by the new account's lattice hash minus the old
one's, the map with `entry k new` written at `k` is consistent with the new vector. -/
theorem consistent_write {M : List Bool → Option Val} {raw : Raw} (c : Consistent M raw)
    {k : Bytes} (hk : k.length = 32) (old new : Option Account) (hold : M (bits k) = entry k old)
    (raw' : Raw)
    (hraw : ∀ i, ((raw' i).val : Int) = ((raw i).val - latAcc k old i + latAcc k new i) % 65536) :
    Consistent (setAt M (bits k) (entry k new)) raw' := by
  obtain ⟨S, keys, nodup, cover, lens, at32, none32, sum⟩ := c
  have same : ∀ i, latAcc k old i = latAcc k (S k) i :=
    latAcc_of_entry (hold.symm.trans (at32 k hk))
  let S' : PanZk.Solana.State := fun k' => if k' = k then new else S k'
  let keys' := if k ∈ keys then keys else k :: keys
  have mem : k ∈ keys' := by by_cases h : k ∈ keys <;> simp [keys', h]
  have nodup' : keys'.Nodup := by
    by_cases h : k ∈ keys
    · simp [keys', h, nodup]
    · simp only [keys', h, ↓reduceIte]; exact List.nodup_cons.2 ⟨h, nodup⟩
  refine ⟨S', keys', nodup', fun k' hk' => ?_, fun k' hk' => ?_, fun k' hk' => ?_, fun bs hbs => ?_,
    fun i => ?_⟩
  · by_cases e : k' = k
    · rw [e]; exact mem
    · have : S k' ≠ none := by simpa [S', e] using hk'
      have := cover k' this
      by_cases h : k ∈ keys <;> simp [keys', h, this]
  · by_cases h : k ∈ keys
    · simp only [keys', h, ↓reduceIte] at hk'; exact lens k' hk'
    · simp only [keys', h, ↓reduceIte, List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · exact hk
      · exact lens k' hk'
  · simp only [setAt, S']
    by_cases e : k' = k
    · subst e; simp
    · have ne : bits k' ≠ bits k := fun h => e (bits_injective h)
      simp [ne, e, at32 k' hk']
  · have ne : bs ≠ bits k := fun h => hbs k hk h.symm
    simp only [setAt, ne, ↓reduceIte]
    exact none32 bs hbs
  · -- the old sum over `keys'` equals the sum over `keys`
    have old : (keys'.map fun k' => latAcc k' (S k') i).sum = (keys.map fun k' => latAcc k' (S k') i).sum := by
      by_cases h : k ∈ keys
      · simp [keys', h]
      · have z : S k = none := by
          by_cases e : S k = none
          · exact e
          · exact absurd (cover k e) h
        simp [keys', h, z, latAcc]
    have upd := sum_update (fun k' => latAcc k' (S k') i) (fun k' => latAcc k' (S' k') i) keys'
      nodup' k mem (fun k' ne => by simp [S', ne])
    simp only [S', ↓reduceIte] at upd
    rw [upd, old, hraw i, same i]
    have := sum i
    omega

/-! ## Building and advancing a map from a bank snapshot -/

/-- Only exact encodings of addresses are map keys. In particular, truncated
or overlong bit strings cannot alias a key through `fromBits`. -/
def accountMap (s : State) (bs : List Bool) : Option Val :=
  let k := fromBits bs
  if k.length = 32 ∧ bits k = bs then entry k (s k) else none

theorem accountMap_bits (s : State) {k : Bytes} (hk : k.length = 32) :
    accountMap s (bits k) = entry k (s k) := by
  simp [accountMap, fromBits_bits, hk]

/-- Read the supplied snapshot at its enumerated addresses only. Its
completeness relative to a trusted bank is a separate question. -/
def snapshot (keys : List Bytes) (read : State) : State :=
  fun k => if k ∈ keys then read k else none

def snapshotRaw (keys : List Bytes) (read : State) : Raw := fun i =>
  ⟨(((keys.map fun k => latAcc k (read k) i).sum) % 65536).toNat, by omega⟩

def keysOk (keys : List Bytes) : Bool :=
  decide keys.Nodup && keys.all (fun k => k.length == 32)

theorem snapshot_consistent {keys : List Bytes} (ok : keysOk keys = true) (read : State) :
    Consistent (accountMap (snapshot keys read)) (snapshotRaw keys read) := by
  simp only [keysOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ok
  refine ⟨snapshot keys read, keys, ok.1, ?_, ok.2, fun _ hk => accountMap_bits _ hk, ?_, ?_⟩
  · intro k live
    by_cases mem : k ∈ keys
    · exact mem
    · exact absurd (by simp [snapshot, mem]) live
  · intro bs invalid
    simp only [accountMap]
    split
    · next h => exact absurd h.2 (invalid _ h.1)
    · rfl
  · intro i
    have eq : keys.map (fun k => latAcc k (snapshot keys read k) i) =
        keys.map (fun k => latAcc k (read k) i) :=
      List.map_congr_left fun k hk => by simp [snapshot, hk]
    rw [eq]
    simp only [snapshotRaw]
    omega

theorem accountMap_write (s : State) (c : Change) (hk : c.key.length = 32) :
    accountMap (s.write c) = setAt (accountMap s) (bits c.key) (entry c.key c.new) := by
  funext bs
  by_cases e : bs = bits c.key
  · subst bs
    simp [accountMap_bits _ hk, setAt, State.write]
  · simp only [setAt, e, ↓reduceIte, accountMap, State.write]
    split
    · next h =>
      have ne : fromBits bs ≠ c.key := fun eq => e (h.2.symm.trans (congrArg bits eq))
      rw [ite_eq_right ne]
    · rfl

/-- Replay checks each old account before overwriting it. The vector is the
one used by the bank step, including reduction modulo 65536 after every update. -/
theorem consistent_run {s t : State} {cs : List Change} {raw : Raw}
    (start : Consistent (accountMap s) raw) (keys : ∀ c ∈ cs, c.key.length = 32)
    (ok : run s cs = some t) : Consistent (accountMap t) (Table.advance raw cs) := by
  induction cs generalizing s raw with
  | nil =>
    simp only [run, Option.some.injEq] at ok
    subst t
    have eq : Table.advance raw [] = raw := by
      funext i
      apply Fin.ext
      simp only [Table.advance, Table.net, List.map_nil, List.sum_nil]
      have := (raw i).isLt
      omega
    rwa [eq]
  | cons c cs ih =>
    rw [run] at ok
    split at ok
    · rename_i old
      have hk := keys c List.mem_cons_self
      have moved : Consistent (accountMap (s.write c)) (Table.advance raw [c]) := by
        rw [accountMap_write s c hk]
        apply consistent_write start hk c.old c.new (by rw [accountMap_bits _ hk, old])
        intro i
        have value (x : Option Account) :
            BankStep.latOpt (x.map (image c.key)) i = latAcc c.key x i := by cases x <;> rfl
        simp only [Table.advance, Table.net, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Change.post, Change.pre, value]
        omega
      have eq : Table.advance raw (c :: cs) = Table.advance (Table.advance raw [c]) cs := by
        funext i
        apply Fin.ext
        simp only [Table.advance, Table.net, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      rw [eq]
      exact ih moved (fun x hx => keys x (List.mem_cons_of_mem _ hx)) ok
    · contradiction

theorem snapshot_run {keys : List Bytes} (read : State) {cs : List Change} {t : State}
    (input : keysOk keys = true) (addresses : (cs.map Change.key).all (fun k => k.length == 32) = true)
    (ok : run (snapshot keys read) cs = some t) :
    Consistent (accountMap t) (Table.advance (snapshotRaw keys read) cs) := by
  simp only [List.all_eq_true, beq_iff_eq] at addresses
  exact consistent_run (snapshot_consistent input read)
    (fun c hc => addresses c.key (List.mem_map_of_mem hc)) ok

/-! ## Opening an address -/

/-- **Opening and writing an address.** A path along the bits of the 32-byte address `k` that
evaluates from `v` to the root shows the map holds `v` at `k`, and the same siblings evaluate from
any `v'` to the root of the map with `v'` written at `k`; or the two leaf values collide under
`leafHash`, or two child pairs along the path collide under `node`. -/
theorem open_write {D : Type} [DecidableEq D] (leafHash : Option Val → D) (node : D → D → D)
    (M : List Bool → Option Val) {k : Bytes} (hk : k.length = 32) (v : Option Val) (sibs : List D)
    (hs : sibs.length = 256) (h : eval node (bits k) (leafHash v) sibs = root leafHash node M) :
    (M (bits k) = v ∧ ∀ v', eval node (bits k) (leafHash v') sibs =
      root leafHash node (setAt M (bits k) v')) ∨
    Dsig.CollisionIn leafHash [v, M (bits k)] ∨
    Dsig.CollisionIn (fun q : D × D => node q.1 q.2)
      (evalInputs node (bits k) (leafHash v) sibs ++ rootPathInputs leafHash node 256 M [] (bits k)) := by
  have len : (bits k).length = 256 := by rw [bits_length, hk]
  simpa [root] using path_sound leafHash node 256 M [] (bits k) v sibs len hs h

#assert_std_axioms path_sound consistent_write open_write fromBits_bits

end PanZk.Solana.AccountMap
