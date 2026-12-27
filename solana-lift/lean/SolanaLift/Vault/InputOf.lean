-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Given
import SolanaLift.Vault.World

/-!
# The input that a transaction gives the program

Who sends a transaction names accounts and gives data; the runtime lays out what it has of those accounts (`inputOf`). `input_laid`: the walk goes through it (`Given.starts`), and each account is there as it was
(`AsWas`): its key, the two flags that the transaction gives it, its owner, lamports, length and data, and zeros where it may grow. An account named twice is laid out once. Two walks over one input leave one memory (`walks_same`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- An account of a transaction: a new one, with whether it signs and is written, or the one in place `j` again. -/
inductive Passed where
  | new (key : Dg) (signs writes : Bool)
  | again (j : Nat)

def flag (b : Bool) : UInt8 := if b then 1 else 0

/-- The header and the data of the account `x` with the address `k`, room to grow, and the epoch of its rent, which the runtime gives as the last there is. The fourth byte says whether it can be executed, as the account's own header
does. -/
def accBytes (x : Acc) (k : Dg) (s w : Bool) : List UInt8 :=
  [0xff, flag s, flag w, (memOf x.g).byte (.ofNat (x.a + 3)), 0, 0, 0, 0] ++ (dgB k ++ (bytesAt x.g (.ofNat (x.a + aOwner)) (48 + x.len) ++ (List.replicate (stride x.len - 96 - x.len) 0 ++ List.replicate 8 0xff)))
def slotBytes (W : World) : Passed → List UInt8
  | .new k s w => accBytes (W k) k s w
  | .again j => [.ofNat j, 0, 0, 0, 0, 0, 0, 0]
/-- What the runtime writes for the program `I`. -/
def inputBytes (W : World) (I : Dg) (ns : List Passed) (data : List UInt8) : List UInt8 :=
  leB 8 (.ofNat ns.length) ++ (ns.flatMap (slotBytes W) ++ (leB 8 (.ofNat data.length) ++ (data ++ dgB I)))

/-- A memory with this input: a stack and a heap of zeros. -/
def memWith (bs : List UInt8) : GuestMem :=
  ⟨⟨0, .empty, false⟩, ⟨0x200000000, ⟨Array.replicate 262144 0⟩, true⟩, ⟨0x300000000, ⟨Array.replicate 32768 0⟩, true⟩, ⟨0x400000000, ⟨bs.toArray⟩, true⟩, #[]⟩

/-- The memory that the program begins with. -/
def inputOf (W : World) (I : Dg) (ns : List Passed) (data : List UInt8) : GuestMem := memWith (inputBytes W I ns data)

/-- All of an account's header and data can be read, and it is no longer than an account may be. -/
structure Full (x : Acc) : Prop where
  flat : Flat x.g
  low : input ≤ x.a ∧ x.a < 2 ^ 40
  long : x.len ≤ maxLen
  there : Readable x.g (.ofNat (x.a + aOwner)) (48 + x.len)

/-! ## Bytes of the input -/

section
variable {bs : List UInt8}

theorem mem_flat (h : bs.length < 2 ^ 31) : Flat (memWith bs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, by show ByteArray.empty.size + 8 ≤ _; decide, by show (Array.replicate 262144 (0 : UInt8)).size + 8 ≤ _; simp, by show (Array.replicate 32768 (0 : UInt8)).size + 8 ≤ _; simp,
    by show bs.toArray.size + 8 ≤ _; simp; omega, rfl, rfl, rfl⟩

theorem mem_byte (h : bs.length < 2 ^ 31) {i : Nat} (hi : i < bs.length) : (memOf (memWith bs)).byte (.ofNat (input + i)) = bs[i] ∧ (memOf (memWith bs)).rd (.ofNat (input + i)) := by
  have i0 : input = 17179869184 := rfl
  have n : (UInt64.ofNat (input + i)).toNat = input + i := lit_toNat (by omega)
  have s1 : (memWith bs).stack.data.size = 262144 := by show (Array.replicate 262144 (0 : UInt8)).size = _; simp
  have s2 : (memWith bs).input.data.size = bs.length := by show bs.toArray.size = _; simp
  have inI : inInput (memWith bs) (UInt64.ofNat (input + i)).toNat := by rw [n]; show _ ∧ _ < _ + _; rw [s2]; omega
  have noS : ¬ inStack (memWith bs) (UInt64.ofNat (input + i)).toNat := by rw [n]; show ¬ (_ ∧ _ < _ + _); rw [s1]; omega
  refine ⟨?_, .inr (.inl inI)⟩
  simp only [memOf]
  rw [ite_eq_right noS, ite_eq_left inI, n, show input + i - 0x400000000 = i by omega]
  show (ByteArray.mk bs.toArray).get! i = _
  simp [ByteArray.get!, hi]

theorem bytesAt_length' (g : GuestMem) (a : UInt64) (n : Nat) : (bytesAt g a n).length = n := by simp [bytesAt]

/-- The bytes `b` of it, after `a`. -/
theorem mem_part {a b c : List UInt8} (h : (a ++ (b ++ c)).length < 2 ^ 31) : bytesAt (memWith (a ++ (b ++ c))) (.ofNat (input + a.length)) b.length = b ∧ Readable (memWith (a ++ (b ++ c))) (.ofNat (input + a.length)) b.length := by
  have go : ∀ i, (hi : i < b.length) → (memOf (memWith (a ++ (b ++ c)))).byte (.ofNat (input + a.length) + .ofNat i) = b[i] ∧ (memOf (memWith (a ++ (b ++ c)))).rd (.ofNat (input + a.length) + .ofNat i) := fun i hi => by
    have l : a.length + i < (a ++ (b ++ c)).length := by simp only [List.length_append]; omega
    obtain ⟨m1, m2⟩ := mem_byte h l
    rw [ofNat_add, Nat.add_assoc]
    refine ⟨m1.trans ?_, m2⟩
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    congr 1; omega
  refine ⟨List.ext_getElem (bytesAt_length' _ _ _) fun i h1 h2 => ?_, fun i hi => (go i hi).2⟩
  rw [← (go i h2).1]; simp [bytesAt]
end

/-- A word of eight bytes that are known. -/
theorem word_of {g : GuestMem} (F : Flat g) {p : Nat} {v : UInt64} (e : bytesAt g (.ofNat p) 8 = leB 8 v) (r : Readable g (.ofNat p) 8) : wd g p = some v := by
  rw [bytes_word] at e; rw [← leB_inj e]; exact load_word F r

/-! ## The accounts in it -/

/-- **The account `x` with the address `k` is at `a`**, as it was. -/
structure AsWas (g : GuestMem) (a : Nat) (x : Acc) (k : Dg) (s w : Bool) : Prop where
  first : g.load .b1 (.ofNat a) = some 0xff
  signs : g.load .b1 (.ofNat (a + aSigner)) = some (if s then 1 else 0)
  writes : g.load .b1 (.ofNat (a + aWritable)) = some (if w then 1 else 0)
  key : dgOf g (.ofNat (a + aKey)) = k
  same : ∀ o, aOwner ≤ o → o < aData + x.len → (memOf g).byte (.ofNat (a + o)) = (memOf x.g).byte (.ofNat (x.a + o)) ∧ (memOf g).rd (.ofNat (a + o))
  zero : ∀ o, aData + x.len ≤ o → o < aData + x.len + growth → (memOf g).byte (.ofNat (a + o)) = 0

section
variable {W : World} {I : Dg} {ns : List Passed} {data : List UInt8}

theorem accBytes_length (x : Acc) (k : Dg) (s w : Bool) : (accBytes x k s w).length = stride x.len := by
  have : 96 + x.len ≤ stride x.len := by simp only [stride]; omega
  simp only [accBytes, List.length_append, dgB_length, bytesAt_length', List.length_replicate, List.length_cons, List.length_nil]; omega

/-- The places: of an account, where the one after the first `k` begins. -/
def slotAt (W : World) (ns : List Passed) (k : Nat) : Nat := input + 8 + ((ns.take k).flatMap (slotBytes W)).length
def headOf (W : World) (ns : List Passed) (k : Nat) : Nat := match ns[k]? with | some (.again j) => slotAt W ns j | _ => slotAt W ns k
def lenOf (W : World) (ns : List Passed) (k : Nat) : Nat := match ns[k]? with
  | some (.new x _ _) => (W x).len
  | some (.again j) => match ns[j]? with | some (.new x _ _) => (W x).len | _ => 0
  | none => 0
def dataOf (W : World) (ns : List Passed) : Nat := slotAt W ns ns.length + 8

/-- What a transaction may name: no more than 32 accounts, each new once, and one again only after it is there. -/
structure Allowed (W : World) (ns : List Passed) : Prop where
  few : ns.length ≤ maxAccounts
  once : ∀ (i j : Nat) (k : Dg) (s w s' w' : Bool), ns[i]? = some (.new k s w) → ns[j]? = some (.new k s' w') → i = j
  before : ∀ (i j : Nat), ns[i]? = some (.again j) → j < i ∧ ∃ k s w, ns[j]? = some (.new k s w)
  full : ∀ (i : Nat) (k : Dg) (s w : Bool), ns[i]? = some (.new k s w) → Full (W k)

theorem slot_most (N : Allowed W ns) {i : Nat} {s : Passed} (h : ns[i]? = some s) : (slotBytes W s).length ≤ step := by
  have cs : step = 16788216 := rfl
  cases s with
  | new k a b =>
    have := (N.full _ _ _ _ h).long
    have cm : maxLen = 16777216 := rfl
    show (accBytes (W k) k a b).length ≤ _
    rw [accBytes_length]; simp only [stride]; omega
  | again j => show 8 ≤ step; omega

theorem slots_most (N : Allowed W ns) : ∀ k, k ≤ ns.length → ((ns.take k).flatMap (slotBytes W)).length ≤ k * step
  | 0, _ => by simp
  | k + 1, h => by
    have := slots_most N k (by omega)
    have := slot_most N (List.getElem?_eq_getElem (show k < ns.length by omega))
    have e : (ns.take (k + 1)).flatMap (slotBytes W) = (ns.take k).flatMap (slotBytes W) ++ slotBytes W (ns[k]'(by omega)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (show k < ns.length by omega)]
      simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e, List.length_append, Nat.succ_mul]
    omega

theorem place_next {k : Nat} {s : Passed} (h : ns[k]? = some s) : slotAt W ns (k + 1) = slotAt W ns k + (slotBytes W s).length := by
  unfold slotAt
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]; omega

theorem input_short (N : Allowed W ns) (d : data.length < 2 ^ 20) : (inputBytes W I ns data).length < 2 ^ 31 := by
  have := slots_most N ns.length (Nat.le_refl _)
  rw [List.take_length] at this
  have few : ns.length ≤ 32 := N.few
  have cs : step = 16788216 := rfl
  have := Nat.mul_le_mul_right step few
  simp only [inputBytes, List.length_append, leB_length, dgB_length]; omega

/-- The bytes of the account in place `k`, and what lies about them. -/
theorem input_cut {k : Nat} {s : Passed} (h : ns[k]? = some s) : ∃ a c, inputBytes W I ns data = a ++ (slotBytes W s ++ c) ∧ input + a.length = slotAt W ns k := by
  have e : ns = ns.take k ++ s :: ns.drop (k + 1) := by
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
    conv => lhs; rw [← List.take_append_drop k ns, List.drop_eq_getElem_cons hk, e]
  refine ⟨leB 8 (.ofNat ns.length) ++ (ns.take k).flatMap (slotBytes W), (ns.drop (k + 1)).flatMap (slotBytes W) ++ (leB 8 (.ofNat data.length) ++ (data ++ dgB I)), ?_, ?_⟩
  · have f : ns.flatMap (slotBytes W) = (ns.take k).flatMap (slotBytes W) ++ (slotBytes W s ++ (ns.drop (k + 1)).flatMap (slotBytes W)) := by
      conv => lhs; rw [e]
      rw [List.flatMap_append, List.flatMap_cons]
    unfold inputBytes; rw [f]; simp only [List.append_assoc]
  · simp only [List.length_append, leB_length, slotAt]; omega

theorem flag_word (b : Bool) : (flag b).toUInt64 = if b then 1 else 0 := by cases b <;> rfl

/-- **Each new account is there as it was.** -/
theorem input_shows (N : Allowed W ns) (d : data.length < 2 ^ 20) {k : Nat} {x : Dg} {s w : Bool} (h : ns[k]? = some (.new x s w)) : AsWas (inputOf W I ns data) (slotAt W ns k) (W x) x s w := by
  have short := input_short (I := I) N d
  have F := mem_flat short
  obtain ⟨a, c, e, at_⟩ := input_cut (I := I) (data := data) h
  have fu := N.full _ _ _ _ h
  have cm : maxLen = 16777216 := rfl
  have lg := fu.long
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have a0 : aKey = 8 := rfl
  have gr : growth = 10240 := rfl
  have i0 : input = 17179869184 := rfl
  have lo := fu.low
  have st : 96 + (W x).len + growth ≤ stride (W x).len := by simp only [stride]; omega
  unfold inputOf
  rw [e] at short F ⊢
  rw [← at_]
  -- Any piece of the account's bytes.
  have piece : ∀ (p q r : List UInt8), accBytes (W x) x s w = p ++ (q ++ r) → bytesAt (memWith (a ++ (slotBytes W (.new x s w) ++ c))) (.ofNat (input + a.length + p.length)) q.length = q ∧
      Readable (memWith (a ++ (slotBytes W (.new x s w) ++ c))) (.ofNat (input + a.length + p.length)) q.length := fun p q r eq => by
    have e' : a ++ (slotBytes W (.new x s w) ++ c) = (a ++ p) ++ (q ++ (r ++ c)) := by
      show a ++ (accBytes (W x) x s w ++ c) = _; rw [eq]; simp only [List.append_assoc]
    rw [e'] at short ⊢
    have := mem_part short
    rwa [List.length_append, ← Nat.add_assoc] at this
  have byte1 : ∀ (p r : List UInt8) (b : UInt8), accBytes (W x) x s w = p ++ ([b] ++ r) → (memWith (a ++ (slotBytes W (.new x s w) ++ c))).load .b1 (.ofNat (input + a.length + p.length)) = some b.toUInt64 := fun p r b eq => by
    obtain ⟨h1, h2⟩ := piece p [b] r eq
    rw [load_word F (w := .b1) h2]
    simp only [bytesAt, List.length_singleton, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    rw [show UInt64.ofNat (input + a.length + p.length) + UInt64.ofNat 0 = .ofNat (input + a.length + p.length) by simp] at h1
    simp only [wordOf, h1]
  obtain ⟨k1, -⟩ := piece [0xff, flag s, flag w, (memOf (W x).g).byte (.ofNat ((W x).a + 3)), 0, 0, 0, 0] (dgB x) _ rfl
  obtain ⟨m1, m2⟩ := piece ([0xff, flag s, flag w, (memOf (W x).g).byte (.ofNat ((W x).a + 3)), 0, 0, 0, 0] ++ dgB x) (bytesAt (W x).g (.ofNat ((W x).a + aOwner)) (48 + (W x).len)) (List.replicate (stride (W x).len - 96 - (W x).len) 0 ++ List.replicate 8 0xff) (by simp only [accBytes, List.append_assoc])
  obtain ⟨z1, -⟩ := piece ([0xff, flag s, flag w, (memOf (W x).g).byte (.ofNat ((W x).a + 3)), 0, 0, 0, 0] ++ dgB x ++ bytesAt (W x).g (.ofNat ((W x).a + aOwner)) (48 + (W x).len)) (List.replicate (stride (W x).len - 96 - (W x).len) 0) (List.replicate 8 0xff)
    (by simp only [accBytes, List.append_assoc])
  simp only [List.length_append, List.length_cons, List.length_nil, dgB_length, bytesAt_length', List.length_replicate] at k1 m1 m2 z1
  refine ⟨byte1 [] _ 0xff rfl, (byte1 [0xff] _ (flag s) rfl).trans (congrArg some (flag_word s)), (byte1 [0xff, flag s] _ (flag w) rfl).trans (congrArg some (flag_word w)), ?_, fun o h1 h2 => ?_, fun o h1 h2 => ?_⟩
  · rw [bytes_dg] at k1; exact dgB_inj k1
  · have hi : o - 40 < 48 + (W x).len := by omega
    have := congrArg (fun l : List UInt8 => l[o - 40]?) m1
    simp only [bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at this
    rw [ofNat_add, ofNat_add, show input + a.length + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 32) + (o - 40) = input + a.length + o by omega, show (W x).a + aOwner + (o - 40) = (W x).a + o by omega] at this
    have r := m2 (o - 40) hi
    rw [ofNat_add, show input + a.length + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 32) + (o - 40) = input + a.length + o by omega] at r
    exact ⟨this, r⟩
  · have hi : o - 88 - (W x).len < stride (W x).len - 96 - (W x).len := by omega
    have := congrArg (fun l : List UInt8 => l[o - 88 - (W x).len]?) z1
    simp only [bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_replicate, hi, ite_true, Option.some.injEq] at this
    rwa [ofNat_add, show input + a.length + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 32 + (48 + (W x).len)) + (o - 88 - (W x).len) = input + a.length + o by omega] at this

/-- What is said of a shown account's words. -/
theorem AsWas.word {g : GuestMem} {a : Nat} {x : Acc} {k : Dg} {s w : Bool} (F : Flat g) (h : AsWas g a x k s w) (fu : Full x) {o : Nat} (h1 : aOwner ≤ o) (h2 : o + 8 ≤ aData + x.len) : wd g (a + o) = x.hw o ∧ ∃ y, x.hw o = some y := by
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have r : Readable x.g (.ofNat (x.a + o)) 8 := fun i hi => by
    have := fu.there (o - 40 + i) (by omega)
    rwa [ofNat_add, show x.a + aOwner + (o - 40 + i) = x.a + o + i by omega, ← ofNat_add] at this
  have l : wd g (a + o) = some (wordOf (memOf x.g).byte (.ofNat (x.a + o)) .b8) := by
    refine (load_word F (w := .b8) fun i hi => ?_).trans (congrArg some ?_)
    · rw [ofNat_add, Nat.add_assoc]; exact (h.same (o + i) (by omega) (by simp only [size] at hi; omega)).2
    · have : ∀ i, i < 8 → (memOf g).byte (.ofNat (a + o) + .ofNat i) = (memOf x.g).byte (.ofNat (x.a + o) + .ofNat i) := fun i hi => by
        rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc]; exact (h.same (o + i) (by omega) (by omega)).1
      refine leB_inj ?_
      rw [show wordOf (memOf g).byte (.ofNat (a + o)) .b8 = wAt g (.ofNat (a + o)) from rfl, show wordOf (memOf x.g).byte (.ofNat (x.a + o)) .b8 = wAt x.g (.ofNat (x.a + o)) from rfl, ← bytes_word, ← bytes_word]
      exact List.map_congr_left fun i hi => this i (List.mem_range.1 hi)
  have l' : x.hw o = some (wordOf (memOf x.g).byte (.ofNat (x.a + o)) .b8) := load_word fu.flat r
  exact ⟨l.trans l'.symm, _, l'⟩

theorem AsWas.like {g : GuestMem} {a : Nat} {x : Acc} {k : Dg} {s w : Bool} (F : Flat g) (h : AsWas g a x k s w) (fu : Full x) : x.Like ⟨g, a⟩ ∧ (Acc.mk g a).hw aLamports = x.hw aLamports := by
  have a1 : aOwner = 40 := rfl
  have a5 : aData = 88 := rfl
  have a4 : aLen = 80 := rfl
  have a3 : aLamports = 72 := rfl
  refine ⟨⟨fun j hj => (h.word F fu (by omega) (by omega)).1, (h.word F fu (by omega) (by omega)).1, fun o ho => ?_, fun o ho => (h.same (aData + o) (by omega) (by omega)).1⟩, (h.word F fu (by omega) (by omega)).1⟩
  exact (h.word F fu (o := aData + o) (by omega) (by omega)).1

/-- **The input is laid out**, and holds the data and the program's address where the walk finds them. -/
theorem input_laid (N : Allowed W ns) (d : data.length < 2 ^ 20) : Flat (inputOf W I ns data) ∧ Laid (inputOf W I ns data) ns.length (slotAt W ns) (headOf W ns) (lenOf W ns) (dataOf W ns) data.length ∧
    Whole (inputOf W I ns data) (dataOf W ns) data.length ∧ progOf (inputOf W I ns data) (dataOf W ns) data.length = I ∧ bytesAt (inputOf W I ns data) (.ofNat (dataOf W ns)) data.length = data ∧
      Readable (inputOf W I ns data) (.ofNat (dataOf W ns)) data.length := by
  have short := input_short (I := I) N d
  have F := mem_flat short
  have few : ns.length ≤ 32 := N.few
  have cm : maxLen = 16777216 := rfl
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have a4 : aLen = 80 := rfl
  -- The pieces.
  obtain ⟨n1, n2⟩ := mem_part (a := []) (b := leB 8 (.ofNat ns.length)) (c := ns.flatMap (slotBytes W) ++ (leB 8 (.ofNat data.length) ++ (data ++ dgB I))) short
  have e2 : inputBytes W I ns data = (leB 8 (.ofNat ns.length) ++ ns.flatMap (slotBytes W)) ++ (leB 8 (.ofNat data.length) ++ (data ++ dgB I)) := by simp only [inputBytes, List.append_assoc]
  have e3 : inputBytes W I ns data = (leB 8 (.ofNat ns.length) ++ ns.flatMap (slotBytes W) ++ leB 8 (.ofNat data.length)) ++ (data ++ dgB I) := by simp only [inputBytes, List.append_assoc]
  have e4 : inputBytes W I ns data = (leB 8 (.ofNat ns.length) ++ ns.flatMap (slotBytes W) ++ leB 8 (.ofNat data.length) ++ data) ++ (dgB I ++ []) := by simp only [inputBytes, List.append_assoc, List.append_nil]
  have pl : slotAt W ns ns.length = input + (8 + (ns.flatMap (slotBytes W)).length) := by unfold slotAt; rw [List.take_length]; omega
  obtain ⟨l1, l2⟩ := mem_part (by rw [← e2]; exact short)
  obtain ⟨d1, d2⟩ := mem_part (by rw [← e3]; exact short)
  obtain ⟨p1, p2⟩ := mem_part (by rw [← e4]; exact short)
  rw [← e2] at l1 l2; rw [← e3] at d1 d2; rw [← e4] at p1 p2
  simp only [List.length_append, leB_length, dgB_length, List.length_nil, Nat.add_zero] at n1 n2 l1 l2 d1 d2 p1 p2
  rw [← pl] at l1 l2
  rw [show input + (8 + (ns.flatMap (slotBytes W)).length + 8) = dataOf W ns by unfold dataOf; omega] at d1 d2
  rw [show input + (8 + (ns.flatMap (slotBytes W)).length + 8 + data.length) = dataOf W ns + data.length by unfold dataOf; omega] at p1 p2
  refine ⟨F, ⟨N.few, word_of F n1 n2, by simp [slotAt], fun k hk => ?_, rfl, word_of F l1 l2, by omega⟩, ⟨?_, ?_⟩, ?_, d1, d2⟩
  · -- Each account.
    have hs := List.getElem?_eq_getElem hk
    cases es : ns[k] with
    | new x s w =>
      rw [es] at hs
      have sh := input_shows (I := I) N d hs
      have fu := N.full _ _ _ _ hs
      have head : headOf W ns k = slotAt W ns k := by unfold headOf; rw [hs]
      have len : lenOf W ns k = (W x).len := by unfold lenOf; rw [hs]
      refine .inl ⟨sh.first, head, ?_, by rw [len]; exact fu.long, ?_⟩
      · obtain ⟨e1, y, e2⟩ := sh.word F fu (o := aLen) (by decide) (by have : aData = 88 := rfl; omega)
        rw [len, show (W x).len = ((some y : Option UInt64).getD 0).toNat by unfold Acc.len; rw [e2]]
        exact e1.trans (e2.trans (congrArg some (UInt64.ofNat_toNat).symm))
      · rw [place_next hs, len]; exact congrArg _ (accBytes_length _ _ _ _)
    | again j =>
      rw [es] at hs
      obtain ⟨lt, x, s, w, hj⟩ := N.before _ _ hs
      refine .inr ⟨j, lt, ?_, ?_, ?_, by rw [place_next hs]; rfl⟩
      · obtain ⟨a, c, e, at_⟩ := input_cut (I := I) (data := data) hs
        have e' : inputBytes W I ns data = a ++ ([.ofNat j] ++ ([0, 0, 0, 0, 0, 0, 0] ++ c)) := e
        obtain ⟨b1, b2⟩ := mem_part (by rw [← e']; exact short)
        rw [← e', at_] at b1 b2
        rw [show (inputOf W I ns data).load .b1 (.ofNat (slotAt W ns k)) = _ from load_word F (w := .b1) b2]
        simp only [bytesAt, List.length_singleton, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at b1
        rw [show UInt64.ofNat (slotAt W ns k) + UInt64.ofNat 0 = .ofNat (slotAt W ns k) by simp] at b1
        refine congrArg some ?_
        show ((memOf (memWith (inputBytes W I ns data))).byte _).toUInt64 = _
        rw [b1]
        apply UInt64.toNat_inj.mp
        rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', lit_toNat (by omega)]; omega
      · unfold headOf; rw [hs, hj]
      · unfold lenOf; rw [hs, hj]; simp only [hj]
  · -- The heap.
    refine ⟨_, load_word F (w := .b8) fun i hi => ?_⟩
    simp only [size] at hi
    rw [ofNat_add]
    refine .inr (.inr (.inl ?_))
    rw [lit_toNat (by omega)]
    show _ ∧ _ < _ + (Array.replicate 32768 (0 : UInt8)).size
    rw [Array.size_replicate]; omega
  · refine ⟨_, load_word F (w := .b8) fun i hi => ?_⟩
    have := p2 (24 + i) (by simp only [size] at hi; omega)
    rw [ofNat_add] at this ⊢
    rwa [show dataOf W ns + data.length + 24 + i = dataOf W ns + data.length + (24 + i) by omega]
  · have := p1; rw [bytes_dg] at this; exact dgB_inj this
end

/-! ## The walk leaves one memory -/

section
variable {S : Runtime} {g0 g m m' : GuestMem} {c c' D D' l l' : Nat} {A A' L L' : Nat → Nat}

/-- What two walks over one input leave is the same. -/
theorem walks_same (h : Walks S g0 m) (h' : Walks S g0 m') : Keeps [] m m' := by
  obtain ⟨n, u, t, e, v, k, w⟩ := h
  obtain ⟨n', u', t', e', v', k', w'⟩ := h'
  obtain rfl := Stm.eval_one e e'
  cases v.symm.trans v'
  refine ⟨k'.flat, k'.rd.trans k.rd.symm, k'.wr.trans k.wr.symm, fun a _ => ?_⟩
  by_cases i : In [(tagAt, 8)] a.toNat
  · obtain ⟨x, hx, i1, i2⟩ := i
    cases List.mem_singleton.1 hx
    have t0 : tagAt = 12884903064 := rfl
    simp only at i1 i2
    have b : ∀ {q : GuestMem}, Flat q → (at_ tagAt).val q = some t → (memOf q).byte a = (t >>> .ofNat (8 * (a.toNat - tagAt))).toUInt8 := fun {q} F hq => by
      rw [at_val] at hq
      have := word_byte (memOf q).byte (.ofNat tagAt) (k := a.toNat - tagAt) (by omega)
      rw [show wordOf (memOf q).byte (.ofNat tagAt) .b8 = t from (load_some F hq).2.symm, ofNat_add, show tagAt + (a.toNat - tagAt) = a.toNat by omega, UInt64.ofNat_toNat] at this
      exact this.symm
    rw [b k'.flat w', b k.flat w]
  · rw [k'.byte a i, k.byte a i]

theorem Keeps.all (K : Keeps [] m m') (F : Flat m) (w : MemWidth) (p : UInt64) : m'.load w p = m.load w p := K.load F fun _ h => by cases h

/-- And it is of the same accounts and data. -/
theorem began_same (K : Keeps [] m m') (B : Began g0 m c A L D l) (B' : Began g0 m' c' A' L' D' l') : c' = c ∧ D' = D ∧ l' = l ∧ ∀ i, i < c → A' i = A i := by
  have same : ∀ p, wd m' p = wd m p := fun p => K.all B.flat _ _
  have few := B.walked.few; have few' := B'.walked.few
  have hi := B.walked.high; have hi' := B'.walked.high
  have one : ∀ {p a b : Nat}, a < 2 ^ 64 → b < 2 ^ 64 → wd m p = some (.ofNat a) → wd m' p = some (.ofNat b) → b = a := fun ha hb h h' => by
    have := congrArg UInt64.toNat (Option.some.inj (h'.symm.trans ((same _).trans h)))
    rwa [lit_toNat hb, lit_toNat ha] at this
  obtain rfl := one (by omega) (by omega) B.walked.count B'.walked.count
  obtain rfl := one (by omega) (by omega) B.walked.data B'.walked.data
  obtain rfl := one (by omega) (by omega) B.walked.long B'.walked.long
  refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
  have := B.small hi; have := B'.small hi
  exact one (by omega) (by omega) (B.walked.walk.table i hi) (B'.walked.walk.table i hi)
end

#assert_std_axioms input_shows input_laid walks_same began_same
end SolanaLift.Vault
