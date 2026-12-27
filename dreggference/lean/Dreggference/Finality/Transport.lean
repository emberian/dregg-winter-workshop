-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std
import Dreggference.Tactics

/-!
The SDK's staged Fulu transport, the fill adapter's signed append and
close path, and the read-only page path of a native checkpoint writer that
is removed (revision bcd571a69; see `HeadBytes`).
See spine_vault/origin/adapter/{ethereum.rs,../adapter.rs},
dreggference-fill-adapter/src/lib.rs.

The ledger supplies fresh distinct page accounts, adapter ownership,
authenticated privileges, a fixed head address and writer, and atomic
instructions. The writer trusts no upload signer for finality. The
native verifier must check the assembled bytes and expected execution
block against the retained head. A raw singleton is also permitted.
-/
namespace Dreggference.Finality.Transport

open Dreggference.Tactics (leBytes leBytes_length leBytes_injective)
set_option autoImplicit false

abbrev Bytes := List UInt8
def pages (n : Nat) := (n + 65534) / 65535
def width (n : Nat) := (n + pages n - 1) / pages n
def packets (n : Nat) := (n + 3199) / 3200

def Allowed (n : Nat) : Prop := 92 ≤ n ∧ n ≤ 192 * 1024

/-- Balanced pages avoid the too-short last account produced by a
naive fixed 65535 split. Four pages are possible at the very top. -/
theorem layout (n : Nat) (h : Allowed n) :
    1 ≤ pages n ∧ pages n ≤ 4 ∧ 92 ≤ width n ∧ width n ≤ 65535 ∧
    (pages n - 1) * width n + 92 ≤ n ∧ n ≤ pages n * width n := by
  unfold Allowed at h
  have cases : pages n = 1 ∨ pages n = 2 ∨ pages n = 3 ∨ pages n = 4 := by
    unfold pages; omega
  rcases cases with e|e|e|e <;> simp only [width, e] <;> unfold pages at e <;> omega

def split (w : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | k+1, xs => xs.take w :: split w k (xs.drop w)

theorem split_exact (w m k : Nat) (xs : Bytes) (hm : m ≤ w)
    (hk : 0 < k) (lo : (k-1) * w + m ≤ xs.length) (hi : xs.length ≤ k * w) :
    (split w k xs).flatten = xs ∧ (split w k xs).length = k ∧
    ∀ p ∈ split w k xs, m ≤ p.length ∧ p.length ≤ w := by
  induction k generalizing xs with
  | zero => contradiction
  | succ k ih =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul] at lo hi
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add] at lo hi
      simp [split, List.take_of_length_le hi, lo, hi]
    | succ k =>
      rw [Nat.succ_mul] at lo hi
      have cut : w ≤ xs.length := by omega
      obtain ⟨flat, len, all⟩ := ih (xs.drop w) (by omega)
        (by rw [List.length_drop, Nat.add_sub_cancel]; omega)
        (by rw [List.length_drop, Nat.succ_mul]; omega)
      simp only [split, List.flatten_cons, List.length_cons, List.mem_cons] at *
      refine ⟨by rw [flat, List.take_append_drop], by omega, ?_⟩
      intro p hp
      rcases hp with rfl|hp
      · simp [List.length_take, Nat.min_eq_left cut, hm]
      · exact all _ hp

def parts (xs : Bytes) := split (width xs.length) (pages xs.length) xs
def chunks (xs : Bytes) := split 3200 (packets xs.length) xs

theorem parts_exact (xs : Bytes) (ok : Allowed xs.length) :
    (parts xs).flatten = xs ∧ (parts xs).length = pages xs.length ∧
    ∀ p ∈ parts xs, 92 ≤ p.length ∧ p.length ≤ 65535 := by
  obtain ⟨n, _, w, bound, lo, hi⟩ := layout _ ok
  obtain ⟨a,b,c⟩ := split_exact _ _ _ xs w n lo hi
  exact ⟨a,b,fun p hp => ⟨(c p hp).1, Nat.le_trans (c p hp).2 bound⟩⟩

theorem chunks_exact (xs : Bytes) (pos : 0 < xs.length) :
    (chunks xs).flatten = xs ∧ (chunks xs).length = packets xs.length ∧
    ∀ p ∈ chunks xs, 1 ≤ p.length ∧ p.length ≤ 3200 := by
  apply split_exact
  · omega
  all_goals unfold packets; omega

-- The zero-filled, unsigned suffix is not part of the committed prefix.
def tag : Bytes := [68,82,71,88,85,80,48,49] -- DRGXUP01

def frame (cursor : Nat) (body : Bytes) : Bytes := tag ++ leBytes cursor 4 ++ body

def account (cap : Nat) (written : Bytes) : Bytes :=
  if written.isEmpty then List.replicate (12+cap) 0 else
  frame written.length (written ++ List.replicate (cap-written.length) 0)

structure Packet where
  offset : Bytes
  data : Bytes

def send (atByte : Nat) : List Bytes → List Packet
  | [] => []
  | p::ps => ⟨leBytes atByte 4,p⟩ :: send (atByte+p.length) ps

def append (cap : Nat) (written : Bytes) (p : Packet) : Option Bytes :=
  if 104 ≤ cap+12 ∧ cap+12 ≤ 65547 ∧ p.data ≠ [] ∧
      p.offset = leBytes written.length 4 ∧ written.length+p.data.length ≤ cap
  then some (written ++ p.data)
  else none

def upload (cap : Nat) (written : Bytes) : List Packet → Option Bytes
  | [] => some written
  | p::ps => (append cap written p).bind fun next => upload cap next ps

/-- Any successful append with a canonical u32 offset advances exactly
from the old cursor. A gap or duplicate cannot silently overwrite data. -/
theorem append_exact {cap start : Nat} {written data final : Bytes}
    (small : start < 256^4)
    (ok : append cap written ⟨leBytes start 4, data⟩ = some final) :
    start = written.length ∧ 0 < data.length ∧ final = written ++ data ∧
    final.length = start + data.length ∧ final.length ≤ cap := by
  unfold append at ok
  split at ok
  · rename_i h
    simp only [Option.some.injEq] at ok
    obtain ⟨_,limit,nz,offset,room⟩ := h
    have eq := leBytes_injective small (show written.length < 256^4 by omega) offset
    subst final start
    exact ⟨rfl,List.length_pos_iff.mpr nz,rfl,List.length_append,by rw [List.length_append]; omega⟩
  · contradiction

theorem upload_resume (cap : Nat) (written : Bytes) (a b : List Packet) :
    upload cap written (a ++ b) = (upload cap written a).bind fun mid => upload cap mid b := by
  induction a generalizing written with
  | nil => rfl
  | cons x xs ih => simp [upload, ih, Option.bind_assoc]

theorem upload_exact {cap : Nat} (size : 92 ≤ cap ∧ cap ≤ 65535)
    (written : Bytes) (xs : List Bytes)
    (nonempty : ∀ x ∈ xs, 0 < x.length)
    (room : written.length + xs.flatten.length ≤ cap) :
    upload cap written (send written.length xs) = some (written ++ xs.flatten) := by
  induction xs generalizing written with
  | nil => simp [upload,send]
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append] at room
    have nz := List.length_pos_iff.mp (nonempty x (by simp))
    have step : append cap written ⟨leBytes written.length 4,x⟩ = some (written ++ x) := by
      simp [append,nz]; omega
    rw [send, upload, step, Option.bind_some]
    simpa [List.flatten_cons] using ih (written ++ x) (fun y hy => nonempty y (by simp [hy]))
      (by rw [List.length_append]; omega)

def stage (xs : Bytes) : Option Bytes :=
  (upload xs.length [] (send 0 (chunks xs))).map (account xs.length)

theorem stage_exact (xs : Bytes) (size : 92 ≤ xs.length ∧ xs.length ≤ 65535) :
    stage xs = some (frame xs.length xs) := by
  obtain ⟨flat,_,all⟩ := chunks_exact xs (by omega)
  have ok := upload_exact size [] (chunks xs) (fun p hp => (all p hp).1) (by simp [flat])
  have nz := List.length_pos_iff.mp (show 0 < xs.length by omega)
  simp [flat] at ok
  simp [stage,ok,account,nz]

def readPage (raw : Bytes) : Option Bytes :=
  let data := raw.drop 12
  if raw.take 12 = tag ++ leBytes data.length 4 ∧
      0 < data.length ∧ data.length ≤ 65535 then some data else none

theorem read_frame (xs : Bytes) (n : Nat) (hn : n < 256^4)
    (size : 0 < xs.length ∧ xs.length ≤ 65535) :
    readPage (frame n xs) = some xs ↔ n = xs.length := by
  have len : (tag ++ leBytes n 4).length = 12 := by simp [tag,leBytes_length]
  have drop : (frame n xs).drop 12 = xs := by
    unfold frame; rw [← len, List.drop_left]
  have take : (frame n xs).take 12 = tag ++ leBytes n 4 := by
    unfold frame; rw [← len, List.take_left]
  simp [readPage,drop,take,size.1,size.2]
  exact ⟨leBytes_injective hn (by omega),fun e => by rw [e]⟩

theorem partial_invisible (cap : Nat) (xs : Bytes)
    (bound : cap ≤ 65535) (incomplete : xs.length < cap) (someBytes : 0 < xs.length) :
    readPage (account cap xs) = none := by
  let padded := xs ++ List.replicate (cap - xs.length) (0 : UInt8)
  have plen : padded.length = cap := by simp [padded]; omega
  have encoded : account cap xs = frame xs.length padded := by
    simp [account, List.length_pos_iff.mp someBytes, padded]
  rw [encoded]
  have h := (read_frame padded xs.length (by omega) (by omega)).mp
  have len : (tag ++ leBytes xs.length 4).length = 12 := by simp [tag,leBytes_length]
  have drop : (frame xs.length padded).drop 12 = padded := by
    unfold frame; rw [← len, List.drop_left]
  unfold readPage at *
  simp only [drop] at *
  split <;> simp_all <;> omega

def assemble : List Bytes → Option Bytes
  | [] => some []
  | raw::rest => (readPage raw).bind fun body =>
    (assemble rest).bind fun tail => some (body ++ tail)

def staged (raw : List Bytes) : Option Bytes :=
  if 1 ≤ raw.length ∧ raw.length ≤ 4 then
    (assemble raw).bind fun data => if data.length ≤ 192*1024 then some data else none
  else none

/-- The native writer has a raw singleton mode. This transport returns
only input to verification. Success alone cannot write a checkpoint. -/
def receive (raw : List Bytes) (allReadonly : Bool) : Option Bytes :=
  if !allReadonly then none else
  match raw with
  | [one] => if one.take 8 ≠ tag then some one else staged raw
  | _ => staged raw

def framed (xs : List Bytes) := xs.map fun x => frame x.length x

theorem stage_all (xs : List Bytes)
    (valid : ∀ x ∈ xs, 92 ≤ x.length ∧ x.length ≤ 65535) :
    xs.mapM stage = some (framed xs) ∧ assemble (framed xs) = some xs.flatten := by
  induction xs with
  | nil => simp [framed, assemble]
  | cons x xs ih =>
    have size := valid x (by simp)
    obtain ⟨tail,readTail⟩ := ih (fun y hy => valid y (by simp [hy]))
    have read := (read_frame x x.length (by omega) (by omega)).mpr rfl
    unfold framed at *
    simp [List.mapM_cons, stage_exact x size, tail, assemble, read, readTail]

theorem receive_staged (xs : List Bytes) :
    receive (framed xs) true = staged (framed xs) := by
  match xs with
  | [] => rfl
  | [x] =>
    have head : (frame x.length x).take 8 = tag := by
      change (tag ++ leBytes x.length 4 ++ x).take tag.length = tag
      rw [List.append_assoc, List.take_left]
    simp [framed,receive,head]
  | _::_::_ => rfl

/-- This is about the SDK's own ordered pages. Reordering or replacing
them changes verifier input and must be checked by the underlying verifier. -/
theorem sdk_exact (xs : Bytes) (ok : Allowed xs.length) :
    ((parts xs).mapM stage).bind (fun raw => receive raw true) = some xs := by
  obtain ⟨flat,count,bounds⟩ := parts_exact xs ok
  obtain ⟨sent,read⟩ := stage_all _ bounds
  obtain ⟨pos,limit,_⟩ := layout _ ok
  have len : (framed (parts xs)).length = pages xs.length := by simp [framed,count]
  rw [sent, Option.bind_some, receive_staged]
  have budget := ok.2
  simp [staged,len,pos,limit,read,flat,budget]

/-- Even when a third party supplies the account data, every staged
component is a canonical complete frame. Only the writer's size rule
applies to this direction, not the SDK's larger minimum creation size. -/
theorem assembly_sound {raw : List Bytes} {data : Bytes}
    (ok : assemble raw = some data) :
    ∃ ps, raw = framed ps ∧ data = ps.flatten ∧
      ∀ p ∈ ps, 0 < p.length ∧ p.length ≤ 65535 := by
  induction raw generalizing data with
  | nil =>
    simp [assemble] at ok
    exact ⟨[],rfl,ok,by simp⟩
  | cons x xs ih =>
    simp only [assemble,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨p,hp,tail,ht,rfl⟩ := ok
    obtain ⟨ps,hps,rfl,sizes⟩ := ih ht
    unfold readPage at hp
    simp only at hp
    split at hp
    · rename_i h
      obtain ⟨head,bounds⟩ := h
      cases Option.some.inj hp
      refine ⟨x.drop 12 :: ps,?_,rfl,?_⟩
      · rw [hps,framed,framed,List.map_cons]
        have eq := List.take_append_drop 12 x
        rw [head] at eq
        exact congrArg (fun y => y :: ps.map (fun z => frame z.length z)) eq.symm
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|mem
        · exact bounds
        · exact sizes y mem
    · contradiction

theorem staged_sound {raw : List Bytes} {data : Bytes} (ok : staged raw = some data) :
    1 ≤ raw.length ∧ raw.length ≤ 4 ∧ data.length ≤ 192*1024 ∧
    ∃ ps, raw = framed ps ∧ data = ps.flatten ∧
      ∀ p ∈ ps, 0 < p.length ∧ p.length ≤ 65535 := by
  by_cases n : 1 ≤ raw.length ∧ raw.length ≤ 4
  · cases eq : assemble raw with
    | none => simp [staged,n,eq] at ok
    | some b =>
      by_cases bound : b.length ≤ 192*1024
      · simp [staged,n,eq,bound] at ok
        subst data
        exact ⟨n.1,n.2,bound,assembly_sound eq⟩
      · simp [staged,n,eq,bound] at ok
  · simp [staged,n] at ok

/-- Closing needs a signed writable adapter-owned account, its tag,
a distinct writable recipient and enough headroom. In particular
the pointer to a successful publication is not needed for cleanup. -/
def close (authority : Bool) (raw : Bytes) (rent recipient : Nat) : Option (Nat × Nat) :=
  if authority ∧ 104 ≤ raw.length ∧ raw.take 8 = tag ∧ recipient + rent < 2^64 then
    some (0,recipient+rent)
  else none

theorem close_nonempty {xs : Bytes} {cap rent recipient : Nat}
    (stagedBytes : 0 < xs.length ∧ xs.length ≤ cap)
    (alloc : 92 ≤ cap) (fits : recipient + rent < 2^64) :
    close true (account cap xs) rent recipient = some (0,recipient+rent) := by
  have nz := List.length_pos_iff.mp stagedBytes.1
  have len : (account cap xs).length = 12 + cap := by
    simp [account,nz,frame,tag,leBytes_length]; omega
  have head : (account cap xs).take 8 = tag := by
    simp only [account, List.isEmpty_iff, nz, ↓reduceIte,frame,List.append_assoc]
    change List.take tag.length (tag ++ _) = tag
    exact List.take_left
  simp [close,len,head,fits,show 104 ≤ 12+cap by omega]

/-- In the SDK path the close recipient is also the payer. Each item
is the remaining balance of a distinct, closable stage. The fee for
each close has to be paid *before* that balance returns. The outer
caller guarantees the total fits u64 and supplies the stage signers. -/
def reclaim (fee cash : Nat) : List Nat → Option Nat
  | [] => some cash
  | r::rs => if 2*fee ≤ cash then reclaim fee (cash-2*fee+r) rs else none

theorem reclaim_conserves {fee cash final : Nat} {rs : List Nat}
    (ok : reclaim fee cash rs = some final) :
    final + 2*rs.length*fee = cash + rs.sum := by
  induction rs generalizing cash with
  | nil => simp [reclaim] at ok; subst final; simp
  | cons r rs ih =>
    rw [reclaim] at ok
    split at ok
    · have e := ih ok
      rw [List.length_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega
    · contradiction

theorem reclaim_liquid (fee cash : Nat) (rs : List Nat)
    (refund : ∀ r ∈ rs, 2*fee ≤ r) (float : 2*fee ≤ cash) :
    ∃ final, reclaim fee cash rs = some final := by
  induction rs generalizing cash with
  | nil => exact ⟨cash,rfl⟩
  | cons r rs ih =>
    rw [reclaim,ite_eq_left float]
    have := refund r (by simp)
    exact ih _ (fun x hx => refund x (by simp [hx])) (by omega)

def beforeClose (fee uploads : Nat) (rs : List Nat) :=
  rs.sum + (2*uploads+1)*fee

def cycle (fee uploads cash : Nat) (rs : List Nat) : Option Nat :=
  let debit := beforeClose fee uploads rs
  if debit ≤ cash then reclaim fee (cash-debit) rs else none

/-- Exact liquid capital needed for one attempt with all uploads,
one publication transaction (including a charged refusal), and one
close per page. Each reclaimed balance covers another close. -/
theorem cycle_feasible (fee uploads cash : Nat) (rs : List Nat)
    (nonempty : rs ≠ []) (refund : ∀ r ∈ rs, 2*fee ≤ r) :
    (∃ final, cycle fee uploads cash rs = some final) ↔
    beforeClose fee uploads rs + 2*fee ≤ cash := by
  unfold cycle
  simp only
  split
  · rename_i h
    constructor
    · rintro ⟨final,ok⟩
      cases rs with
      | nil => contradiction
      | cons r rs => rw [reclaim] at ok; split at ok <;> first | contradiction | omega
    · intro bound
      exact reclaim_liquid _ _ rs refund (by omega)
  · simp; omega

theorem cycle_cost {fee uploads cash final : Nat} {rs : List Nat}
    (ok : cycle fee uploads cash rs = some final) :
    final + (2*uploads+1+2*rs.length)*fee = cash := by
  unfold cycle at ok
  simp only at ok
  split at ok
  · rename_i h
    have e := reclaim_conserves ok
    unfold beforeClose at h e
    rw [Nat.add_mul]
    omega
  · contradiction

/-- The local LiteSVM tariff charges for 128 account overhead bytes
and the adapter's 12-byte prefix in addition to each payload. -/
def deposit (n : Nat) := (n + 12 + 128) * 5080

theorem locked_sum (ps : List Bytes) :
    (ps.map (fun x => deposit x.length)).sum =
    (ps.flatten.length + ps.length * 140) * 5080 := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatten_cons,List.length_append,List.length_cons]
    unfold deposit
    omega

theorem sdk_peak (xs : Bytes) (ok : Allowed xs.length) :
    ((parts xs).map (fun x => deposit x.length)).sum =
    (xs.length + pages xs.length * 140) * 5080 := by
  obtain ⟨flat,count,_⟩ := parts_exact xs ok
  rw [locked_sum,flat,count]

def pageSizes (n : Nat) :=
  List.replicate (pages n - 1) (width n) ++ [n - (pages n - 1) * width n]

theorem split_sizes (xs : Bytes) (w k : Nat)
    (lo : k*w ≤ xs.length) (hi : xs.length ≤ (k+1)*w) :
    (split w (k+1) xs).map List.length =
      List.replicate k w ++ [xs.length - k*w] := by
  induction k generalizing xs with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at hi
    simp [split,List.length_take,Nat.min_eq_right hi]
  | succ k ih =>
    rw [Nat.succ_mul] at lo hi
    rw [split,List.map_cons,List.length_take,Nat.min_eq_left (show w ≤ xs.length by omega),
      ih (xs.drop w) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
      List.replicate_succ,List.cons_append,List.length_drop,Nat.succ_mul]
    congr 3
    omega

theorem sdk_sizes (xs : Bytes) (ok : Allowed xs.length) :
    (parts xs).map List.length = pageSizes xs.length := by
  obtain ⟨pos,_,_,_,lo,hi⟩ := layout _ ok
  have succ : pages xs.length - 1 + 1 = pages xs.length := by omega
  unfold pageSizes parts
  have eq := split_sizes xs (width xs.length) (pages xs.length-1) (by omega) (by rw [succ]; exact hi)
  rw [succ] at eq
  exact eq

def quote (n : Nat) :=
  let sizes := pageSizes n
  let uploads := (sizes.map packets).sum
  let deposits := sizes.map deposit
  let signatures := 2*uploads+1+2*sizes.length
  (uploads, uploads+1+sizes.length, signatures, deposits.sum, signatures*5000,
   beforeClose 5000 uploads deposits + 10000)

theorem send_count (off : Nat) (ps : List Bytes) :
    (send off ps).length = ps.length := by
  induction ps generalizing off with
  | nil => rfl
  | cons x xs ih => simp [send, ih]

theorem sdk_packets (xs : Bytes) (ok : Allowed xs.length) :
    (parts xs).map (fun p => (send 0 (chunks p)).length) =
      (pageSizes xs.length).map packets := by
  rw [← sdk_sizes xs ok,List.map_map]
  apply List.map_congr_left
  intro p member
  obtain ⟨small,_⟩ := (parts_exact xs ok).2.2 p member
  exact (send_count 0 _).trans (chunks_exact p (by omega)).2.1

/-- Cost of the actual SDK lists, including every signature of the first
packet (combined create and append), continuation, write and close. -/
theorem quote_exact (xs : Bytes) (ok : Allowed xs.length) :
    let u := ((parts xs).map (fun p => (send 0 (chunks p)).length)).sum
    let rents := (parts xs).map (fun p => deposit p.length)
    let sigs := 2*u + 1 + 2*rents.length
    quote xs.length =
      (u, u + 1 + rents.length, sigs, rents.sum, sigs * 5000,
       beforeClose 5000 u rents + 10000) := by
  simp only [quote,sdk_packets xs ok,← sdk_sizes xs ok,List.map_map,List.length_map]
  rfl

/-- If the payer can meet this bound the account book can be cleared,
and every completed path has paid exactly the quoted fees. -/
theorem sdk_funded (xs : Bytes) (ok : Allowed xs.length) (cash : Nat) :
    let u := ((parts xs).map (fun p => (send 0 (chunks p)).length)).sum
    let rents := (parts xs).map (fun p => deposit p.length)
    (∃ final, cycle 5000 u cash rents = some final ∧
        final + (2*u + 1 + 2*rents.length)*5000 = cash) ↔
    beforeClose 5000 u rents + 10000 ≤ cash := by
  intro u rents
  have nonempty : rents ≠ [] := by
    apply List.length_pos_iff.mp
    simp only [rents,List.length_map,(parts_exact xs ok).2.1]
    exact (layout _ ok).1
  have cover : ∀ r ∈ rents, 2 * 5000 ≤ r := by
    intro r member
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp member
    unfold deposit
    omega
  rw [← cycle_feasible 5000 u cash rents nonempty cover]
  constructor
  · rintro ⟨final,paid,_⟩; exact ⟨final,paid⟩
  · rintro ⟨final,paid⟩; exact ⟨final,paid,cycle_cost paid⟩

/-- Any uploaded nonempty strict prefix can be reclaimed but cannot
use either writer mode, including the singleton raw shortcut. -/
theorem abortable (xs : Bytes) (cap rent payer : Nat)
    (partialSize : 0 < xs.length ∧ xs.length < cap)
    (capacity : 92 ≤ cap ∧ cap ≤ 65535) (fits : payer + rent < 2^64) :
    close true (account cap xs) rent payer = some (0,payer+rent) ∧
    receive [account cap xs] true = none := by
  have head : (account cap xs).take 8 = tag := by
    simp only [account, List.isEmpty_iff,List.length_pos_iff.mp partialSize.1,
      ↓reduceIte,frame,List.append_assoc]
    change List.take tag.length (tag ++ _) = tag
    exact List.take_left
  refine ⟨close_nonempty (by omega) capacity.1 fits, ?_⟩
  simp [receive,head,staged,assemble,partial_invisible cap xs capacity.2 partialSize.2 partialSize.1]

/-- No privilege to advance a trusted head is introduced by successful
staging. The caller still has to present the exact expected block to
the same checked writer; an unsuccessful verification stays unsuccessful. -/
theorem writer_composition {α : Type} (verify : Bytes → Option α)
    (xs : Bytes) (ok : Allowed xs.length) :
    (((parts xs).mapM stage).bind (fun raw => receive raw true)).bind verify = verify xs := by
  rw [sdk_exact xs ok]
  rfl

/-- The adapter bounds the allocated account, including its twelve header bytes.
A successful append therefore admits this page as a standalone SDK payload. -/
theorem append_allowed {cap : Nat} {written after : Bytes} {p : Packet}
    (h : append cap written p = some after) : Allowed cap := by
  unfold append at h
  split at h
  · unfold Allowed
    omega
  · cases h

theorem completed_page_exact {cap : Nat} {written after : Bytes} {p : Packet}
    (h : append cap written p = some after) (full : after.length = cap) :
    ((parts after).mapM stage).bind (fun raw => receive raw true) = some after :=
  sdk_exact after (by rw [full]; exact append_allowed h)

/-- The reader accepts smaller frames than the SDK creates. When the first
page has also passed the account close check, its allocation supplies the
missing lower bound. The reader limits the whole payload across all pages. -/
theorem staged_closed_allowed {first data : Bytes} {rest : List Bytes} {auth : Bool}
    {rent recipient : Nat} {result : Nat × Nat} (read : staged (first :: rest) = some data)
    (closed : close auth first rent recipient = some result) : Allowed data.length := by
  obtain ⟨_, _, upper, ps, frames, flat, _⟩ := staged_sound read
  refine ⟨?_, upper⟩
  have len : 104 ≤ first.length := by
    unfold close at closed
    split at closed
    · rename_i passed; exact passed.2.1
    · cases closed
  cases ps with
  | nil => cases frames
  | cons x xs =>
    simp only [framed, List.map_cons, List.cons.injEq] at frames
    have eq : first = frame x.length x := frames.1
    rw [eq] at len
    simp only [frame, List.length_append, leBytes_length, show tag.length = 8 by rfl] at len
    rw [flat, List.flatten_cons, List.length_append]
    omega

theorem restage_closed_payload {α : Type} (verify : Bytes → Option α)
    {first data : Bytes} {rest : List Bytes} {auth : Bool} {rent recipient : Nat} {result : Nat × Nat}
    (read : staged (first :: rest) = some data) (closed : close auth first rent recipient = some result) :
    (((parts data).mapM stage).bind (fun raw => receive raw true)).bind verify = verify data :=
  writer_composition verify data (staged_closed_allowed read closed)

theorem mainnet_cost :
    pageSizes 137354 = [45785,45785,45784] ∧
    quote 137354 = (45,49,97,699891920,485000,700356920) := by decide

theorem private_cost :
    quote 59197 = (19,21,41,301431960,205000,301636960) := by decide

/-- Replay actual bytes without requiring a second copy of the Ethereum
proof verifier. Check the real sizes, counts and prefix reassembly. -/
def auditCapture (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  if bytes.size != 137354 then throw (IO.userError "expected 137354-byte Fulu capture")
  let xs := bytes.data.toList
  let ps := parts xs
  let some raw := ps.mapM stage | throw (IO.userError "staging")
  if receive raw true != some xs then throw (IO.userError "reassembly")
  let uploads := (ps.map fun p => (send 0 (chunks p)).length).sum
  let rents := ps.map fun p => deposit p.length
  let minimum := beforeClose 5000 uploads rents + 10000
  if cycle 5000 uploads minimum rents != some (minimum-485000) ||
      cycle 5000 uploads (minimum-1) rents != none ||
      uploads != 45 || rents.sum != 699891920 then
    throw (IO.userError "unexpected tariff")
  IO.println s!"Ethereum stage {bytes.size} bytes, pages {ps.map List.length}, uploads {uploads}, peak rent {rents.sum}, required {minimum}, fees 485000"

end Dreggference.Finality.Transport
