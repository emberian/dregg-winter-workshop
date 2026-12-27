-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Precompile
import Dreggference.Evm.Sha256Agrees
import Dreggference.Evm.Erc8551Pack
import Solana.AlpenglowRun

/-!
# Opening an Alpenglow block's BlockId in a contract

`Solana.AlpenglowBlock.opens` as statements of `Wp`, every hash a static call of `0x02`. The call data holds the
three-and-more roots of the FEC sets and the levels of the BlockId's tree above them, 20 bytes a node, and five data
shreds. `packet_wp`: the statements for one shred go on only when `AlpenglowBlock.packet` reads that shred.
`tree_wp`: the two loops over the levels go on only when the tree's root over the first level is the BlockId.
`fields_wp`: the footer and the final tick are read as `AlpenglowBlock.fields` reads them. `open_wp` puts them together:
going on, there is a witness `w` with `opens slot version block w = some o`, and `v 16` holds `o.bank`.

A caller may give any offsets: what is read is a range of the call data, whichever it is.
-/

namespace Dreggference.Evm.AlpenglowOpening
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.Erc8551.Verifier (swapE swap8_ev toNat_pad)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Solana.AlpenglowBlock (Packet Witness Opening nodePrefix leafPrefix tr pair foldPath leafPreimage packet capacity upLevel upRoot
  link linkPreimage leaves fields opens le16At byteAt leNat maxFecSets nodePrefix_length leafPrefix_length sha256_length pair_length upLevel_length)
open PanZk.Solana (leBytes leBytes_length)
open Dsig.Sha256 (sha256)
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {L : List Nat}

/-! ## Numbers and ranges -/

theorem num_lt {b : Bytes} {n : Nat} (h : b.length = n) : Bytes.toNat b < 256 ^ n := by
  have := Bytes.toNat_lt b; rwa [h] at this

/-- The number of the `n ≤ 32` bytes of call data at `o`. -/
def cdN (o : Exp) (n : Nat) : Exp := shr (.cd o) (8 * (32 - n))

theorem cdN_ev {e : Exp} {σ : St} {o n : Nat} (h : e.ev ctx σ = o) (hn : n ≤ 32) :
    (cdN e n).ev ctx σ = Bytes.toNat (cdRange ctx o n) := by
  rw [cdN, ev_shr _ _ (by omega), ev_cd, h]
  have e1 : cdRange ctx o 32 = cdRange ctx o n ++ cdRange ctx (o + n) (32 - n) := by
    rw [← cdRange_split]; congr 1; omega
  have lt := num_lt (cdRange_length (ctx := ctx) (o + n) (32 - n))
  rw [e1, toNat_append, cdRange_length, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lt, Nat.zero_add]

/-- `v i + k`. -/
def at' (i : Fin 48) (k : Nat) : Exp := v i + .lit k

theorem at'_ev {σ : St} {i : Fin 48} {o k : Nat} (h : σ.v i = o) (ho : o < 2 ^ 65) (hk : k < 2 ^ 64) : (at' i k).ev ctx σ = o + k := by
  show (σ.v i + k % 2 ^ 256) % 2 ^ 256 = _
  rw [h]; omega

theorem sub_range {o n a b : Nat} (h : a + b ≤ n) : ((cdRange ctx o n).drop a).take b = cdRange ctx (o + a) b := by
  obtain ⟨c, rfl⟩ : ∃ c, n = a + (b + c) := ⟨n - a - b, by omega⟩
  rw [cdRange_split, List.drop_left' (cdRange_length _ _), cdRange_split, List.take_left' (cdRange_length _ _)]

theorem take_range {o n b : Nat} (h : b ≤ n) : (cdRange ctx o n).take b = cdRange ctx o b := by
  have := sub_range (ctx := ctx) (o := o) (n := n) (a := 0) (b := b) (by omega)
  rwa [List.drop_zero] at this

theorem drop_range {o n a : Nat} (h : a ≤ n) : (cdRange ctx o n).drop a = cdRange ctx (o + a) (n - a) := by
  have := sub_range (ctx := ctx) (o := o) (n := n) (a := a) (b := n - a) (by omega)
  rwa [List.take_of_length_le (by rw [List.length_drop, cdRange_length])] at this

/-- A constant of at most 32 bytes. -/
def const (b : List UInt8) : Piece := .words b.length (.ofList [.lit (Bytes.toNat (b ++ List.replicate (32 - b.length) 0))])

theorem const_ev {b : List UInt8} (h : b.length ≤ 32) (σ : St) : (const b).ev ctx σ = b := by
  have hl : (b ++ List.replicate (32 - b.length) 0).length = 32 := by simp; omega
  show (word (Bytes.toNat _ % 2 ^ 256) ++ []).take b.length = b
  rw [Nat.mod_eq_of_lt (num_lt hl), List.append_nil, word_toNat hl, List.take_left]

/-- The first `n` bytes of the word in `v r`. -/
def head (n : Nat) (r : Fin 48) : Piece := .words n (.ofList [v r])

theorem head_ev {σ : St} {r : Fin 48} {b : Bytes} (n : Nat) (hb : b.length = 32) (h : σ.v r = Bytes.toNat b) :
    (head n r).ev ctx σ = b.take n := by
  show (word (σ.v r) ++ []).take n = _
  rw [List.append_nil, h, word_toNat hb]

/-- A number as its `n ≤ 32` big-endian bytes. -/
def numP (n : Nat) (e : Exp) : Piece := .words n (.ofList [shl e (8 * (32 - n))])

theorem numP_ev {σ : St} {e : Exp} {b : Bytes} {n : Nat} (hb : b.length = n) (hn : n ≤ 32) (h : e.ev ctx σ = Bytes.toNat b) :
    (numP n e).ev ctx σ = b := by
  have hl : (b ++ List.replicate (32 - n) 0).length = 32 := by simp [hb]; omega
  show (word ((shl e (8 * (32 - n))).ev ctx σ) ++ []).take n = b
  rw [ev_shl _ _ (by omega), h, List.append_nil]
  have e1 : Bytes.toNat b * 2 ^ (8 * (32 - n)) = Bytes.toNat (b ++ List.replicate (32 - n) 0) := by
    rw [toNat_pad, Nat.pow_mul]
  rw [e1, Nat.mod_eq_of_lt (num_lt hl), word_toNat hl, List.take_left' hb]

theorem data_ev {σ : St} {e : Exp} {o : Nat} (n : Nat) (h : e.ev ctx σ = o) : (Piece.data n e).ev ctx σ = cdRange ctx o n := by
  rw [Piece.ev, h]

theorem raw_cons (σ : St) (p : Piece) (ps : List Piece) : rawInput ctx σ (p :: ps) = p.ev ctx σ ++ rawInput ctx σ ps := rfl
theorem raw_nil (σ : St) : rawInput ctx σ [] = [] := rfl

/-- The hash of bytes as a word. -/
def shaN (b : Bytes) : Nat := Bytes.toNat (sha256 b)

/-! ## One statement at a time

`wp` of a statement is by definition what these say. Stating each step keeps a goal in the form `wp ctx Z True c Q σ`, so that nothing has to
unfold a whole statement to compare two goals. -/

theorem wp_seq {a d : Cmd} {Q : St → Prop} {σ : St} (h : wp ctx Z True a (wp ctx Z True d Q) σ) : wp ctx Z True (.seq a d) Q σ := h
theorem wp_skip {Q : St → Prop} {σ : St} (h : Q σ) : wp ctx Z True .skip Q σ := h
theorem wp_ite {c : Exp} {a b : Cmd} {Q : St → Prop} {σ : St} (h1 : c.ev ctx σ ≠ 0 → wp ctx Z True a Q σ) (h2 : c.ev ctx σ = 0 → wp ctx Z True b Q σ) :
    wp ctx Z True (.ite c a b) Q σ := ⟨h1, h2⟩
theorem wp_need {c : Exp} {sel : Nat} {a : Args} {Q : St → Prop} {σ : St} (h : c.ev ctx σ ≠ 0 → Q σ) : wp ctx Z True (.require c sel a) Q σ :=
  ⟨h, fun _ => trivial⟩
theorem wp_put {i : Fin 48} {e : Exp} {Q : St → Prop} {σ : St} {x : Nat} (hx : e.ev ctx σ = x) (h : Q (σ.set i x)) : wp ctx Z True (.set i e) Q σ := by
  subst hx; exact h
theorem wp_loop {c : Exp} {b : Cmd} {Q : St → Prop} {σ : St} (I : St → Prop) (h0 : I σ) (hb : ∀ τ, I τ → c.ev ctx τ ≠ 0 → wp ctx Z True b I τ)
    (hq : ∀ τ, I τ → c.ev ctx τ = 0 → Q τ) : wp ctx Z True (.loop c b) Q σ := ⟨I, h0, hb, hq⟩
theorem wp_stop {Q : St → Prop} {σ : St} (h : Z [] σ.w) : wp ctx Z True .stop Q σ := h
theorem wp_ret {a : Args} {Q : St → Prop} {σ : St} (h : Z (a.ev ctx σ) σ.w) : wp ctx Z True (.ret a) Q σ := h

/-- A hash by `0x02`, as the last statement. -/
theorem sha_last {ps : List Piece} {i : Fin 48} {Q : St → Prop} {σ : St} {err : Nat} (n : Natives ctx L σ.w) (h2 : 2 ∈ L)
    {b : Bytes} (hb : rawInput ctx σ ps = b) (hl : b.length < 2 ^ 256) (h : Q (σ.set i (shaN b))) :
    wp ctx Z True (.raw 2 ps [i] err) Q σ := by
  refine ⟨trivial, fun w' outs hl' ran => ?_⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl'
  rw [hb] at ran
  obtain ⟨rfl, rfl⟩ := ran.sha256 n h2 hl
  rw [sha256_agrees]
  exact h

/-- A hash by `0x02`, and then the rest. -/
theorem sha_wp {ps : List Piece} {i : Fin 48} {d : Cmd} {Q : St → Prop} {σ : St} {err : Nat} (n : Natives ctx L σ.w) (h2 : 2 ∈ L)
    {b : Bytes} (hb : rawInput ctx σ ps = b) (hl : b.length < 2 ^ 256) (h : wp ctx Z True d Q (σ.set i (shaN b))) :
    wp ctx Z True (.seq (.raw 2 ps [i] err) d) Q σ := wp_seq (sha_last n h2 hb hl h)

/-! ## States that differ in a few words -/

/-- `τ` is `σ` but for the words named in `S`. -/
def Same (S : List Nat) (σ τ : St) : Prop := τ.w = σ.w ∧ ∀ i : Fin 48, i.val ∉ S → τ.v i = σ.v i

theorem Same.refl (S : List Nat) (σ : St) : Same S σ σ := ⟨rfl, fun _ _ => rfl⟩
theorem Same.set {S : List Nat} {σ τ : St} (h : Same S σ τ) {i : Fin 48} (hi : i.val ∈ S) (x : Nat) : Same S σ (τ.set i x) :=
  ⟨h.1, fun j hj => by rw [St.set_v, ite_eq_right (fun e => hj (by rw [e]; exact hi))]; exact h.2 j hj⟩
theorem Same.trans {S T : List Nat} {σ τ υ : St} (h : Same S σ τ) (h' : Same T τ υ) (hs : ∀ x ∈ S, x ∈ T) : Same T σ υ :=
  ⟨h'.1.trans h.1, fun i hi => (h'.2 i hi).trans (h.2 i fun e => hi (hs _ e))⟩
theorem Same.mono {S T : List Nat} {σ τ : St} (h : Same S σ τ) (hs : ∀ x ∈ S, x ∈ T) : Same T σ τ :=
  ⟨h.1, fun i hi => h.2 i fun e => hi (hs _ e)⟩

theorem set_same (σ : St) (i : Fin 48) (x : Nat) : (σ.set i x).v i = x := by simp

theorem set_self {σ : St} {i : Fin 48} {x : Nat} (h : σ.v i = x) : σ.set i x = σ := by
  obtain ⟨v, w⟩ := σ
  unfold St.set
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp only [ite_true]; exact h.symm
  · simp only [e, ite_false]

theorem set_set (σ : St) (i : Fin 48) (x y : Nat) : (σ.set i x).set i y = σ.set i y := by
  unfold St.set
  congr 1
  funext j
  by_cases e : j = i <;> simp only [e, ite_true, ite_false]

/-! ## A path of siblings -/

/-- One level: `v r` the node, the sibling 20 bytes at `v o + 56 + 20 j`; `up` says that the node is the left one. -/
def stepC (r o : Fin 48) (up : Bool) (j : Nat) : Cmd :=
  .raw 2 (if up then [const nodePrefix, head 20 r, .data 20 (at' o (56 + 20 * j))]
    else [const nodePrefix, .data 20 (at' o (56 + 20 * j)), head 20 r]) [r] 10

def pathC (r o : Fin 48) : Nat → Nat → Nat → List Cmd
  | _, _, 0 => []
  | pos, j, n + 1 => stepC r o (pos % 2 == 0) j :: pathC r o (pos / 2) (j + 1) n

/-- The siblings `j, ..., j + n - 1` of the shred at `a`. -/
def sibs (ctx : CallContext) (a j n : Nat) : List Bytes := (List.range' j n).map fun i => cdRange ctx (a + (56 + 20 * i)) 20

theorem tr_range (o : Nat) : tr (cdRange ctx o 20) = cdRange ctx o 20 := List.take_of_length_le (by rw [cdRange_length])

theorem path_wp {r o : Fin 48} (hro : o ≠ r) {d : Cmd} {Q : St → Prop} {a : Nat} (ha : a < 2 ^ 64) (h2 : 2 ∈ L) :
    ∀ (n pos j : Nat) (σ : St) (node : Bytes), node.length = 32 → σ.v r = Bytes.toNat node → σ.v o = a → j + n ≤ 100 → Natives ctx L σ.w →
      wp ctx Z True d Q (σ.set r (Bytes.toNat (foldPath pos node (sibs ctx a j n)))) →
      wp ctx Z True ((pathC r o pos j n).foldr .seq d) Q σ
  | 0, pos, j, σ, node, _, hr, _, _, _, h => by
    rw [show foldPath pos node (sibs ctx a j 0) = node from rfl, set_self hr] at h
    exact h
  | n + 1, pos, j, σ, node, hl, hr, ho, hj, nat, h => by
    have hd := data_ev (ctx := ctx) (σ := σ) 20 (at'_ev (ctx := ctx) ho (Nat.lt_trans ha (by decide)) (show 56 + 20 * j < 2 ^ 64 by omega))
    have hh := head_ev (ctx := ctx) (σ := σ) 20 hl hr
    have hc := const_ev (ctx := ctx) (b := nodePrefix) (by decide) σ
    let s := cdRange ctx (a + (56 + 20 * j)) 20
    have hs : sibs ctx a j (n + 1) = s :: sibs ctx a (j + 1) n := by simp [sibs, List.range'_succ, s]
    let nx := if pos % 2 = 0 then pair node s else pair s node
    have hin : rawInput ctx σ (if (pos % 2 == 0) then [const nodePrefix, head 20 r, .data 20 (at' o (56 + 20 * j))]
        else [const nodePrefix, .data 20 (at' o (56 + 20 * j)), head 20 r]) =
        if pos % 2 = 0 then nodePrefix ++ tr node ++ tr s else nodePrefix ++ tr s ++ tr node := by
      by_cases e : pos % 2 = 0
      · rw [ite_eq_left (by simpa using e), ite_eq_left e, raw_cons, raw_cons, raw_cons, raw_nil, hd, hh, hc, List.append_nil,
          List.append_assoc, tr_range]; rfl
      · rw [ite_eq_right (by simpa using e), ite_eq_right e, raw_cons, raw_cons, raw_cons, raw_nil, hd, hh, hc, List.append_nil,
          List.append_assoc, tr_range]; rfl
    have nl : nx.length = 32 := by show (if _ then _ else _ : Bytes).length = 32; split <;> exact pair_length _ _
    simp only [pathC, List.foldr_cons]
    refine sha_wp nat h2 hin ?_ ?_
    · have t : (tr node).length = 20 := by rw [tr, List.length_take, hl]; rfl
      have t' : (tr s).length = 20 := by rw [tr_range, cdRange_length]
      split <;> simp [nodePrefix_length, t, t']
    · have e : shaN (if pos % 2 = 0 then nodePrefix ++ tr node ++ tr s else nodePrefix ++ tr s ++ tr node) = Bytes.toNat nx := by
        show _ = Bytes.toNat (if _ then _ else _)
        split <;> rfl
      rw [e]
      refine path_wp hro ha h2 n (pos / 2) (j + 1) _ nx nl (set_same _ _ _) ?_ (by omega) nat ?_
      · rw [St.set_v, ite_eq_right hro]; exact ho
      · rw [set_set]
        rw [hs] at h
        exact h

/-! ## One data shred

At its offset: 24 header bytes, 32 bytes of the chained root, six siblings of 20 bytes, the body. -/

/-- The shred at `a` with a body of `n` bytes. -/
def packetAt (ctx : CallContext) (a n : Nat) : Packet where
  header := cdRange ctx a 24
  body := cdRange ctx (a + 176) n
  chained := cdRange ctx (a + 24) 32
  path := sibs ctx a 0 6

/-- Four little-endian bytes of a number below `2^16`. -/
def ixLE (e : Exp) : Exp := shl (field e 0 8) 24 + shl (field e 8 8) 16

theorem ixLE_ev {σ : St} {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 65536) : (ixLE e).ev ctx σ = Bytes.toNat (leBytes 4 x) := by
  rw [ixLE, ev_add, ev_shl _ _ (by decide), ev_shl _ _ (by decide), ev_field _ _ (by decide) (by decide), ev_field _ _ (by decide) (by decide), h]
  have h0 : x / 256 / 256 = 0 := by omega
  simp only [leBytes, Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one, h0, Nat.zero_div, Nat.zero_mod, Nat.reducePow, Nat.mod_mod]
  have l0 : x % 256 < 256 := Nat.mod_lt _ (by decide)
  have l1 : x / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt l1]
  generalize x % 256 = lo at *
  generalize x / 256 = hi at *
  omega

theorem ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n :=
  UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']; exact Nat.mod_mod _ _)

theorem le8_bytes {x : Nat} (hx : x < 2 ^ 64) : Dsig.Compiler.SlabKeccak.le8 (BitVec.ofNat 64 x) = leBytes 8 x := by
  simp only [leBytes, Dsig.Compiler.SlabKeccak.le8, Dsig.Compiler.SlabKeccak.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.div_div_eq_div_mul,
    ofNat_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]

theorem swap8_le {σ : St} {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 2 ^ 64) : (swapE e 0 8).ev ctx σ = Bytes.toNat (leBytes 8 x) := by
  rw [swap8_ev h hx, le8_bytes hx]

/-- The little-endian number of the two bytes at `v 26 + k`. -/
def le16 (k : Nat) : Exp := cdN (at' 26 k) 1 + shl (cdN (at' 26 (k + 1)) 1) 8

theorem byteAt_range {a n i : Nat} (h : i < n) : byteAt (cdRange ctx a n) i = Bytes.toNat (cdRange ctx (a + i) 1) := by
  have e : cdRange ctx (a + i) 1 = [ctx.calldata.getD (a + i) 0] := by
    apply List.ext_getElem
    · rw [cdRange_length]; rfl
    · intro j h1 h2
      rw [cdRange_length] at h1
      obtain rfl : j = 0 := by omega
      rw [cdRange_get _ _ _ (by decide)]; rfl
  rw [e, byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [cdRange_length]; exact h), Option.getD_some, cdRange_get _ _ _ h]
  simp [Bytes.toNat, Bytes.toNat.go]

theorem byte_lt (o : Nat) : Bytes.toNat (cdRange ctx o 1) < 256 := by simpa using num_lt (cdRange_length (ctx := ctx) o 1)

theorem le16_ev {σ : St} {a k n : Nat} (h : σ.v 26 = a) (ha : a < 2 ^ 64) (hk : k + 1 < n) (hn : n < 2 ^ 32) :
    (le16 k).ev ctx σ = le16At (cdRange ctx a n) k := by
  have b0 := byte_lt (ctx := ctx) (a + k)
  have b1 := byte_lt (ctx := ctx) (a + (k + 1))
  rw [le16, ev_add, ev_shl _ _ (by decide), cdN_ev (at'_ev h (by omega) (by omega)) (by decide), cdN_ev (at'_ev h (by omega) (by omega)) (by decide),
    le16At, byteAt_range (by omega), byteAt_range (by omega)]
  omega

/-- The 18 header bytes from the slot to the FEC set's index, for the slot whose bytes `v 3` has and the shred's index in `v 27`. -/
def headE (version : Nat) : Exp :=
  shl (v 3) 80 + (shl (ixLE (v 27)) 48 + (.lit (Bytes.toNat (leBytes 2 version) * 2 ^ 32) + ixLE (v 27 - field (v 27) 0 5)))

def leafC (r : Fin 48) (cap : Nat) : Cmd :=
  .seq (.require (le (v 24) (.lit (88 + cap))) 23)
    (.raw 2 [const leafPrefix, .data 24 (v 26), .pad cap (at' 26 176) (v 24 - .lit 88), .data 32 (at' 26 24)] [r] 10)

/-- The checks of the shred at `v 26` with index `v 27`, completion flags `f` and erasure position `pos`; its FEC set's root goes to `v r`
and its size to `v 24`. -/
def packetC (version : Nat) (r : Fin 48) (f pos : Nat) : List Cmd := [
  .require (eq (cdN (at' 26 1) 18) (headE version)) 20,
  .require (lt (.lit 0) (le16 19)) 21,
  .require (le (le16 19) (v 1)) 21,
  .require (eq (shl (shr (cdN (at' 26 21) 1) 6) 6) (.lit f)) 22,
  .set 24 (le16 22),
  .require (le (.lit 88) (v 24)) 23,
  .ite (eq (cdN (v 26) 1) (.lit 0x96)) (leafC r 963) (.seq (.require (eq (cdN (v 26) 1) (.lit 0xb6)) 24) (leafC r 899))] ++ pathC r 26 pos 0 6

theorem head_bytes {σ : St} {a ix slot version : Nat} (h26 : σ.v 26 = a) (ha : a < 2 ^ 64) (h3 : σ.v 3 = Bytes.toNat (leBytes 8 slot))
    (h27 : σ.v 27 = ix) (hx : ix < 65536) (h : (cdN (at' 26 1) 18).ev ctx σ = (headE version).ev ctx σ) :
    cdRange ctx (a + 1) 8 = leBytes 8 slot ∧ cdRange ctx (a + 9) 4 = leBytes 4 ix ∧ cdRange ctx (a + 13) 2 = leBytes 2 version ∧
      cdRange ctx (a + 15) 4 = leBytes 4 (ix - ix % 32) := by
  have f1 : (v 27 - field (v 27) 0 5).ev ctx σ = ix - ix % 32 := by
    rw [ev_sub, ev_field _ _ (by decide) (by decide), ev_v, h27]; omega
  have l8 := num_lt (leBytes_length 8 slot)
  have l4 := num_lt (leBytes_length 4 ix)
  have l2 := num_lt (leBytes_length 2 version)
  have l4' := num_lt (leBytes_length 4 (ix - ix % 32))
  rw [cdN_ev (at'_ev h26 (by omega) (by decide)) (by decide), headE, ev_add, ev_add, ev_add, ev_shl _ _ (by decide), ev_shl _ _ (by decide),
    ixLE_ev (e := v 27) (x := ix) h27 hx, ixLE_ev f1 (by omega), ev_v, h3, ev_lit] at h
  have e : Bytes.toNat (cdRange ctx (a + 1) 18) = Bytes.toNat (leBytes 8 slot ++ (leBytes 4 ix ++ (leBytes 2 version ++ leBytes 4 (ix - ix % 32)))) := by
    rw [h, toNat_append, toNat_append, toNat_append]
    simp only [List.length_append, leBytes_length]
    omega
  have e := bytes_inj (by simp [cdRange_length]) e
  rw [show (18 : Nat) = 8 + (4 + (2 + 4)) from rfl, cdRange_split, cdRange_split, cdRange_split] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by rw [cdRange_length, leBytes_length])
  obtain ⟨e2, e⟩ := List.append_inj e (by rw [cdRange_length, leBytes_length])
  obtain ⟨e3, e4⟩ := List.append_inj e (by rw [cdRange_length, leBytes_length])
  exact ⟨e1, e2, e3, e4⟩

theorem leaf_wp {r : Fin 48} {cap a s : Nat} (hc : cap ≤ 1000) {Q : St → Prop} {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L)
    (h26 : σ.v 26 = a) (ha : a < 2 ^ 64) (h24 : σ.v 24 = s) (hs : 88 ≤ s)
    (h : s ≤ 88 + cap → Q (σ.set r (shaN (leafPreimage cap (packetAt ctx a (s - 88)))))) :
    wp ctx Z True (leafC r cap) Q σ := by
  unfold leafC
  refine wp_req (fun _ => trivial) fun hle => ?_
  rw [ev_le, ev_v, h24, ev_lit, Nat.mod_eq_of_lt (by omega)] at hle
  have hle : s ≤ 88 + cap := bit_ne.mp hle
  have hin : rawInput ctx σ [const leafPrefix, .data 24 (v 26), .pad cap (at' 26 176) (v 24 - .lit 88), .data 32 (at' 26 24)] =
      leafPreimage cap (packetAt ctx a (s - 88)) := by
    have hl : (v 24 - .lit 88).ev ctx σ = s - 88 := by rw [ev_sub, ev_v, h24, ev_lit]; omega
    rw [raw_cons, raw_cons, raw_cons, raw_cons, raw_nil, const_ev (by decide), data_ev 24 (show (v 26).ev ctx σ = a from h26),
      data_ev 32 (at'_ev h26 (by omega) (by decide))]
    have hp : (Piece.pad cap (at' 26 176) (v 24 - .lit 88)).ev ctx σ =
        cdRange ctx (a + 176) (s - 88) ++ List.replicate (cap - (s - 88)) 0 := by
      rw [Piece.ev, at'_ev h26 (by omega) (by decide), hl, List.take_append, List.take_of_length_le (by rw [cdRange_length]; omega),
        cdRange_length, List.take_replicate, Nat.min_eq_left (by omega)]
    rw [hp]
    simp only [leafPreimage, packetAt, cdRange_length, List.append_assoc, List.append_nil]
  exact sha_last nat h2 hin (by
    simp only [leafPreimage, packetAt, List.length_append, cdRange_length, List.length_replicate, leafPrefix_length]; omega) (h hle)

/-- **The statements for one shred go on only when `packet` reads it.** -/
theorem packet_wp {version : Nat} {r : Fin 48} (hr : 28 ≤ r.val) {f pos : Nat} (hf : f < 256) {d : Cmd} {Q : St → Prop} {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L)
    {a ix slot : Nat} (h26 : σ.v 26 = a) (ha : a < 2 ^ 64) (h1 : σ.v 1 = slot)
    (h3 : σ.v 3 = Bytes.toNat (leBytes 8 slot)) (h27 : σ.v 27 = ix) (hx : ix < 65536) (hp : ix % 32 = pos)
    (h : ∀ τ root s, Same [24, r.val] σ τ → s < 65536 → 88 ≤ s → packet slot version ix (some f) (packetAt ctx a (s - 88)) = some (root, cdRange ctx (a + 176) (s - 88)) →
      root.length = 32 → τ.v r = Bytes.toNat root → τ.v 24 = s → wp ctx Z True d Q τ) :
    wp ctx Z True ((packetC version r f pos).foldr .seq d) Q σ := by
  have r24 : (24 : Fin 48) ≠ r := fun e => by rw [← e] at hr; exact absurd hr (by decide)
  have r26 : (26 : Fin 48) ≠ r := fun e => by rw [← e] at hr; exact absurd hr (by decide)
  simp only [packetC, List.cons_append, List.nil_append, List.foldr_cons]
  refine wp_req (fun _ => trivial) fun c1 => wp_req (fun _ => trivial) fun c2 => wp_req (fun _ => trivial) fun c3 =>
    wp_req (fun _ => trivial) fun c4 => wp_set fun s hs => wp_req (fun _ => trivial) fun c5 => ?_
  obtain ⟨b1, b2, b3, b4⟩ := head_bytes h26 ha h3 h27 hx (bit_ne.mp c1)
  rw [ev_lt, le16_ev (n := 24) h26 ha (by decide) (by decide), ev_lit] at c2
  have c2 : 0 < le16At (cdRange ctx a 24) 19 := bit_ne.mp c2
  rw [ev_le, le16_ev (n := 24) h26 ha (by decide) (by decide), ev_v, h1] at c3
  have c3 := bit_ne.mp c3
  have c4 : byteAt (cdRange ctx a 24) 21 / 64 * 64 = f := by
    rw [ev_eq, ev_shl _ _ (by decide), ev_shr _ _ (by decide), cdN_ev (at'_ev h26 (by omega) (by decide)) (by decide), ev_lit] at c4
    have c4 := bit_ne.mp c4
    have := byte_lt (ctx := ctx) (a + 21)
    rw [byteAt_range (by decide)]; omega
  rw [le16_ev (n := 24) h26 ha (by decide) (by decide)] at hs
  have hs16 : s < 65536 := by
    rw [hs, le16At, byteAt_range (by decide), byteAt_range (by decide)]
    have := byte_lt (ctx := ctx) (a + 22); have := byte_lt (ctx := ctx) (a + (22 + 1)); omega
  have c5 : 88 ≤ s := by
    rw [ev_le, ev_lit, ev_v, set_same] at c5; exact bit_ne.mp c5
  -- what both variants give
  have fin : ∀ cap, cap ≤ 1000 → capacity (byteAt (cdRange ctx a 24) 0) = some cap →
      wp ctx Z True (leafC r cap) (wp ctx Z True ((pathC r 26 pos 0 6).foldr .seq d) Q) (σ.set 24 s) := by
    intro cap hc1 hc2
    refine leaf_wp hc1 nat h2 (by rw [St.set_v, ite_eq_right (by decide)]; exact h26) ha (set_same _ _ _) c5 fun hle => ?_
    refine path_wp r26 ha h2 6 pos 0 _ (sha256 (leafPreimage cap (packetAt ctx a (s - 88)))) (sha256_length _) (set_same _ _ _) ?_ (by decide) nat ?_
    · rw [St.set_v, ite_eq_right r26, St.set_v, ite_eq_right (by decide)]; exact h26
    · rw [set_set]
      have ok : (packetAt ctx a (s - 88)).ok slot version ix (some f) cap = true := by
        have p1 : ((cdRange ctx a 24).drop 1).take 8 = leBytes 8 slot := by rw [sub_range (by decide)]; exact b1
        have p2 : ((cdRange ctx a 24).drop 9).take 4 = leBytes 4 ix := by rw [sub_range (by decide)]; exact b2
        have p3 : ((cdRange ctx a 24).drop 13).take 2 = leBytes 2 version := by rw [sub_range (by decide)]; exact b3
        have p4 : ((cdRange ctx a 24).drop 15).take 4 = leBytes 4 (ix - ix % 32) := by rw [sub_range (by decide)]; exact b4
        have sl : (sibs ctx a 0 6).all (fun x => x.length == 20) = true := by
          simp [sibs, cdRange_length]
        have sn : (sibs ctx a 0 6).length = 6 := by simp [sibs]
        have two : ∀ {a b : Bool}, a = true → b = true → (a && b) = true := fun ha hb => by rw [ha, hb]; rfl
        unfold Packet.ok
        refine two (two (two (two (two (two (two (two (two (two (two (two ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
        · exact beq_iff_eq.mpr (cdRange_length _ _)
        · exact beq_iff_eq.mpr (cdRange_length _ _)
        · exact beq_iff_eq.mpr sn
        · exact sl
        · exact beq_iff_eq.mpr p1
        · exact beq_iff_eq.mpr p2
        · exact beq_iff_eq.mpr p3
        · exact beq_iff_eq.mpr p4
        · exact bne_iff_ne.mpr (Nat.ne_of_gt c2)
        · exact decide_eq_true c3
        · exact beq_iff_eq.mpr c4.symm
        · exact decide_eq_true (by rw [show (packetAt ctx a (s - 88)).header = cdRange ctx a 24 from rfl, ← hs]; exact hle)
        · refine beq_iff_eq.mpr ?_
          show (cdRange ctx (a + 176) (s - 88)).length + 88 = le16At (cdRange ctx a 24) 22
          rw [cdRange_length, ← hs]; omega
      refine h _ (foldPath pos (sha256 (leafPreimage cap (packetAt ctx a (s - 88)))) (sibs ctx a 0 6)) s
        (((Same.refl _ σ).set List.mem_cons_self s).set (List.mem_cons_of_mem _ List.mem_cons_self) _) hs16 c5 ?_ ?_ (set_same _ _ _) (by rw [St.set_v, ite_eq_right r24]; exact set_same _ _ _)
      · unfold packet
        rw [show (packetAt ctx a (s - 88)).header = cdRange ctx a 24 from rfl, hc2]
        simp only [ok, ite_true, hp]
        rfl
      · have fl : ∀ (ps : List Bytes) (q : Nat) (x : Bytes), x.length = 32 → (foldPath q x ps).length = 32 := by
          intro ps
          induction ps with
          | nil => exact fun _ _ hx => hx
          | cons y ys ih => exact fun q x _ => ih _ _ (by split <;> exact pair_length _ _)
        exact fl _ _ _ (sha256_length _)
  have v0 : (cdN (v 26) 1).ev ctx (σ.set 24 s) = byteAt (cdRange ctx a 24) 0 := by
    rw [cdN_ev (o := a) (by rw [ev_v, St.set_v, ite_eq_right (by decide)]; exact h26) (by decide), byteAt_range (by decide), Nat.add_zero]
  refine wp_seq (wp_ite (fun c => ?_) fun c => wp_req (fun _ => trivial) fun c' => ?_)
  · rw [ev_eq, v0, ev_lit] at c
    exact fin 963 (by decide) (by rw [bit_ne.mp c]; rfl)
  · rw [ev_eq, v0, ev_lit] at c'
    exact fin 899 (by decide) (by rw [bit_ne.mp c']; rfl)

#assert_std_axioms packet_wp path_wp

end Dreggference.Evm.AlpenglowOpening
