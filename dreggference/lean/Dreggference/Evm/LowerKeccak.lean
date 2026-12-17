-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.LowerExpr
import Dreggference.Evm.KeccakBridge

/-!
# Lowering `KECCAK256` of lifted words

`keccakW ins ws` lowers `keccak(w₁ ‖ … ‖ wₙ)` of lifted 32-byte words: each word's limbs (from
`compileE` through the memo `ins`), byte swapped into the order of its big-endian bytes, are the
message words of `keccak256FlatW`, and the digest words, byte swapped back, are the limbs of the
result. `keccakW_sound` states that the result holds `(Expr.keccak ws).eval env`, Jaune's
Keccak-256 of the words' bytes, through `KeccakBridge.keccak256Words_eq_jaune`, and that the
returned memo extends `ins`.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256 PanZk.Keccak.Keccak256Slab
set_option autoImplicit false

/-! ## Bytes of limbs -/

theorem toBytes_le8 (u : UInt64) : u.toBytes = (le8 u.toBitVec).reverse := by
  have m32 : ∀ x i, (x % 4294967296).testBit i = (decide (i < 32) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 32 i
  have m16 : ∀ x i, (x % 65536).testBit i = (decide (i < 16) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 16 i
  have m8 : ∀ x i, (x % 256).testBit i = (decide (i < 8) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 8 i
  have dv : ∀ (x k i : Nat), (x / 2 ^ k).testBit i = x.testBit (k + i) := by
    intro x k i; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have dvl : ∀ (x i k c : Nat), c = 2 ^ k → (x / c).testBit i = x.testBit (k + i) := by
    intro x i k c hc; subst hc; exact dv x k i
  simp only [UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, le8, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply KeccakBridge.u8_ext <;> intro b hb <;>
    simp (disch := omega) [m32, m16, m8, byteOf, Nat.testBit_shiftRight, hb,
      UInt8.toNat_ofNat, decide_eq_true]
  all_goals first
    | rfl
    | (rw [dvl _ _ 56 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 48 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 40 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 32 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 24 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 16 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 8 _ rfl]; first | done | (congr 1; omega))
    | (congr 1; omega)

theorem le8_inj {x y : BitVec 64} (h : le8 x = le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : byteOf x (i / 8) = byteOf y (i / 8) := by
    have := congrArg (fun l => byteAt l (i / 8)) h
    rwa [byteAt_le8 _ _ (by omega), byteAt_le8 _ _ (by omega)] at this
  have := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) hb
  rwa [byteOf_bit _ _ _ (by omega), byteOf_bit _ _ _ (by omega),
    show 8 * (i / 8) + i % 8 = i by omega] at this

theorem bswap64_bswap64 (x : BitVec 64) : bswap64 (bswap64 x) = x :=
  le8_inj (by rw [bswap64_le8, bswap64_le8, List.reverse_reverse])

theorem le8_bswap (u : UInt64) : le8 (bswap64 u.toBitVec) = u.toBytes := by
  rw [bswap64_le8, toBytes_le8]

/-- The message words of a word with limbs `ls`: its big-endian bytes, 8 at a time. -/
theorem msg_bytes (x : U256) :
    [bswap64 x.1.1.toBitVec, bswap64 x.1.2.toBitVec, bswap64 x.2.1.toBitVec,
      bswap64 x.2.2.toBitVec].flatMap le8 = x.toBytes := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, le8_bswap]
  simp only [U256.toBytes, U128.toBytes, List.append_assoc]

/-! ## The gadget -/

/-- The words of a byte string of whole words (`Data.whole`). -/
def Data.toList : Data → List Expr
  | .cons w ws => w :: ws.toList
  | _ => []

/-- The byte string is whole words: the circuits take words. -/
def Data.whole : Data → Bool
  | .nil => true
  | .cons _ ws => ws.whole
  | _ => false

/-- The big-endian message words of one word's limbs. -/
def wordMsgW (ls : List SlabLin) : SlabM (List WWord) := do
  let xs ← materializeW ls
  let a ← bswap64W (xs.getD 3 default)
  let b ← bswap64W (xs.getD 2 default)
  let c ← bswap64W (xs.getD 1 default)
  let d ← bswap64W (xs.getD 0 default)
  return [a, b, c, d]

/-- The message words of the words `ws`, lowered through the memo `ins`; returns the memo
extended by what `compileE` computed. -/
def dataMsgW (ins : Inputs) : List Expr → SlabM (List WWord × Inputs)
  | [] => pure ([], ins)
  | w :: ws => do
    let r ← compileE ins w
    let m ← wordMsgW r.1
    let rs ← dataMsgW r.2 ws
    return (m ++ rs.1, rs.2)

/-- The digest limbs of `keccak(ws)`, and the memo extended by the words' lowering. -/
def keccakW (ins : Inputs) (ws : Data) : SlabM (List SlabLin × Inputs) := do
  let msg ← dataMsgW ins ws.toList
  let dg ← keccak256FlatW (n := msg.1.length) [] ⟨msg.1, rfl⟩
  let d0 ← bswap64W (dg.words.getD 3 default)
  let d1 ← bswap64W (dg.words.getD 2 default)
  let d2 ← bswap64W (dg.words.getD 1 default)
  let d3 ← bswap64W (dg.words.getD 0 default)
  return ([d0.lin, d1.lin, d2.lin, d3.lin], msg.2)

theorem wordMsgW_sound (w : Nat → BitVec 64) (ls : List SlabLin) (x : U256) (h : Holds w ls x) :
    SlabSound w (wordMsgW ls) (fun m => (m.map (·.val w)).flatMap le8 = x.toBytes) := by
  unfold wordMsgW
  apply (materializeW_sound w ls).step; intro xs hxs
  rw [h.limbs] at hxs
  have hl : xs.length = 4 := by have := congrArg List.length hxs; simpa [u256Limbs] using this
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
    match xs, hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq, and_true] at hxs
  obtain ⟨h0, h1, h2, h3⟩ := hxs
  apply (bswap64W_sound w _).step; intro a ha
  apply (bswap64W_sound w _).step; intro b hb
  apply (bswap64W_sound w _).step; intro c hc
  apply (bswap64W_sound w _).step; intro d hd
  apply SlabSound.pure
  simp only [List.getD_cons_succ, List.getD_cons_zero] at ha hb hc hd
  rw [← msg_bytes]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, h0, h1, h2, h3]

theorem dataMsgW_sound (w : Nat → BitVec 64) (env : Env) : ∀ (ins : Inputs),
    InputsHold w env ins → ∀ ws : List Expr, (∀ e ∈ ws, Supported (ins.map Prod.fst) e = true) →
    SlabSound w (dataMsgW ins ws) (fun r =>
      (r.1.map (·.val w)).flatMap le8 = (ws.map fun e => (e.eval env).toBytes).flatten ∧
      InputsHold w env r.2 ∧ ins.map Prod.fst ⊆ r.2.map Prod.fst)
  | _, hins, [], _ => SlabSound.pure w _ ⟨rfl, hins, List.Subset.refl _⟩
  | ins, hins, e :: ws, hs => by
    unfold dataMsgW
    apply (compileE_sound w env ins hins e (hs e List.mem_cons_self)).step; intro r hr
    apply (wordMsgW_sound w r.1 _ hr.holds).step; intro m hm
    apply (dataMsgW_sound w env r.2 hr.memo ws
      (fun x hx => Supported_mono hr.keys x (hs x (List.mem_cons_of_mem _ hx)))).step
    intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨?_, hmemo, hr.keys.trans hkeys⟩
    rw [List.map_append, List.flatMap_append, hm, hrs]
    rfl

theorem Data.bytes_toList (env : Env) : ∀ ws : Data, ws.whole = true →
    ws.bytes env = (ws.toList.map fun e => (e.eval env).toBytes).flatten
  | .nil, _ => rfl
  | .cons w ws, h => by
    show (w.eval env).toBytes ++ ws.bytes env = _
    rw [Data.bytes_toList env ws h]
    rfl

theorem keccakW_sound (w : Nat → BitVec 64) (env : Env) (ins : Inputs)
    (hins : InputsHold w env ins) (ws : Data) (hw : ws.whole = true)
    (hs : ∀ e ∈ ws.toList, Supported (ins.map Prod.fst) e = true) :
    SlabSound w (keccakW ins ws) (Compiled w env ins (.keccak ws)) := by
  unfold keccakW
  apply (dataMsgW_sound w env ins hins ws.toList hs).step; intro msg ⟨hmsg, hmemo, hkeys⟩
  apply (keccak256FlatW_sound w [] ⟨msg.1, rfl⟩).step; intro dg hdg
  have hmsgv : (⟨msg.1, rfl⟩ : WVec msg.1.length).vals w = msg.1.map (·.val w) := rfl
  rw [hmsgv, List.nil_append, hmsg, ← Data.bytes_toList env ws hw] at hdg
  have hk := KeccakBridge.keccak256Words_eq_jaune (ws.bytes env)
  rw [← hdg] at hk
  have hl : dg.words.length = 4 := dg.len_eq
  obtain ⟨g0, g1, g2, g3, hg⟩ : ∃ g0 g1 g2 g3, dg.words = [g0, g1, g2, g3] := by
    match dg.words, hl with
    | [g0, g1, g2, g3], _ => exact ⟨g0, g1, g2, g3, rfl⟩
  have hv : dg.vals w = [g0.val w, g1.val w, g2.val w, g3.val w] := by
    simp [WVec.vals, hg]
  rw [hv] at hk
  generalize hK : (ws.bytes env).keccak = K at hk
  obtain ⟨⟨A, B⟩, ⟨C, D⟩⟩ := K
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, U256.toBytes, U128.toBytes,
    List.append_assoc] at hk
  have hlen : ∀ v : BitVec 64, (le8 v).length = 8 := fun _ => rfl
  have hlen' : ∀ u : UInt64, u.toBytes.length = 8 := fun _ => rfl
  obtain ⟨e0, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e1, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e2, e3⟩ := List.append_inj hk (by rw [hlen, hlen'])
  have q0 : g0.val w = bswap64 A.toBitVec := le8_inj (by rw [e0, le8_bswap])
  have q1 : g1.val w = bswap64 B.toBitVec := le8_inj (by rw [e1, le8_bswap])
  have q2 : g2.val w = bswap64 C.toBitVec := le8_inj (by rw [e2, le8_bswap])
  have q3 : g3.val w = bswap64 D.toBitVec := le8_inj (by rw [e3, le8_bswap])
  rw [hg]
  apply (bswap64W_sound w _).step; intro d0 h0
  apply (bswap64W_sound w _).step; intro d1 h1
  apply (bswap64W_sound w _).step; intro d2 h2
  apply (bswap64W_sound w _).step; intro d3 h3
  apply SlabSound.pure
  refine ⟨?_, hmemo, hkeys⟩
  apply Holds.of_limbs
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3
  show _ = u256Limbs ((ws.bytes env).keccak)
  rw [hK]
  simp only [List.map_cons, List.map_nil, WWord.eval_lin, h0, h1, h2, h3, q0, q1, q2, q3,
    bswap64_bswap64]
  rfl

end Dreggference.Evm.Sym
