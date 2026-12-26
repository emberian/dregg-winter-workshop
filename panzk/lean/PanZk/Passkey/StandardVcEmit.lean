import PanZk.Passkey.StandardVcSound
import Dsig.Compiler.SlabRunArx

/-!
# The credential circuits as bytes

`circuit z` is `StandardVc.core z` as a `SlabCall.Circuit`: the rows, the table reads, one uniform row
block per Keccak permutation, and the SHA-256 compressions as calls of the add-rotate-xor coprocessor.
`circuit_sound` is `core_sound` for it. `run z` is the order in which its rows define its words
(`Circuit.schedule`), from which the prover computes the witness: the inputs are the public words
and the words `inputs z` lists, and nothing else is chosen.

`lake exe standard-vc-emit <dir>` writes, for the SD-JWT size and the mDL size, the circuit (`.slcl`), the run
(`.slrn`, refused unless `runOkFast` accepts it) and the places of the words the prover and the MAC
link name (`.map`).
-/

namespace PanZk.Passkey.StandardVc

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabArx (ArxBlock)
open PanZk.Passkey.VcGadgets
open PanZk.Authmesh.UniformBlindVc (keccakBankBlock keccakBankBlock_sat_slot)

set_option autoImplicit false

def Con.row? : Con → Option SlabAndRow | .row r => some r | _ => none
def Con.mul? : Con → Option SlabMul64Row | .mul r => some r | _ => none
def Con.read? : Con → Option ShoutReadRow | .read r => some r | _ => none
def Con.perm? : Con → Option Nat | .perm b => some b | _ => none
def Con.sha? : Con → Option (List Nat × List Nat) | .sha x => some x | _ => none

/-- Constraints over the tables `T`, on `n` words of which the first `p` are public, as a circuit. -/
def ofCons (T : Tables) (p n : Nat) (cs : List Con) : Circuit where
  base :=
    { numWords := n
      pubIoWords := List.range p
      andRows := cs.filterMap Con.row?
      mulRows := cs.filterMap Con.mul?
      shoutTables := T
      shoutReads := cs.filterMap Con.read?
      blocks := (cs.filterMap Con.perm?).map fun b => keccakBankBlock b 1 }
  calls := [ofArxBlock ⟨32, Dsig.Curves.Sha256Arx.prog, cs.filterMap Con.sha?⟩]

theorem ofCons_sat {T : Tables} {p n : Nat} {cs : List Con} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (ofCons T p n cs).Sat pubIo w) :
    (pubIo.length = p ∧ ∀ i, i < p → w i = pubIo.getD i 0#64) ∧ ∀ c ∈ cs, c.Sat T w := by
  obtain ⟨⟨hlen, hpub, hand, hmul, hread⟩, hcall⟩ := h
  have hlen' : pubIo.length = p := by simpa [ofCons] using hlen
  refine ⟨⟨hlen', fun i hi => ?_⟩, fun c hc => ?_⟩
  · have := hpub i (by omega) (by simpa [ofCons] using hi)
    simp only [ofCons, List.getElem_range] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · cases c with
    | row r =>
      refine hand r (List.mem_append_right _ ?_)
      exact List.mem_filterMap.2 ⟨_, hc, rfl⟩
    | mul r => exact hmul r (List.mem_filterMap.2 ⟨_, hc, rfl⟩)
    | read r =>
      refine hread r (List.mem_append_right _ ?_)
      exact List.mem_filterMap.2 ⟨_, hc, rfl⟩
    | sha x =>
      have := (ofArxBlock_sat _ w).1 (hcall _ (List.mem_singleton_self _))
      exact this x (List.mem_filterMap.2 ⟨_, hc, rfl⟩)
    | perm b =>
      have hb : (keccakBankBlock b 1).Sat [] w := by
        refine (Dsig.Compiler.SlabGadgets.UniformRowBlock.sat_iff_unrolled _ w []).2 ⟨fun x hx => hand x (List.mem_append_left _ ?_), fun x hx => ?_⟩
        · exact List.mem_flatMap.2 ⟨keccakBankBlock b 1,
            List.mem_map.2 ⟨b, List.mem_filterMap.2 ⟨_, hc, rfl⟩, rfl⟩, hx⟩
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 hx
          simp [keccakBankBlock] at h
      have := keccakBankBlock_sat_slot b 1 0 (by decide) w hb
      simp only [Nat.zero_mul, Nat.add_zero] at this
      exact this

/-- What the builder returns for a size, and its constraints. -/
def built (z : Size) : Out × Nat × List Con := core z (pubCount z)

/-- **The circuit.** -/
def circuit (z : Size) : Circuit := ofCons (vcTables z) (pubCount z) (built z).2.1 (built z).2.2

/-- The digest of the signed message and the holder's key a trace of `circuit z` holds. -/
def traceE (z : Size) (w : Nat → BitVec 64) : List UInt8 := digest w (built z).1.doc.e
def traceX (z : Size) (w : Nat → BitVec 64) : List UInt8 := key w (built z).1.x
def traceY (z : Size) (w : Nat → BitVec 64) : List UInt8 := key w (built z).1.y

/-- **Soundness of the emitted circuit**: a trace satisfying `circuit z` with the public words of a
statement `s` the verifier has checked (`StmtOk`) establishes `Holds z s` of the digest and key it
holds. -/
theorem circuit_sound (z : Size) (s : Stmt) (hok : StmtOk z s) (w : Nat → BitVec 64)
    (h : (circuit z).Sat (s.pubIo z) w) : ∃ o, Holds z s (traceE z w) (traceX z w) (traceY z w) o := by
  obtain ⟨⟨_, hpub⟩, hc⟩ := ofCons_sat h
  refine core_sound (T := vcTables z) z s rfl rfl rfl rfl (fun i hi => ?_) hok (pubCount z) hc
  rw [hpub i hi, Stmt.pubIo, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## Running it -/

/-- The words of a text the prover fills: the padded message, the padded text, the open backslashes, the fillers' lengths, the document's length, and
for base64url the number of characters with the remainder `b64Len` asks for. -/
def TextOut.inputs (t : TextOut) (b64 : Bool) (h : Shape) : List Nat :=
  (List.range (16 * h.K)).map (t.msg + ·) ++ (List.range h.W).map (t.P + ·) ++ (List.range h.W).map (t.esc + ·) ++ (List.range h.V).map (t.gaps + ·) ++ [t.L] ++
    if b64 then [t.chars, t.chars + 1] else []

/-- The words the prover fills besides the public ones, in the order it gives them. -/
def inputs (z : Size) : List Nat :=
  let o := (built z).1
  (List.range 4).map (o.busSalt + ·) ++ (List.range 12).map (o.macs + ·) ++ o.doc.inputs z.b64 z.doc ++
    o.items.flatMap fun i => i.text.inputs z.b64 z.item ++ [i.place, i.place + 1] ++ if z.b64 then [] else [i.head]

def calls (z : Size) : List ArxCall :=
  [.arx 32 Dsig.Curves.Sha256Arx.prog (group ((built z).2.2.filterMap Con.sha?))]

/-- The word a stream begins at. -/
def srcBase (X : Src) : Nat := (X 0).getD 0

/-- The places of the words the prover and the link name. -/
def mapText (z : Size) : String :=
  let o := (built z).1
  let line := fun (n : String) (v : List Nat) => n ++ " " ++ String.intercalate " " (v.map toString) ++ "\n"
  let sh := fun h : Shape => [h.K, h.Q, h.r, h.V, h.gb]
  line "size" ([if z.b64 then 1 else 0] ++ sh z.doc ++ sh z.item) ++ line "words" [(built z).2.1] ++
    line "regions" (lens z) ++ line "e" [o.doc.e] ++ line "x" [srcBase o.x] ++ line "y" [srcBase o.y] ++
    line "macs" [o.macs] ++ line "inputs" [(inputs z).length]

/-- Keep the four credential pseudonym words private. The port and both signature interfaces remain public. -/
def tradeCircuit (z : Size) (c : Circuit) : Circuit :=
  { c with base := { c.base with pubIoWords := c.base.pubIoWords.filter fun w => w < R z 34 || R z 35 ≤ w } }

/-- The projection changes only which words are disclosed. Each accepted witness still satisfies
the entire original circuit with its original public values. -/
theorem tradeCircuit_sat_iff (z : Size) (c : Circuit) (io : List (BitVec 64)) (w : Nat → BitVec 64) :
    (tradeCircuit z c).Sat io w ↔
      io = (tradeCircuit z c).base.pubIoWords.map w ∧ c.Sat (c.base.pubIoWords.map w) w := by
  constructor
  · rintro ⟨hb, hc⟩
    obtain ⟨hio, hrows⟩ := (Dsig.Compiler.SlabGadgets.sat_iff_pubIo _ _ _).mp hb
    exact ⟨hio, (Dsig.Compiler.SlabGadgets.sat_iff_pubIo _ _ _).mpr ⟨rfl, hrows⟩, hc⟩
  · rintro ⟨hio, hb, hc⟩
    exact ⟨(Dsig.Compiler.SlabGadgets.sat_iff_pubIo _ _ _).mpr
      ⟨hio, ((Dsig.Compiler.SlabGadgets.sat_iff_pubIo _ _ _).mp hb).2⟩, hc⟩

def emit1 (dir name : String) (z : Size) : IO Unit := do
  let c := circuit z
  let ins := List.range (pubCount z) ++ inputs z
  let ds := c.schedule ins
  unless c.runOkFast (arxFns (calls z)) ins ds do
    throw (IO.userError s!"{name}: a word no row defines")
  IO.FS.writeBinFile s!"{dir}/{name}.slcl" (Dsig.Compiler.SlabCall.encode c)
  -- A trade discloses the port and uses zero scope. Its four pseudonym words stay in the witness.
  IO.FS.writeBinFile s!"{dir}/{name}_trade.slcl" (Dsig.Compiler.SlabCall.encode (tradeCircuit z c))
  IO.FS.writeBinFile s!"{dir}/{name}.slrn" (encodeRun c ins.zipIdx ds)
  IO.FS.writeFile s!"{dir}/{name}.map" (mapText z)
  IO.println s!"{name}: {pubCount z} public words, {c.base.numWords} words, {c.base.andRows.length} rows, {c.base.shoutReads.length} reads, {((built z).2.2.filterMap Con.sha?).length} compressions"

#assert_std_axioms circuit_sound
#assert_std_axioms tradeCircuit_sat_iff

end PanZk.Passkey.StandardVc
