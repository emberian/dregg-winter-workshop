import RvLift.Arx.Tier
import RvLift.Sha256

/-!
# The plan's files: what the receiver reads and what it computes

A whole-guest proof is planned by `rv-arx whole` (the prover's side) and received by `rv-recv`
(the receiver's side). Two kinds of file pass between them, and the format keeps them apart:

* **The plan** (`plan.txt`), the only thing the receiver reads besides the ELF: the ELF's SHA-256
  (`elf <hex>`), the public output (`output <hex>`), and one line per segment holding exactly the
  fields of a `Seg` (`segLine`):
  `seg <i> pc <hex> n <n> reps <r> dirs <bits> known <r=hex,…> srcs <r<i>|m<hex>,…> drop <hex,…>
  nport <k> carry <hex:bytes,…>` (`-` for an empty list). Nothing in it is an instance.
* **The expansion** (`insts.txt` and `seg<i>.arxp`), what the proof check consumes: per segment its
  lifted program (`seg <i> n <n> reps <r> prog <file|none>`), per instance its segment, links and pins
  (`inst <k> seg <i> links <…> pins <…>`), and the port accesses (`acc <key> <rd> <wr>`).
  `writeExpansion` writes it from the expansion `expandBy` computes, segment by segment.

The receiver computes the expansion from the ELF and the plan alone: `expandBy` is
`Tier.expand` of the segment tier with each segment's instances kept apart (`expandBy_expand`,
which is `whole_received`'s `hx` once the receiver has run it), and every instance of a segment has
the segment's one lifted program as its template (`expandBy_tmpl`), so the program written once per
segment is each of its instances' template. The prover writes the same expansion from the
instances it computed while planning, after checking them against `expandBy`; the two copies are
byte-identical when the receiver accepts the plan.
-/

namespace RvLift.Arx.PlanFile

open RvLift RvLift.Isa RvLift.Arx Dsig.Compiler.Arx
open Dsig.Compiler.SlabPlan (AVal Inst Tier)

set_option autoImplicit false

/-! ## The expansion, segment by segment -/

/-- The receiver's expansion of a plan: `Tier.expand` of the segment tier (`segNext` per segment)
with each segment's instances in a list of their own. -/
def expandBy (e : Elf) (pub : List (BitVec 8)) :
    AState → Nat → List Seg → Option (AState × List (List (Inst (Prog 64 × Nat))))
  | A, _, [] => some (A, [])
  | A, k, g :: gs =>
    match segNext e pub A k g with
    | none => none
    | some (A₁, xs) =>
      match expandBy e pub A₁ (k + xs.length) gs with
      | none => none
      | some (A₂, yss) => some (A₂, xs :: yss)

/-- **The receiver's expansion is the segment tier's.** When `expandBy` gives the final abstract
state `Af` and the segments' instances `yss`, `Tier.expand` of `segTier` (the tier of
`whole_received`) from the same state gives `Af` and the instances in order: `hx` of
`whole_received`, discharged by running `expandBy`. -/
theorem expandBy_expand {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8))
    {R : Dsig.Compiler.SlabKey.Rels} (hR : ArxRel R) :
    ∀ (gs : List Seg) (A : AState) (k : Nat) (Af : AState) (yss : List (List (Inst (Prog 64 × Nat)))),
      expandBy e pub A k gs = some (Af, yss) → (segTier he pub hR).expand A k gs = some (Af, yss.flatten)
  | [], A, k, Af, yss, h => by
    simp only [expandBy, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | g :: gs, A, k, Af, yss, h => by
    simp only [expandBy] at h
    split at h
    · cases h
    · rename_i A₁ xs hn
      split at h
      · cases h
      · rename_i A₂ yss' hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := expandBy_expand he pub hR gs A₁ (k + xs.length) A₂ yss' hy
        have hn' : (segTier he pub hR).next A k g = some (A₁, xs) := hn
        simp only [Tier.expand, hn', ih, List.flatten_cons]
        rfl

theorem expandReps_tmpl {e : Elf} {pub : List (BitVec 8)} {g : Seg} {cfg : Cfg} {L : Lifted} :
    ∀ (r k : Nat) (A A' : AState) (xs : List (Inst (Prog 64 × Nat))),
      expandReps e pub g cfg L r k A = some (A', xs) → ∀ x ∈ xs, x.tmpl = (L.prog, g.nport)
  | 0, _, _, _, xs, h, x, hx => by
    simp only [expandReps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases hx
  | r + 1, k, A, A', xs, h, x, hx => by
    simp only [expandReps] at h
    split at h
    · split at h
      · rename_i ls ps A₁ _ _ _
        obtain ⟨res, hres, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact expandReps_tmpl r (k + 1) A₁ res.1 res.2 (by rw [hres]) x hx
      · cases h
    · cases h

/-- **One program per segment.** Every instance a segment expands to has the segment's lifted
program (and its port reads) as its template, so the expansion names the program once per segment. -/
theorem segNext_tmpl {e : Elf} {pub : List (BitVec 8)} {A A' : AState} {k : Nat} {g : Seg}
    {xs : List (Inst (Prog 64 × Nat))} (h : segNext e pub A k g = some (A', xs)) :
    ∀ x ∈ xs, ∀ y ∈ xs, x.tmpl = y.tmpl := by
  simp only [segNext] at h
  split at h
  · rename_i L _
    intro x hx y hy
    rw [expandReps_tmpl _ _ _ _ _ h x hx, expandReps_tmpl _ _ _ _ _ h y hy]
  · cases h

/-- Every segment's instances share one template (`segNext_tmpl` along the plan). -/
theorem expandBy_tmpl {e : Elf} {pub : List (BitVec 8)} :
    ∀ (gs : List Seg) (A : AState) (k : Nat) (Af : AState) (yss : List (List (Inst (Prog 64 × Nat)))),
      expandBy e pub A k gs = some (Af, yss) → ∀ xs ∈ yss, ∀ x ∈ xs, ∀ y ∈ xs, x.tmpl = y.tmpl
  | [], A, k, Af, yss, h => by
    simp only [expandBy, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro xs hxs; cases hxs
  | g :: gs, A, k, Af, yss, h => by
    simp only [expandBy] at h
    split at h
    · cases h
    · rename_i A₁ xs hn
      split at h
      · cases h
      · rename_i A₂ yss' hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        intro zs hzs
        rcases List.mem_cons.1 hzs with rfl | hzs
        · exact segNext_tmpl hn
        · exact expandBy_tmpl gs A₁ (k + xs.length) A₂ yss' hy zs hzs

/-! ## Hexadecimal -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A nonempty string of hexadecimal digits. -/
def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none else
    s.foldl (fun acc c => acc.bind fun a => (hexDigit? c).map (a * 16 + ·)) (some 0)

def hexWord? (s : String) : Option Word :=
  (hexNat? s).bind fun v => if v < 2 ^ 64 then some (BitVec.ofNat 64 v) else none

def hex2 (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[n / 16 % 16]!, d[n % 16]!]

def bytesHex (bs : List (BitVec 8)) : String := String.join (bs.map fun b => hex2 b.toNat)

/-- Pairs of hexadecimal digits as bytes. -/
def hexBytes? (s : String) : Option (List (BitVec 8)) :=
  let rec go : List Char → Option (List (BitVec 8))
    | [] => some []
    | a :: b :: t => do
      let x ← hexDigit? a
      let y ← hexDigit? b
      let r ← go t
      pure (BitVec.ofNat 8 (16 * x + y) :: r)
    | [_] => none
  go s.toList

/-! ## The plan: what the receiver reads -/

/-- A list field: comma-separated, `-` when empty. -/
def listStr (xs : List String) : String := if xs.isEmpty then "-" else ",".intercalate xs

def listOf? {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  if s == "-" then some [] else (s.splitOn ",").mapM f

def srcStr : Src → String
  | .reg r => s!"r{r.val}"
  | .mem a => s!"m{a.toHex}"

def src? (s : String) : Option Src :=
  match s.toList with
  | 'r' :: t => (String.ofList t).toNat?.bind fun r => if h : r < 32 then some (.reg ⟨r, h⟩) else none
  | 'm' :: t => (hexWord? (String.ofList t)).map .mem
  | _ => none

def width? : Nat → Option SWidth
  | 1 => some .sb | 2 => some .sh | 4 => some .sw | 8 => some .sd | _ => none

def known? (s : String) : Option (Reg × Word) :=
  match s.splitOn "=" with
  | [r, v] => (r.toNat?).bind fun r => if h : r < 32 then (hexWord? v).map ((⟨r, h⟩ : Reg), ·) else none
  | _ => none

def carry? (s : String) : Option (Word × SWidth) :=
  match s.splitOn ":" with
  | [a, w] => do
    let a ← hexWord? a
    let w ← (w.toNat?).bind width?
    pure (a, w)
  | _ => none

def dir? : Char → Option Bool
  | '0' => some false
  | '1' => some true
  | _ => none

/-- A segment as one line of the plan: every field of `Seg`, nothing else. -/
def segLine (i : Nat) (g : Seg) : String :=
  s!"seg {i} pc {g.pc.toHex} n {g.n} reps {g.reps} dirs {if g.dirs.isEmpty then "-" else String.ofList (g.dirs.map fun d => if d then '1' else '0')} known {listStr (g.known.map fun (r, v) => s!"{r.val}={v.toHex}")} srcs {listStr (g.srcs.map srcStr)} drop {listStr (g.drop.map (·.toHex))} nport {g.nport} carry {listStr (g.carry.map fun (a, w) => s!"{a.toHex}:{w.bytes}")}"

/-- A plan line back as its segment, checking that it is segment number `i`. -/
def segOfLine (i : Nat) (line : String) : Except String Seg :=
  let bad (what : String) : Except String Seg := .error s!"plan line {i}: {what}"
  match line.splitOn " " with
  | ["seg", j, "pc", pc, "n", n, "reps", reps, "dirs", dirs, "known", known, "srcs", srcs, "drop", drop,
      "nport", nport, "carry", carry] =>
    if j.toNat? != some i then bad s!"segment number {j}, expected {i}" else
    match hexWord? pc, n.toNat?, reps.toNat?,
        (if dirs == "-" then some [] else dirs.toList.mapM dir?), listOf? known? known, listOf? src? srcs,
        listOf? hexWord? drop, nport.toNat?, listOf? carry? carry with
    | some pc, some n, some reps, some dirs, some known, some srcs, some drop, some nport, some carry =>
      .ok { pc, n, dirs, reps, srcs, known, drop, nport, carry }
    | _, _, _, _, _, _, _, _, _ => bad "a field does not parse"
  | _ => bad "not a segment line"

/-- What the receiver reads from the plan: the ELF's SHA-256, the public output, the segments. -/
structure Hints where
  elf : String
  pub : List (BitVec 8)
  segs : List Seg

/-- The plan's text: `elf`, `output`, then the segments' lines. -/
def planText (h : Hints) : String :=
  "\n".intercalate ([s!"elf {h.elf}", s!"output {bytesHex h.pub}"] ++ (h.segs.zipIdx.map fun (g, i) => segLine i g)) ++ "\n"

def parsePlan (text : String) : Except String Hints := do
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  match lines with
  | l0 :: l1 :: rest =>
    let some elf := l0.dropPrefix? "elf " | throw "plan: the first line is not `elf <sha256>`"
    let some out := l1.dropPrefix? "output " | throw "plan: the second line is not `output <hex>`"
    let some pub := hexBytes? out.toString | throw "plan: the output is not hexadecimal bytes"
    let segs ← rest.zipIdx.mapM fun (l, i) => segOfLine i l
    pure ⟨elf.toString, pub, segs⟩
  | _ => throw "plan: fewer than two lines"

/-! ## The expansion: what the proof check reads -/

def avalStr : AVal → String
  | .const c => s!"c:{c.toHex}"
  | .out k q => s!"o:{k}:{q}"

/-- A segment's program: `none` for one with nothing to prove (no inputs, operations or outputs). -/
def progEmpty (p : Prog 64) : Bool := p.inputs == 0 && p.ops.isEmpty && p.outputs.isEmpty

/-- The expansion's text and its programs' files (`seg<i>.arxp` and its bytes, one per segment
whose program is not empty): per segment its region's size and its program (its first instance's
template, which is every instance's by `expandBy_tmpl`), per instance its segment, links and pins,
then the final state's port accesses. -/
def expansionFiles (segs : List Seg) (yss : List (List (Inst (Prog 64 × Nat)))) (Af : AState) :
    String × Array (String × ByteArray) := Id.run do
  let mut lines : Array String := #[]
  let mut files : Array (String × ByteArray) := #[]
  let mut k := 0
  for (g, xs, i) in (segs.zip yss).zipIdx.map fun ((g, xs), i) => (g, xs, i) do
    let prog := match xs.head? with
      | some x => if progEmpty x.tmpl.1 then none else some x.tmpl.1
      | none => none
    let file := s!"seg{i}.arxp"
    if let some p := prog then files := files.push (file, encode p)
    lines := lines.push s!"seg {i} n {g.n} reps {g.reps} prog {if prog.isSome then file else "none"}"
    for x in xs do
      lines := lines.push s!"inst {k} seg {i} links {listStr (x.links.map avalStr)} pins {listStr (x.pins.map fun (q, v) => s!"{q}={v.toHex}")}"
      k := k + 1
  for x in Af.acc do
    lines := lines.push s!"acc {avalStr x.key} {avalStr x.rd} {avalStr x.wr}"
  return ("\n".intercalate lines.toList ++ "\n", files)

/-- Write the expansion into `dir`. -/
def writeExpansion (dir : String) (segs : List Seg) (yss : List (List (Inst (Prog 64 × Nat)))) (Af : AState) :
    IO Unit := do
  IO.FS.createDirAll dir
  let (text, files) := expansionFiles segs yss Af
  for (f, b) in files do IO.FS.writeBinFile (dir ++ "/" ++ f) b
  IO.FS.writeFile (dir ++ "/insts.txt") text

#assert_std_axioms expandBy_expand expandReps_tmpl segNext_tmpl expandBy_tmpl

end RvLift.Arx.PlanFile
