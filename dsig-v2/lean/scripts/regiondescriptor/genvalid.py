"""Generates the schema-validity proof `wDescriptor_valid` of `WordWitness.lean`: the section from
`/-! ## The descriptor passes the schema validator -/` to the end of the file. The gate degrees
are read from Lean (`lake env lean` on a temporary helper file).

Usage: python3 lean/scripts/regiondescriptor/genvalid.py [--check]"""

import re
import sys

from common import RD, finish, index_once, lean_eval, usage

CHECK = usage(__doc__)
p = RD / "WordWitness.lean"
s = p.read_text()
wd=(RD / 'WordDescriptor.lean').read_text()
def glist(name):
    gl=wd[index_once(wd, f'def {name} : List EmitPolyGate :='):]
    gl=gl[gl.index('[')+1:gl.index(']')]
    return [g.strip() for g in gl.replace('\n',' ').split(',') if g.strip()]
wg=glist('wGatesW')
gates=wg
# degrees via lean
stdout=lean_eval('import Dsig.Compiler.RegionDescriptor.WordDescriptor\nopen Dsig.Compiler.RegionDescriptor Dsig.Ir\n#eval IO.println (String.intercalate " " (wGates.map fun g => toString (exprDegree g.expr)))\n')
lines=stdout.strip().split('\n')
if len(lines)!=1: sys.exit(stdout)
degs=lines[0].split()
if len(degs) != len(gates) + 30: sys.exit(f'{len(gates)} limb gates and 30 split and nibble gates but {len(degs)} degrees')
degs=degs[:len(gates)]
L=[]
names=[]
def prepro():
    # one validity fact per preprocessed value column (other than xi yi zi ip): all are selectors (< 2) or 32-bit constants
    cols=re.findall(r'\.preprocessedValues "(\w+)" \(wColVals c \(fun _ g => (\w+) g\)\)', wd)
    out=[];nm=[]
    for k,(col,fn) in enumerate(cols):
        out.append(f'  have p{k} := eq_true (wColVals_lt c (fun _ g => {fn} g) p61 (fun r _ => Nat.lt_trans (wpre_lt_{fn} c.gates[r]?) (by decide)))')
        nm.append(f'p{k},')
    return ('\n'.join(out),' '.join(nm))
for g,d in zip(gates,degs):
    t='"w"'
    tb='(wTable c)'
    L.append(f'theorem {g}_table : {g}.table = {t} := rfl')
    L.append(f'theorem {g}_valid : exprValidOn {tb} {g}.expr = true := rfl')
    L.append(f'theorem {g}_degree : exprDegree {g}.expr = {d} := rfl')
    names += [f'{g}_table',f'{g}_valid',f'{g}_degree']
pre=prepro()
sec='''/-! ## The descriptor passes the schema validator -/

theorem wColVals_lt (c : WCircuit) (f : Nat → Option WGate → Nat) (B : Nat)
    (h : ∀ r, r < wRows c → f r c.gates[r]? < B) : ∀ x ∈ wColVals c f, x < B := by
  intro x hx
  rw [wColVals_eq_map] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact h r (List.mem_range.mp hr)

section Valid
variable (c : WCircuit)

''' + '\n'.join(L) + '''

theorem wd_tables : (wDescriptor c).tables = [wTable c, rTable, nTable] := rfl
theorem wd_gates : (wDescriptor c).polyGates = wGates := rfl
theorem wd_pulls : (wDescriptor c).logupPulls = wPulls := rfl
theorem wd_buses : (wDescriptor c).linmemBuses = [] := rfl
theorem wd_bounds : (wDescriptor c).beforeBounds = [] := rfl
theorem wd_keccak : (wDescriptor c).keccakCalls = [] := rfl
theorem wd_find_w : findTable (wDescriptor c) "w" = some (wTable c) := rfl
theorem wd_find_r : findTable (wDescriptor c) "r" = some rTable := rfl
theorem wd_find_n : findTable (wDescriptor c) "n" = some nTable := rfl
theorem wTable_name : (wTable c).name = "w" := rfl
theorem wTable_logRows : (wTable c).logRows = rowsLog c.gates.length := rfl
theorem rTable_name : rTable.name = "r" := rfl
theorem rTable_logRows : rTable.logRows = 8 := rfl
theorem nTable_name : nTable.name = "n" := rfl
theorem nTable_logRows : nTable.logRows = 8 := rfl
theorem nhVals_ok : nhVals.length = 256 ∧ nhVals.all (fun x => decide (x < p61)) = true := by decide +kernel
theorem naVals_ok : naVals.length = 256 ∧ naVals.all (fun x => decide (x < p61)) = true := by decide +kernel
set_option linter.unusedSimpArgs false in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- The descriptor of a well-formed word circuit of at most `2 ^ 24` gates passes
`validateDescriptor`. -/
theorem wDescriptor_valid (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) :
    validateDescriptor (wDescriptor c) = .ok () := by
  have h1 := one_le_rowsLog c.gates.length
  have h2 := rowsLog_le c.gates.length 24 hfit (by decide)
  have hN := wRows_lt_p61 c hfit
  have h32 : (4294967296 : Nat) < p61 := by decide
  have hlen : ∀ f, (wColVals c f).length = 1 <<< rowsLog c.gates.length := wColVals_length c
  have v1 := eq_true (wColVals_lt c wxi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).1 hN))
  have v2 := eq_true (wColVals_lt c wyi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.1 hN))
  have v3 := eq_true (wColVals_lt c wzi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.2 hN))
  have v4 := eq_true (wColVals_lt c (wip c.gates.length c.nOut) p61
    (fun r _ => Nat.lt_of_le_of_lt (wip_le _ _ _ _) (by decide)))
PREPRO
  simp +decide [validateDescriptor, validateTable, wd_tables, wd_gates, wd_pulls, wd_buses, wd_bounds,
    wd_keccak, wd_find_w, wd_find_r, wd_find_n, wTable_name, wTable_logRows, rTable_name, rTable_logRows,
    nTable_name, nTable_logRows, nhVals_ok, naVals_ok,
    wTable, rTable, nTable, wDataCols, wLimbCols, wByteCols, wNibCols, wRanged, wScaled, wAndLimbs, nibs, xnC,
    ynC, anC, loB, hiB, rMultCols, nMultCols, EmitColumn.name, h1, h2, hlen, v1, v2, v3, v4, PRENAMES
    wGates, wGatesW, wSplitGates, wNibGates, splitGate, nibXGate, nibYGate, nibALoGate, nibAHiGate, nib4,
    wPulls, wWirePulls, wBytePulls, wScaledPulls, wNibPulls, wirePull, bytePull, scaledPull, nibPull,
    findColumn, tupleValidOn, affineValidOn,
    isUnitNumerator, GATELEMMAS]
  rfl

end Valid
'''
sec=sec.replace('PREPRO',pre[0]).replace('PRENAMES',pre[1]).replace('GATELEMMAS',', '.join(names))
w=s
i=index_once(w, '/-! ## The descriptor passes the schema validator -/')
finish(p, w[:i]+sec+'\nend Dsig.Compiler.RegionDescriptor\n', CHECK)
