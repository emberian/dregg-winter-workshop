"""Generates the schema-validity proof `wDescriptor_valid` of `WordWitness.lean`: the section from
`/-! ## The descriptor passes the schema validator -/` to the end of the file. Column bounds come from
`WordDescriptor`. The verified trie checker handles the closed schema.

Usage: python3 lean/scripts/regiondescriptor/genvalid.py [--check]"""

import re

from common import RD, finish, index_once, usage

CHECK = usage(__doc__)
p = RD / "WordWitness.lean"
s = p.read_text()
wd = (RD / "WordDescriptor.lean").read_text()


def prepro():
    # Other than xi, yi, zi and ip, preprocessed columns are selectors
    # or 32-bit constants, with one value bound per column.
    functions = re.findall(r'\.preprocessedValues "\w+" \(wColVals c \(fun _ g => (\w+) g\)\)', wd)
    facts = [
        f"  have p{k} := eq_true (wColVals_lt c (fun _ g => {fn} g) p61 (fun r _ => Nat.lt_trans (wpre_lt_{fn} c.gates[r]?) (by decide)))"
        for k, fn in enumerate(functions)
    ]
    return "\n".join(facts), ", ".join(f"p{k}" for k in range(len(facts)))


pre = prepro()
sec = '''/-! ## The descriptor passes the schema validator -/

theorem wColVals_lt (c : WCircuit) (f : Nat → Option WGate → Nat) (B : Nat)
    (h : ∀ r, r < wRows c → f r c.gates[r]? < B) : ∀ x ∈ wColVals c f, x < B := by
  intro x hx
  rw [wColVals_eq_map] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact h r (List.mem_range.mp hr)

section Valid
variable (c : WCircuit)

theorem wd_tables : (wDescriptor c).tables = [wTable c, rTable, nTable] := rfl

open Dsig.Ir.ValidateFast in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- The descriptor of a well-formed word circuit of at most `2 ^ 24` gates passes
`validateDescriptor`. -/
theorem wDescriptor_valid (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) :
    validateDescriptor (wDescriptor c) = .ok () := by
  have h1 := one_le_rowsLog c.gates.length
  have h2 := rowsLog_le c.gates.length 24 hfit (by decide)
  have hN := wRows_lt_p61 c hfit
  have hlen : ∀ f, (wColVals c f).length = 1 <<< rowsLog c.gates.length := wColVals_length c
  have v1 := eq_true (wColVals_lt c wxi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).1 hN))
  have v2 := eq_true (wColVals_lt c wyi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.1 hN))
  have v3 := eq_true (wColVals_lt c wzi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.2 hN))
  have v4 := eq_true (wColVals_lt c (wip c.gates.length c.nOut) p61
    (fun r _ => Nat.lt_of_le_of_lt (wip_le _ _ _ _) (by decide)))
PREPRO
  -- Prove the only part that depends on circuit data separately. The
  -- remaining schema sees just the column names through the verified trie.
  have ht : fastValidateTable (wTable c) =
      ByteTrie.insertAll ByteTrie.empty ((wTable c).columns.map EmitColumn.name) := by
    unfold fastValidateTable
    apply if_pos
    simp +decide [wTable, wDataCols, wLimbCols, wByteCols, wNibCols, wRanged, wAndLimbs, nibs, xnC,
      ynC, anC, loB, hiB, EmitColumn.name, h1, h2, hlen, v1, v2, v3, v4, PRENAMES]
  apply validateDescriptor_of_fastValidate
  simp only [fastValidateDescriptor, wd_tables, fastValidateTables, ht]
  rfl

end Valid
'''
sec = sec.replace('PREPRO', pre[0]).replace('PRENAMES', pre[1])
i = index_once(s, '/-! ## The descriptor passes the schema validator -/')
finish(p, s[:i] + sec + '\nend Dsig.Compiler.RegionDescriptor\n', CHECK)
