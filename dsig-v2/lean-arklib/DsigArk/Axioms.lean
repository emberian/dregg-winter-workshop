import DsigArk.JL

/-! The axioms of the bridge and of its corollaries, as the kernel reports them, pinned: none of
them depends on `sorryAx`, `Lean.ofReduceBool` or an axiom of this development. -/

/-- info: 'DsigArk.fieldP_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.fieldP_prime

/-- info: 'DsigArk.Johnson.arkList_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.Johnson.arkList_johnson

/-- info: 'DsigArk.JL.arkMca_eq_mcaError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.arkMca_eq_mcaError

/-- info: 'DsigArk.JL.arkMca_le_jlCodeMca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.arkMca_le_jlCodeMca

/-- info: 'DsigArk.JL.arkModel_DKT26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.arkModel_DKT26

/-- info: 'DsigArk.JL.shippedJL_rbr_ark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.shippedJL_rbr_ark

/-- info: 'DsigArk.JL.shippedJL_qrom_ark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.shippedJL_qrom_ark

/-- info: 'DsigArk.JL.shippedJL_rom_ark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.shippedJL_rom_ark

/-- info: 'DsigArk.JL.shippedPairsJL_rbr_ark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.shippedPairsJL_rbr_ark

/-- info: 'DsigArk.JL.shippedPairsJL_qrom_ark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DsigArk.JL.shippedPairsJL_qrom_ark
