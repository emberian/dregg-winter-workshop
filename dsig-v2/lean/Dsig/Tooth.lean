/-- A named, kernel-checked counterexample to a weakened certificate condition. -/
macro doc:(docComment)? "#tooth " name:ident " : " claim:term " := " proof:term : command =>
  `($[$doc:docComment]? theorem $name : $claim := $proof)
