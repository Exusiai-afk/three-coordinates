import Results
open Lean Threshold

-- Fail on any extra assumption, including sorryAx.
set_option maxHeartbeats 0 in
run_cmd do
  let standard := [`propext,`Classical.choice,`Quot.sound]
  let kernel := [`Threshold.line,`Threshold.plane,`Threshold.upper,`Threshold.raise_ratio,
    `Threshold.square_grid,`Threshold.sharp,`Threshold.sound,
    `Threshold.Local.table_of_good,`Threshold.Local.rule_sound,`Threshold.Local.exclude]
  let finite := [`Threshold.witnesses,`Threshold.interval,`Threshold.endpoint,
    `Threshold.transfer,`Threshold.at_least_three,`Threshold.four,
    `Threshold.small_no,`Threshold.min_dimension,`Threshold.first_arity]
  for decl in kernel ++ finite do
    let allowed := if finite.contains decl then
        `Lean.ofReduceBool :: `Lean.trustCompiler :: standard
      else standard
    for ax in (← collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#check @Threshold.interval
#check @Threshold.endpoint
#check @Threshold.first_arity
#check @Threshold.min_dimension
#print axioms Threshold.sharp
#print axioms Threshold.Local.exclude
#print axioms Threshold.interval
#print axioms Threshold.first_arity
#print axioms Threshold.min_dimension
