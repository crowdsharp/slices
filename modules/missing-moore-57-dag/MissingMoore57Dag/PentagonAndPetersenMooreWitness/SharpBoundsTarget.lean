import MissingMoore57Dag.Specs

namespace MissingMoore57Dag.PentagonAndPetersenMooreWitness
open Specs

private def pentagon (a b : Fin 5) : Bool :=
  decide ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)

/-- Two 5-cycles in the standard drawing, with the inner cycle traversed in steps of two. -/
private def petersen (a b : Fin 10) : Bool :=
  if a.val / 5 = b.val / 5 then
    let step := if a.val < 5 then 1 else 2
    decide ((a.val % 5 + step) % 5 = b.val % 5 ∨
      (b.val % 5 + step) % 5 = a.val % 5)
  else decide (a.val % 5 = b.val % 5)

private theorem pentagon_ok : IsMooreGirth5 5 2 pentagon :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem petersen_ok : IsMooreGirth5 10 3 petersen :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem pentagon_petersen_moore_ok : PentagonAndPetersenMooreWitnessSpec :=
  ⟨⟨pentagon,pentagon_ok⟩,⟨petersen,petersen_ok⟩⟩

#print axioms pentagon_petersen_moore_ok
end MissingMoore57Dag.PentagonAndPetersenMooreWitness
