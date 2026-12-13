import Furstenberg23RigidityDag.Specs

open scoped Classical

namespace Furstenberg23RigidityDag.ContinuousIrrationalMeasureFurstenbergGate


theorem nonatomic_irrational_furst_gate_ok : Furstenberg23RigidityDag.Specs.ContinuousIrrationalMeasureFurstenbergGateSpec := by
  intro rational atomic continuous μ hp hs h2 h3 he
  rcases rational μ he with hz | ho
  · by_cases ha : ∃ x ∈ Set.Ico (0 : ℝ) 1, μ {x} ≠ 0
    · exact Or.inl (atomic μ hp hs h2 h3 he ha)
    · exact Or.inr (continuous μ hp hs h2 h3 (fun x hx => by
        by_contra hn
        exact ha ⟨x, hx, hn⟩) hz he)
  · exact Or.inl ho

end Furstenberg23RigidityDag.ContinuousIrrationalMeasureFurstenbergGate
