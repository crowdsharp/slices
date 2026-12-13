import FrankWolfeDag.Specs
import FrankWolfeDag.LmoConvexCombinationGapAdapter
import FrankWolfeDag.HarmonicStepFractionInequalityAdapter
import FrankWolfeDag.SuboptimalityHarmonicRecurrenceWitness
import FrankWolfeDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d m : ℕ) (C_f : ℝ) (atoms : Fin m → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x s : ℕ → (Fin d → ℝ)),
    1 ≤ m → 0 ≤ C_f →
    (∀ u v : Fin d → ℝ, f u + (∑ i : Fin d, g u i * (v i - u i)) ≤ f v) →
    (∀ (t : ℕ),
      let γ : ℝ := (2 : ℝ) / ((t : ℝ) + 2)
      (∃ j : Fin m, s t = atoms j) ∧
      (∀ j : Fin m, (∑ i : Fin d, g (x t) i * (s t i - x t i)) ≤ (∑ i : Fin d, g (x t) i * (atoms j i - x t i))) ∧
      (∀ i : Fin d, x (t + 1) i = (1 - γ) * x t i + γ * s t i) ∧
      f (x (t + 1)) ≤ f (x t) + γ * (∑ i : Fin d, g (x t) i * (s t i - x t i)) + (γ ^ 2 / 2) * C_f) →
    ∀ (w : Fin m → ℝ) (k : ℕ),
      (∀ j : Fin m, 0 ≤ w j) → (∑ j : Fin m, w j = 1) → 1 ≤ k →
      f (x k) - f (fun i => ∑ j : Fin m, w j * atoms j i) ≤ (2 * C_f) / ((k : ℝ) + 2)

example : target_conjecture = FrankWolfeDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  FrankWolfeDag.ReductionGate.reduction_gate_ok
    FrankWolfeDag.LmoConvexCombinationGapAdapter.lmo_convex_gap_ok
    FrankWolfeDag.SuboptimalityHarmonicRecurrenceWitness.subopt_harmonic_rec_ok

end SharpBounds
