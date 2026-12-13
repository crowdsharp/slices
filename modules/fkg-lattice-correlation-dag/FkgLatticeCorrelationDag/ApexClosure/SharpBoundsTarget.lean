import FkgLatticeCorrelationDag.Specs
import FkgLatticeCorrelationDag.TwoPointChebyshevMonotoneAdapter
import FkgLatticeCorrelationDag.SliceAndAverageMonotonicityAdapter
import FkgLatticeCorrelationDag.HarrisHypercubeInductionWitness
import FkgLatticeCorrelationDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x ≤ f y ∧ g x ≤ g y) →
    ((∑ x : Fin n → Bool, f x) * (∑ x : Fin n → Bool, g x)) ≤
      ((2 : ℝ) ^ n) * (∑ x : Fin n → Bool, f x * g x)

example : target_conjecture = FkgLatticeCorrelationDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  FkgLatticeCorrelationDag.ReductionGate.reduction_gate_ok
    FkgLatticeCorrelationDag.TwoPointChebyshevMonotoneAdapter.two_pt_chebyshev_ok
    FkgLatticeCorrelationDag.SliceAndAverageMonotonicityAdapter.slice_avg_mono_ok
    FkgLatticeCorrelationDag.HarrisHypercubeInductionWitness.harris_fkg_ind_ok

end SharpBounds
