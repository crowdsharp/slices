/- CrowdSharp Constructive Sub-DAG Sink Module: `McdiarmidConcentrationDag.ApexClosure`
   Role: Top-level .olean assembly sink importing McdiarmidConcentrationDag building blocks to close summit-mcdiarmid-bounded-differences
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import McdiarmidConcentrationDag.Specs
import McdiarmidConcentrationDag.ProductMeasureTotalMassOneAdapter
import McdiarmidConcentrationDag.HoeffdingDiscreteCoordinateMgfWitness
import McdiarmidConcentrationDag.DoobMartingaleChernoffTailWitness
import McdiarmidConcentrationDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ) (p : (i : Fin n) → Fin (k i) → ℝ) (c : Fin n → ℝ)
    (f : ((i : Fin n) → Fin (k i)) → ℝ) (t : ℝ),
    (∀ (i : Fin n) (a : Fin (k i)), 0 ≤ p i a) →
    (∀ i : Fin n, ∑ a : Fin (k i), p i a = 1) →
    (∀ i : Fin n, 0 ≤ c i) →
    (0 < ∑ i : Fin n, (c i) ^ 2) →
    (∀ (i : Fin n) (x y : (j : Fin n) → Fin (k j)), (∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ c i) →
    0 ≤ t →
    let μ := ∑ x : ((i : Fin n) → Fin (k i)), (∏ i : Fin n, p i (x i)) * f x
    (∑ x ∈ Finset.univ.filter (fun x : ((i : Fin n) → Fin (k i)) => μ + t ≤ f x), (∏ i : Fin n, p i (x i))) ≤
      Real.exp ((-2 * t ^ 2) / (∑ i : Fin n, (c i) ^ 2))

theorem target_theorem : target_conjecture :=
  McdiarmidConcentrationDag.ReductionGate.reduction_gate_ok
    McdiarmidConcentrationDag.ProductMeasureTotalMassOneAdapter.product_measure_mass_one_ok
    McdiarmidConcentrationDag.HoeffdingDiscreteCoordinateMgfWitness.hoeffding_coord_mgf_ok
    McdiarmidConcentrationDag.DoobMartingaleChernoffTailWitness.doob_martingale_mcdiarmid_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
