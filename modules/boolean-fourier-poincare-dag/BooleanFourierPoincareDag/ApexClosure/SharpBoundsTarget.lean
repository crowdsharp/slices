import BooleanFourierPoincareDag.Specs
import BooleanFourierPoincareDag.WalshFourierParsevalIdentityWitness
import BooleanFourierPoincareDag.TotalInfluenceFourierSpectrumWitness
import BooleanFourierPoincareDag.VarianceFromParsevalPoincareAdapter
import BooleanFourierPoincareDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    let f_hat : Finset (Fin n) → ℝ := fun S =>
      ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool),
        f x * (∏ i ∈ S, (if x i then (-1 : ℝ) else 1))
    let mean := ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), f x
    let var := (((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), (f x - mean) ^ 2)
    let inf := ∑ i : Fin n, ((1 : ℝ) / ((2 : ℝ) ^ (n + 2))) *
      ∑ x : (Fin n → Bool), (f x - f (fun j => if j = i then !(x j) else x j)) ^ 2
    (∑ S : Finset (Fin n), (f_hat S) ^ 2 = ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), (f x) ^ 2) ∧
    (inf = ∑ S : Finset (Fin n), (S.card : ℝ) * ((f_hat S) ^ 2)) ∧
    (var ≤ inf)

example : target_conjecture = BooleanFourierPoincareDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  BooleanFourierPoincareDag.ReductionGate.reduction_gate_ok
    BooleanFourierPoincareDag.WalshFourierParsevalIdentityWitness.walsh_parseval_ok
    BooleanFourierPoincareDag.TotalInfluenceFourierSpectrumWitness.influence_fourier_ok
    BooleanFourierPoincareDag.VarianceFromParsevalPoincareAdapter.variance_poincare_ok

end SharpBounds
