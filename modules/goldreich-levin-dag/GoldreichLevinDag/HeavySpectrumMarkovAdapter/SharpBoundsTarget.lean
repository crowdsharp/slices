import GoldreichLevinDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace GoldreichLevinDag.HeavySpectrumMarkovAdapter
open GoldreichLevinDag.Specs
theorem heavy_spectrum_markov_ok : HeavySpectrumMarkovAdapterSpec := by
  intro n f τ hτ hf
  let S := Finset.univ.filter (fun x : Fin n → Bool => τ ≤ |f x|)
  change (S.card : ℝ) ≤ 1 / τ ^ 2
  apply (le_div_iff₀ (pow_pos hτ 2)).2
  calc
    (S.card : ℝ) * τ ^ 2 = ∑ x ∈ S, τ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (f x) ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have h := (sq_le_sq₀ hτ.le (abs_nonneg (f x))).2 (Finset.mem_filter.mp hx).2
      simpa only [sq_abs] using h
    _ ≤ ∑ x : Fin n → Bool, (f x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ => sq_nonneg (f x))
    _ ≤ 1 := hf
#print axioms heavy_spectrum_markov_ok
end GoldreichLevinDag.HeavySpectrumMarkovAdapter
