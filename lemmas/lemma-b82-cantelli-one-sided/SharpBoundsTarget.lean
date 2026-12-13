import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Cantelli Sharp One-Sided Tail Inequality: Sharpens Chebyshev's 1/k² bound for one-sided risk tails. -/
noncomputable def lemma_b82_cantelli_one_sided_spec : Prop :=
  ∀ (n : ℕ) (X : Fin n → ℝ) (k : ℝ), 0 < n → 0 < k → (∑ i, X i) = 0 → (∑ i, (X i) ^ 2) = (n : ℝ) → (((Finset.univ.filter (fun i => k ≤ X i)).card : ℝ) / (n : ℝ)) ≤ 1 / (1 + k ^ 2)

theorem target_lemma : lemma_b82_cantelli_one_sided_spec := by
  classical
  intro n X k hn hk hmean hvar
  let s : Finset (Fin n) := Finset.univ.filter fun i => k ≤ X i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < 1/k := by positivity
  have htail : (s.card : ℝ) * (k+1/k)^2 ≤ ∑ i : Fin n, (X i+1/k)^2 := by
    calc
      _ = ∑ _ ∈ s, (k+1/k)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (X i+1/k)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hx : k ≤ X i := (Finset.mem_filter.mp hi).2
        exact (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith only [hx])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have htotal : (∑ i : Fin n, (X i+1/k)^2) = (n : ℝ)*(1+(1/k)^2) := by
    calc
      _ = ∑ i : Fin n, ((X i)^2 + (2*(1/k))*X i + (1/k)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hmean,hvar]
        simp [nsmul_eq_mul]
        ring
  have hA : (k+1/k)^2*k^2 = (1+k^2)^2 := by
    field_simp [hk.ne'] <;> ring
  have hB : (1+(1/k)^2)*k^2 = 1+k^2 := by
    field_simp [hk.ne'] <;> ring
  have hmul : ((s.card : ℝ)*(1+k^2))*(1+k^2) ≤ (n : ℝ)*(1+k^2) := by
    calc
      _ = ((s.card : ℝ)*(k+1/k)^2)*k^2 := by simp only [mul_assoc,hA]; ring
      _ ≤ ((n : ℝ)*(1+(1/k)^2))*k^2 :=
        mul_le_mul_of_nonneg_right (htail.trans_eq htotal) (sq_nonneg _)
      _ = _ := by rw [mul_assoc,hB]
  change (s.card : ℝ)/(n : ℝ) ≤ 1/(1+k^2)
  apply (div_le_div_iff₀ hn' (by positivity)).2
  simpa only [one_mul] using le_of_mul_le_mul_right hmul (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
