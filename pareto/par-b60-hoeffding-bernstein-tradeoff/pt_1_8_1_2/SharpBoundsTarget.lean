import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b60-hoeffding-bernstein-tradeoff`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Hoeffding vs. Bernstein Variance-Range Trade-off (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ p t : ℝ, 0 ≤ p → p ≤ 1 → (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (c1 * t ^ 2)) ∧
  (∀ x : ℝ, 0 ≤ x → x < 3 → Real.exp x - 1 - x ≤ c2 * x ^ 2 / (1 - x / 3))

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem bernoulli_hoeffding (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p)*Real.exp (-t*p) + p*Real.exp (t*(1-p)) ≤ Real.exp ((1/8)*t^2) := by
  let q : Set.Icc (0:ℝ) 1 := ⟨p,hp0,hp1⟩
  let μ := ProbabilityTheory.bernoulliMeasure (1-p) (-p) q
  have ha : ∀ᵐ z ∂μ, id z ∈ Set.Icc (-p) (1-p) := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q
      (measurableSet_Icc.compl) (by simp) (by simp)
  have hm : ∫ z, id z ∂μ = 0 := by
    change ∫ z, id z ∂ProbabilityTheory.bernoulliMeasure (1-p) (-p) q = 0
    rw [integral_bernoulliMeasure]
    change p * (1-p) + (1-p) * (-p) = 0
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id)
    (measurable_id.aemeasurable ( μ := μ)) ha hm).mgf_le t
  simp only [mgf] at h
  change (∫ z, Real.exp (t * id z) ∂ProbabilityTheory.bernoulliMeasure (1-p) (-p) q) ≤ _ at h
  rw [integral_bernoulliMeasure] at h
  simp only [id_eq, smul_eq_mul, show (q : ℝ) = p from rfl,
    show 1-p-(-p)=1 by ring, nnnorm_one] at h
  have hnum : (((1 : ℝ≥0) / 2) ^ 2 : ℝ≥0) = 1/4 := by norm_num
  rw [hnum] at h
  push_cast at h
  convert h using 1 <;> ring

private theorem factorial_tail_lower (n : ℕ) : 2*3^n ≤ (n+2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,Nat.factorial_succ,pow_succ]
    calc
      (2: ℕ) * (3^n * 3) = 3 * (2*3^n) := by ring
      _ ≤ (n+2+1) * (n+2).factorial :=
        Nat.mul_le_mul (by omega) ih

private theorem bernstein_exponential_bound (x : ℝ) (hx : 0 ≤ x) (h3 : x < 3) :
    Real.exp x - 1 - x ≤ (1/2)*x^2/(1-x/3) := by
  have hx3 : 0 ≤ x/3 := by positivity
  have hlt : x/3 < 1 := by linarith
  let f := fun n : ℕ => x^n / (n.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial x
  have hg : Summable (fun n : ℕ => (x^2/2)*(x/3)^n) :=
    (summable_geometric_of_lt_one hx3 hlt).mul_left _
  have hsplit := hf.sum_add_tsum_nat_add 2
  have he : Real.exp x - 1 - x = ∑' n : ℕ, f (n+2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    change (∑' n : ℕ, f n) - 1 - x = _
    norm_num [f,Finset.sum_range_succ] at hsplit
    linarith
  rw [he]
  calc
    _ ≤ ∑' n : ℕ, (x^2/2)*(x/3)^n := by
      apply Summable.tsum_le_tsum _ (hf.comp_injective (fun _ _ h => Nat.add_right_cancel h)) hg
      intro n
      have hd : (2:ℝ)*3^n ≤ ((n+2).factorial : ℝ) := by
        exact_mod_cast factorial_tail_lower n
      calc
        f (n+2) ≤ x^(n+2) / (2*3^n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd
        _ = (x^2/2)*(x/3)^n := by rw [pow_add,div_pow]; ring
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hx3 hlt]
      ring

theorem target_point : pareto_pred (1/8) (1/2) := by
  exact ⟨by norm_num, by norm_num, bernoulli_hoeffding, bernstein_exponential_bound⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
