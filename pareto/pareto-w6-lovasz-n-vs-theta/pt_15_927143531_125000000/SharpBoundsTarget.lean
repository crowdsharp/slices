import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-lovasz-n-vs-theta`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Odd Cycle n vs. Lovász Theta ϑ(C_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 2 ≤ y ∧ ∃ n ∈ ({5, 9, 15} : Finset ℕ), x ≤ (n : ℝ) ∧ (((n : ℝ) * Real.cos (Real.pi / (n : ℝ))) / (1 + Real.cos (Real.pi / (n : ℝ)))) ≤ y

theorem target_point : pareto_pred (15) (927143531/125000000) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 15, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], by norm_num, ?_⟩
  norm_num1
  let t : ℝ := 157079632679489661923/750000000000000000000
  let z : ℂ := (t : ℂ) * Complex.I
  have ht : 0 ≤ t := by norm_num [t]
  have hn : ‖z‖ = t := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_I, mul_one]
  have hz : ‖z‖ ≤ 1 := by rw [hn]; norm_num [t]
  have hseries := Complex.exp_bound hz (n := 10) (by norm_num)
  have hreal := (Complex.re_le_norm (Complex.exp z - ∑ k ∈ Finset.range 10, z^k / (Nat.factorial k : ℂ))).trans hseries
  rw [Complex.sub_re, Complex.re_sum, hn] at hreal
  simp only [z, Complex.exp_ofReal_mul_I_re] at hreal
  norm_num [t, Finset.sum_range_succ, Complex.div_natCast_re, mul_pow, pow_succ, Complex.mul_re, Complex.mul_im, Nat.factorial_succ] at hreal
  have hcos : Real.cos t ≤ (48907380037/50000000000:ℝ) := by
    dsimp only [t]
    linarith only [hreal]
  have harg : t ≤ Real.pi / (15:ℝ) := by
    dsimp only [t]
    linarith only [Real.pi_gt_d20]
  have harg' : Real.pi / (15:ℝ) ≤ Real.pi := by
    linarith only [Real.pi_pos]
  have hcos' := (Real.antitoneOn_cos
    ⟨ht, harg.trans harg'⟩
    ⟨ht.trans harg,harg'⟩ harg).trans hcos
  have hcpos : 0 < Real.cos (Real.pi / (15:ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  apply (div_le_iff₀ (by linarith only [hcpos])).2
  linarith only [hcos']

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
