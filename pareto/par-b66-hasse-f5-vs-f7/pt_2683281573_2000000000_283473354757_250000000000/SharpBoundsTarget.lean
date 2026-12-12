import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b66-hasse-f5-vs-f7`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Hasse–Weil Bound Frontier for y² = x³ + x + 1: 𝔽₅ (c₁) vs. 𝔽₇ (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (|((((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter (fun pt => pt.2^2 = pt.1^3 + pt.1 + 1)).card + 1 : ℕ) : ℝ) - 6| ≤ c1 * Real.sqrt 5) ∧
  (|((((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter (fun pt => pt.2^2 = pt.1^3 + pt.1 + 1)).card + 1 : ℕ) : ℝ) - 8| ≤ c2 * Real.sqrt 7)

theorem target_point : pareto_pred (1.3416407865) (1.133893419028) := by
  unfold pareto_pred
  have h5 : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      (fun pt => pt.2 ^ 2 = pt.1 ^ 3 + pt.1 + 1)).card = 8 := by decide
  have h7 : ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun pt => pt.2 ^ 2 = pt.1 ^ 3 + pt.1 + 1)).card = 4 := by decide
  rw [h5, h7]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hs : (3 : ℝ) / 1.3416407865 ≤ Real.sqrt 5 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have ht := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.3416407865)).1 hs
    rw [mul_comm] at ht
    convert ht using 1 <;> norm_num
  · have hs : (3 : ℝ) / 1.133893419028 ≤ Real.sqrt 7 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have ht := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.133893419028)).1 hs
    rw [mul_comm] at ht
    convert ht using 1 <;> norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
