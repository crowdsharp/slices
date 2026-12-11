import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b72-padic-ultrametric-2-3`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: p-Adic Ultrametric Valuation Frontier: p = 2 (c₁) vs. p = 3 (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    c1 * min (padicValNat 2 a : ℝ) (padicValNat 2 b : ℝ) ≤ (padicValNat 2 (a + b) : ℝ) ∧
    c2 * min (padicValNat 3 a : ℝ) (padicValNat 3 b : ℝ) ≤ (padicValNat 3 (a + b) : ℝ)

theorem target_point : pareto_pred (1) (1) := by
  intro a b ha hb
  have hne : a + b ≠ 0 := by omega
  have h (p : ℕ) (hp : p ≠ 1) :
      min (padicValNat p a) (padicValNat p b) ≤ padicValNat p (a + b) := by
    simp only [Nat.padicValNat_def]
    apply (Nat.pow_dvd_iff_le_multiplicity hp hne).mp
    exact dvd_add
      ((pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd p a))
      ((pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd p b))
  simpa only [one_mul, ← Nat.cast_min, Nat.cast_le] using
    And.intro (h 2 (by decide)) (h 3 (by decide))

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
