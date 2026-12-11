/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b41-nagell-cyclotomic-deg4-square-witness-11/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Unique Positive Square Root y ≤ C Solving Nagell's Cyclotomic Equation 1 + x + x² + x³ + x⁴ = y² (x ≥ 2) (`min{y >= 2 : exists x >= 2, 1 + x + x^2 + x^3 + x^4 = y^2} <= C  (25 -> sharp 11 at x = 3)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 = y ^ 2 ∧ (y : ℝ) ≤ C

theorem target_bound : target_pred 11 := by
  exact ⟨3,11,by decide,by decide,by decide,by norm_num⟩

theorem coefficient_floor (C : ℝ) (h : target_pred C) : 11 ≤ C := by
  obtain ⟨x,y,hx,hy,he,hC⟩ := h
  by_contra! hc
  have hlt : (y:ℝ) < 11 := hC.trans_lt hc
  have hnat : y < 11 := by exact_mod_cast hlt
  have hy' : y ≤ 10 := by omega
  have hx' : x ≤ 3 := by
    by_contra! hx'
    have hxx : (4:ℕ)^4 ≤ x^4 := Nat.pow_le_pow_left (by omega) _
    have hyy : y^2 ≤ (10:ℕ)^2 := Nat.pow_le_pow_left hy' _
    norm_num at hxx hyy
    omega
  interval_cases x <;> interval_cases y <;> norm_num at he

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
