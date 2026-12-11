/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b45-mixed-cubic-minimal-abs-discriminant-23/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimal Absolute Cubic Field Discriminant min_{f Irreducible Cubic} |disc(f)| ≤ C (23 = |disc(x³ − x − 1)|) (`min{|disc(x^3 + a*x^2 + b*x + c)| : irreducible cubic in [-5,5]^3} <= C  (31 -> sharp 23)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a ∈ Finset.Icc (-5 : ℤ) 5, ∃ b ∈ Finset.Icc (-5 : ℤ) 5, ∃ c ∈ Finset.Icc (-5 : ℤ) 5, (∀ r ∈ Finset.Icc (-10 : ℤ) 10, r ^ 3 + a * r ^ 2 + b * r + c ≠ 0) ∧ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c < 0 ∧ |((a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c : ℤ) : ℝ)| ≤ C

theorem target_bound : target_pred 23 := by
  refine ⟨0,by decide,-1,by decide,-1,by decide,?_,by decide,by norm_num⟩
  intro r hr
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.1 hr
  interval_cases r <;> decide

#print axioms target_bound

end SharpBounds
