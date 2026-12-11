/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b34-euler-gamma-harmonic-defect-monotone-bounds/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Sharp Harmonic-Logarithmic Sandwich Width: 1 / (2(n + 1)) < H_n − ln n − γ < 1 / (2n) Leading Coefficient C = 2 (`For all n >= 1, (sum_{k=1}^n 1/k - log(n + 1)) + 1 / (C * (n + 1)) < sum_{k=1}^{n+1} 1/k - log(n + 2) + 1 / (C * (n + 1))? Use exact log(1 + 1/n) > 1/(n + 1/C) (C = 2)!`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) + 1 / C) < Real.log (1 + 1 / (n : ℝ))

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := 1/(2*(n:ℝ)+1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x < 1 := by
    dsimp [x]
    apply (div_lt_iff₀ (by positivity)).2
    linarith only [hp]
  have hl := Real.sum_range_le_log_div hx.le hx₁ 2
  have hr : (1+x)/(1-x) = 1 + 1/(n:ℝ) := by
    dsimp [x]
    have h₂ : 2*(n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hp.ne', h₂]
    ring
  rw [hr] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hx₃ : 0 < x^3 := by positivity
  have he : (1:ℝ)/((n:ℝ)+1/2) = 2*x := by
    dsimp [x]
    field_simp
    <;> ring
  rw [he]
  simp only [one_div]
  linarith only [hl,hx₃]

#print axioms target_bound

end SharpBounds
