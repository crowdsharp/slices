module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kl/b60-kl-bernoulli-chi2-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- KL ≤ χ² bound for binary distributions: `D_KL(p || q) ≤ C * (p - q)^2 / (q * (1 - q))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ C * (p - q) ^ 2 / (q * (1 - q))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro p q hp hp' hq hq'
  have hp₁ : 0 < 1 - p := sub_pos.mpr hp'
  have hq₁ : 0 < 1 - q := sub_pos.mpr hq'
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp₁ hq₁)) hp₁.le
  calc
    _ ≤ p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) := add_le_add h₁ h₂
    _ = _ := by field_simp [ne_of_gt hq, ne_of_gt hq₁] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
