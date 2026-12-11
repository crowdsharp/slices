module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vo/b58-von-neumann-qubit-max/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Maximum Qubit von Neumann Entropy:
    for `r ∈ [0, 1)`, `-(1+r)/2 log((1+r)/2) - (1-r)/2 log((1-r)/2) ≤ C` (exact `log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    -(((1 + r) / 2) * Real.log ((1 + r) / 2) + ((1 - r) / 2) * Real.log ((1 - r) / 2)) ≤ C

theorem target_bound : target_pred (173287 / 250000) := by
  unfold target_pred
  have entropy (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ 173287 / 250000 := by
    have hq : 0 < 1 - p := sub_pos.mpr hp'
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp)
    have h₂ := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hq)
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [Real.log_div (by norm_num) hp.ne', hlog] at h₁
    rw [Real.log_div (by norm_num) hq.ne', hlog] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hq.le
    rw [show p * ((1 / 2) / p - 1) = 1 / 2 - p by field_simp [hp.ne'] <;> ring] at h₃
    rw [show (1 - p) * ((1 / 2) / (1 - p) - 1) = 1 / 2 - (1 - p) by field_simp [hq.ne'] <;> ring] at h₄
    nlinarith only [h₃, h₄, Real.log_two_lt_d9]
  intro r hr hr'
  have h := entropy ((1 + r) / 2) (by linarith only [hr]) (by linarith only [hr'])
  rw [show 1 - (1 + r) / 2 = (1 - r) / 2 by ring] at h
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
