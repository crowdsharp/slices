import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b74-markov-brothers-deg2/ (exclude .lake/) -/


namespace SharpBounds

/-- Degree-2 Markov brothers' inequality on `[-1, 1]`: `|2ax + b| ≤ C` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |a * x ^ 2 + b * x + c| ≤ 1) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |2 * a * x + b| ≤ C

theorem target_bound : target_pred (4) := by
  intro a b c h x hl hu
  have h₁ := abs_le.mp (h 1 (by norm_num) (by norm_num))
  have h₂ := abs_le.mp (h (-1) (by norm_num) (by norm_num))
  have h₀ := abs_le.mp (h 0 (by norm_num) (by norm_num))
  norm_num at h₁ h₂ h₀
  have hplus : -4 ≤ 2*a+b ∧ 2*a+b ≤ 4 := by
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₀.1,h₀.2]
  have hminus : -4 ≤ -2*a+b ∧ -2*a+b ≤ 4 := by
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₀.1,h₀.2]
  apply abs_le.mpr
  by_cases ha : 0≤a
  · have ht := mul_le_mul_of_nonneg_left hu ha
    have hb := mul_le_mul_of_nonneg_left hl ha
    constructor <;> nlinarith only [hplus.2,hminus.1,ht,hb]
  · have ha' : a≤0 := le_of_not_ge ha
    have ht := mul_le_mul_of_nonpos_left hu ha'
    have hb := mul_le_mul_of_nonpos_left hl ha'
    constructor <;> nlinarith only [hplus.1,hminus.2,ht,hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
