module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b60-hellinger-tv-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Squared Hellinger vs. total variation upper bound: `(√p - √q)^2 + (√(1-p) - √(1-q))^2 ≤ C * |p - q|` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 ≤ C * |p - q|

theorem target_bound : target_pred (2) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      have hm := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hm]
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      have hm := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hm]
  intro p q hp hp' hq hq'
  have h₁ := h p q hp hq
  have h₂ := h (1 - p) (1 - q) (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
  rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg] at h₂
  linarith only [h₁, h₂]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
