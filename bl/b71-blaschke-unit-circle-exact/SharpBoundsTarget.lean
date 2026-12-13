import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bl/b71-blaschke-unit-circle-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Blaschke factor unimodularity on the unit circle: `‖a‖ < 1 ∧ ‖z‖ = 1 → C ≤ ‖(z - a) / (1 - starRingEnd ℂ a * z)‖` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a z : ℂ, ‖a‖ < 1 → ‖z‖ = 1 → C ≤ ‖(z - a) / (1 - starRingEnd ℂ a * z)‖

private theorem blaschke_norm_identity (a z : ℂ) :
    ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
    map_mul, one_mul,
    Complex.normSq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem blaschke_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  change ‖(1 : ℂ)‖ = ‖star a * z‖ at he
  rw [Complex.norm_mul, Complex.star_def, Complex.norm_conj] at he
  have hOne : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
  rw [hOne] at he
  have := mul_le_of_le_one_right (norm_nonneg a) hz
  linarith

theorem target_bound : target_pred (1) := by
  intro a z ha hz
  have h := blaschke_norm_identity a z
  rw [hz] at h
  norm_num at h
  rw [Complex.norm_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr (blaschke_den_ne_zero ha hz.le))).mpr
  rw [one_mul]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - starRingEnd ℂ a * z)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
