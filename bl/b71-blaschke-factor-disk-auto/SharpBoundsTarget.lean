import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bl/b71-blaschke-factor-disk-auto/ (exclude .lake/) -/


namespace SharpBounds

/-- Blaschke factor unit-disk automorphism bound: `‖a‖ < 1 ∧ ‖z‖ ≤ 1 → ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a z : ℂ, ‖a‖ < 1 → ‖z‖ ≤ 1 →
    ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ ≤ C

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
  refine ⟨zero_lt_one, ?_⟩
  intro a z ha hz
  have h := blaschke_norm_identity a z
  have hnonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_nonneg
    · nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha.le)]
    · nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  rw [Complex.norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (blaschke_den_ne_zero ha hz))).mpr
  rw [one_mul]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - starRingEnd ℂ a * z)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
