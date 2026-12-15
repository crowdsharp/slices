module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b117-fiedler-cycle-c11/ (exclude .lake/) -/


namespace SharpBounds

/-- Fiedler Algebraic Connectivity λ₂(L(C_{11})) = 2(1 - cos(2π/11)) ≥ C (≈ 0.3175) (Exact second-smallest Laplacian eigenvalue of the 11-cycle C_11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 : ℝ) * (1 - Real.cos (2 * Real.pi / (11 : ℝ)))

theorem target_bound : target_pred (317 / 1000) := by
  unfold target_pred
  let t : ℝ := 2 * Real.pi / 44
  have hlo : (14279 / 100000 : ℝ) ≤ t := by
    dsimp only [t]
    linarith only [Real.pi_gt_d20]
  have hhi : t ≤ (1428 / 10000 : ℝ) := by
    dsimp only [t]
    linarith only [Real.pi_lt_d20]
  have ht : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 14279 / 100000).trans hlo
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_nonneg ht]
    exact hhi.trans (by norm_num)
  have hcos := (abs_le.mp (Real.cos_bound ht1)).2
  rw [abs_of_nonneg ht] at hcos
  have hsq := pow_le_pow_left₀ (by norm_num) hlo 2
  have hpow := pow_le_pow_left₀ ht hhi 4
  have hquarter : Real.cos t ≤ (989828 / 1000000 : ℝ) := by
    linarith only [hcos, hsq, hpow]
  have hquarter_nonneg : 0 ≤ Real.cos t := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> dsimp only [t] <;> linarith [Real.pi_pos]
  have hhalf : Real.cos (2 * Real.pi / 22) ≤ (95952 / 100000 : ℝ) := by
    have h := pow_le_pow_left₀ hquarter_nonneg hquarter 2
    rw [show 2 * Real.pi / 22 = 2 * t by dsimp only [t]; ring, Real.cos_two_mul]
    linarith only [h]
  have hhalf_nonneg : 0 ≤ Real.cos (2 * Real.pi / 22) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h := pow_le_pow_left₀ hhalf_nonneg hhalf 2
  rw [show (2 * Real.pi / 11) = 2 * (2 * Real.pi / 22) by ring, Real.cos_two_mul]
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
