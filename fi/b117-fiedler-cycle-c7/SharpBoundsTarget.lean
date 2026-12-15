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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b117-fiedler-cycle-c7/ (exclude .lake/) -/


namespace SharpBounds

/-- Fiedler Algebraic Connectivity λ₂(L(C_{7})) = 2(1 - cos(2π/7)) ≥ C (≈ 0.7530) (Exact second-smallest Laplacian eigenvalue of the 7-cycle C_7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 : ℝ) * (1 - Real.cos (2 * Real.pi / (7 : ℝ)))

theorem target_bound : target_pred (753 / 1000) := by
  unfold target_pred
  let t : ℝ := 2 * Real.pi / 224
  have hlo : (28049934 / 1000000000 : ℝ) ≤ t := by
    dsimp only [t]
    linarith only [Real.pi_gt_d20]
  have hhi : t ≤ (28049935 / 1000000000 : ℝ) := by
    dsimp only [t]
    linarith only [Real.pi_lt_d20]
  have ht : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 28049934 / 1000000000).trans hlo
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_nonneg ht]
    exact hhi.trans (by norm_num)
  have hcos := (abs_le.mp (Real.cos_bound ht1)).2
  rw [abs_of_nonneg ht] at hcos
  have hsq := pow_le_pow_left₀ (by norm_num) hlo 2
  have hpow := pow_le_pow_left₀ ht hhi 4
  have h0 : Real.cos (2 * Real.pi / 224) ≤ (999606634 / 1000000000 : ℝ) := by
    change Real.cos t ≤ _
    linarith only [hcos, hsq, hpow]
  have double (x U V : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2)
      (hx : Real.cos x ≤ U) (hV : 2 * U ^ 2 - 1 ≤ V) : Real.cos (2 * x) ≤ V := by
    have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hx1
    rw [Real.cos_two_mul]
    linarith only [pow_le_pow_left₀ h hx 2, hV]
  have h1 : Real.cos (2 * Real.pi / 112) ≤ (998426847 / 1000000000 : ℝ) := by
    rw [show (2 * Real.pi / 112) = 2 * (2 * Real.pi / 224) by ring]
    exact double _ _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h0 (by norm_num)
  have h2 : Real.cos (2 * Real.pi / 56) ≤ (993712339 / 1000000000 : ℝ) := by
    rw [show (2 * Real.pi / 56) = 2 * (2 * Real.pi / 112) by ring]
    exact double _ _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1 (by norm_num)
  have h3 : Real.cos (2 * Real.pi / 28) ≤ (974928427 / 1000000000 : ℝ) := by
    rw [show (2 * Real.pi / 28) = 2 * (2 * Real.pi / 56) by ring]
    exact double _ _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h2 (by norm_num)
  have h4 : Real.cos (2 * Real.pi / 14) ≤ (900970877 / 1000000000 : ℝ) := by
    rw [show (2 * Real.pi / 14) = 2 * (2 * Real.pi / 28) by ring]
    exact double _ _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h3 (by norm_num)
  have h5 : Real.cos (2 * Real.pi / 7) ≤ (623497044 / 1000000000 : ℝ) := by
    rw [show (2 * Real.pi / 7) = 2 * (2 * Real.pi / 14) by ring]
    exact double _ _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h4 (by norm_num)
  linarith only [h5]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
