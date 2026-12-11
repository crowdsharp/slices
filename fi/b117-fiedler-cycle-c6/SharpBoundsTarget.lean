module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b117-fiedler-cycle-c6/ (exclude .lake/) -/


namespace SharpBounds

/-- Fiedler Algebraic Connectivity λ₂(L(C_{6})) = 2(1 - cos(2π/6)) ≥ C (≈ 1.0000) (Exact second-smallest Laplacian eigenvalue of the 6-cycle C_6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 : ℝ) * (1 - Real.cos (2 * Real.pi / (6 : ℝ)))

theorem target_bound : target_pred (999 / 1000) := by
  unfold target_pred
  let t : ℝ := 2 * Real.pi / 384
  have hL : (157079632679489661923 / 9600000000000000000000 : ℝ) ≤ t := by dsimp only [t]; linarith [Real.pi_gt_d20]
  have hU : t ≤ (314159265358979323847 / 19200000000000000000000 : ℝ) := by dsimp only [t]; linarith [Real.pi_lt_d20]
  have ht : 0 ≤ t := le_trans (by norm_num) hL
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht]; exact hU.trans (by norm_num)
  have hcos := (abs_le.mp (Real.cos_bound ht1)).2
  rw [abs_of_nonneg ht] at hcos
  have hsq := pow_le_pow_left₀ (by norm_num) hL 2
  have hpow := pow_le_pow_left₀ ht hU 4
  have h0 : Real.cos (2 * Real.pi / 384) ≤ (999866138656249223 / 1000000000000000000 : ℝ) := by
    change Real.cos t ≤ _
    linarith only [hcos, hsq, hpow]
  have hnon1 : 0 ≤ Real.cos (2 * Real.pi / 384) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow1 := pow_le_pow_left₀ hnon1 h0 2
  have h1 : Real.cos (2 * Real.pi / 192) ≤ (499732295231357797 / 500000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 192) = 2 * (2 * Real.pi / 384) by ring, Real.cos_two_mul]
    linarith only [hpow1]
  have hnon2 : 0 ≤ Real.cos (2 * Real.pi / 192) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow2 := pow_le_pow_left₀ hnon2 h1 2
  have h2 : Real.cos (2 * Real.pi / 96) ≤ (997858935177607607 / 1000000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 96) = 2 * (2 * Real.pi / 192) by ring, Real.cos_two_mul]
    linarith only [hpow2]
  have hnon3 : 0 ≤ Real.cos (2 * Real.pi / 96) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow3 := pow_le_pow_left₀ hnon3 h2 2
  have h3 : Real.cos (2 * Real.pi / 48) ≤ (991444909027577801 / 1000000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 48) = 2 * (2 * Real.pi / 96) by ring, Real.cos_two_mul]
    linarith only [hpow3]
  have hnon4 : 0 ≤ Real.cos (2 * Real.pi / 48) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow4 := pow_le_pow_left₀ hnon4 h3 2
  have h4 : Real.cos (2 * Real.pi / 24) ≤ (241481503818351011 / 250000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 24) = 2 * (2 * Real.pi / 48) by ring, Real.cos_two_mul]
    linarith only [hpow4]
  have hnon5 : 0 ≤ Real.cos (2 * Real.pi / 24) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow5 := pow_le_pow_left₀ hnon5 h4 2
  have h5 : Real.cos (2 * Real.pi / 12) ≤ (173205226792782553 / 200000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 12) = 2 * (2 * Real.pi / 24) by ring, Real.cos_two_mul]
    linarith only [hpow5]
  have hnon6 : 0 ≤ Real.cos (2 * Real.pi / 12) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpow6 := pow_le_pow_left₀ hnon6 h5 2
  have h6 : Real.cos (2 * Real.pi / 6) ≤ (250001264708480979 / 500000000000000000 : ℝ) := by
    rw [show (2 * Real.pi / 6) = 2 * (2 * Real.pi / 12) by ring, Real.cos_two_mul]
    linarith only [hpow6]
  linarith only [h6]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
