import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b149-lovasz-theta-c21/ (exclude .lake/) -/


namespace SharpBounds

/-- Lovász Theta Capacity Bound ϑ(C_21) (odd cycle C_21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((21 : ℝ) * Real.cos (Real.pi / (21 : ℝ))) / (1 + Real.cos (Real.pi / (21 : ℝ))) ≤ C

theorem target_bound : target_pred (10441032529/1000000000) := by
  unfold target_pred
  let t : ℝ := 157079632679489661923/1050000000000000000000
  let z : ℂ := (t : ℂ) * Complex.I
  have ht : 0 ≤ t := by norm_num [t]
  have hn : ‖z‖ = t := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_I, mul_one]
  have hz : ‖z‖ ≤ 1 := by rw [hn]; norm_num [t]
  have hseries := Complex.exp_bound hz (n := 10) (by norm_num)
  have hreal := (Complex.re_le_norm (Complex.exp z - ∑ k ∈ Finset.range 10, z^k / (Nat.factorial k : ℂ))).trans hseries
  rw [Complex.sub_re, Complex.re_sum, hn] at hreal
  simp only [z, Complex.exp_ofReal_mul_I_re] at hreal
  norm_num [t, Finset.sum_range_succ, Complex.div_natCast_re, mul_pow, pow_succ, Complex.mul_re, Complex.mul_im, Nat.factorial_succ] at hreal
  have hcos : Real.cos t ≤ (98883082623/100000000000:ℝ) := by
    dsimp only [t]
    linarith only [hreal]
  have harg : t ≤ Real.pi / (21:ℝ) := by
    dsimp only [t]
    linarith only [Real.pi_gt_d20]
  have harg' : Real.pi / (21:ℝ) ≤ Real.pi := by
    linarith only [Real.pi_pos]
  have hcos' := (Real.antitoneOn_cos
    ⟨ht, harg.trans harg'⟩
    ⟨ht.trans harg,harg'⟩ harg).trans hcos
  have hcpos : 0 < Real.cos (Real.pi / (21:ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  apply (div_le_iff₀ (by linarith only [hcpos])).2
  linarith only [hcos']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
