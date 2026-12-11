/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b51-maxcut-gw-ratio/ (exclude .lake/) -/

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Goemans–Williamson MAX-CUT SDP Ratio `α_GW`:
    for all `θ ∈ (0, π]`, `C · (1 - cos θ) ≤ (2 / π) · θ` (sharp `α_GW ≈ 0.8785672`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → C * (1 - Real.cos θ) ≤ (2 / Real.pi) * θ

private def center : ℝ := 2.33112237040862

private theorem center_values :
    -0.68915773664097 ≤ Real.cos center ∧
      0.72461135378069 ≤ Real.sin center ∧ Real.sin center ≤ 0.72461135378073 := by
  let z : ℂ := (center : ℂ) * Complex.I
  let P : ℂ := ∑ j ∈ Finset.range 28, z ^ j / j.factorial
  have hz : ‖z‖ = center := by simp [z, Real.norm_eq_abs, abs_of_nonneg (by norm_num [center] : 0 ≤ center)]
  have hbound : ‖Complex.exp z - P‖ ≤ 0.000000000000001 := by
    refine (Complex.exp_bound' (x := z) (n := 28) (by rw [hz]; norm_num [center])).trans ?_
    rw [hz]
    norm_num [center, Nat.factorial]
  have hre : -0.689157736640969 ≤ P.re := by
    dsimp [P, z]
    simp only [Complex.re_sum, Complex.div_natCast_re, mul_pow, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    norm_num [center, Finset.sum_range_succ, Nat.factorial]
  have him : 0.724611353780691 ≤ P.im ∧ P.im ≤ 0.724611353780729 := by
    dsimp [P, z]
    simp only [Complex.im_sum, Complex.div_natCast_im, mul_pow, ← Complex.ofReal_pow,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    norm_num [center, Finset.sum_range_succ, Nat.factorial]
  have heRe := (Complex.abs_re_le_norm (Complex.exp z - P)).trans hbound
  have heIm := (Complex.abs_im_le_norm (Complex.exp z - P)).trans hbound
  simp only [z, Complex.sub_re, Complex.exp_ofReal_mul_I_re] at heRe
  simp only [z, Complex.sub_im, Complex.exp_ofReal_mul_I_im] at heIm
  have hRe := abs_le.mp heRe
  have hIm := abs_le.mp heIm
  constructor
  · linarith only [hre, hRe.1]
  · constructor <;> linarith only [him.1, him.2, hIm.1, hIm.2]

private theorem near_zero (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ Real.pi / 2) :
    1 - Real.cos x ≤ 2 / Real.pi * x := by
  let t : ℝ := x / (Real.pi / 2)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity : 0 < Real.pi / 2)).2 hxp
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have h0 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    exact ⟨by linarith [Real.pi_pos], by positivity⟩
  have h1 : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have h := hc.2 h0 h1 (sub_nonneg.mpr ht₁) ht₀ (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.cos_zero, Real.cos_pi_div_two, mul_one, add_zero] at h
  have ht : t * (Real.pi / 2) = x := div_mul_cancel₀ _ (by positivity : (Real.pi / 2) ≠ 0)
  rw [ht] at h
  have hrepr : t = 2 / Real.pi * x := by dsimp [t]; ring
  rw [hrepr] at h
  linarith

private theorem cos_support (x : ℝ) (hlo : Real.pi / 2 ≤ x) (hhi : x ≤ Real.pi) :
    Real.cos center - Real.sin center * (x - center) ≤ Real.cos x := by
  have hc : ConvexOn ℝ (Set.Icc (Real.pi / 2) Real.pi) Real.cos := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · exact Real.differentiable_cos.differentiableOn
    · rw [Real.deriv_cos']
      exact Real.differentiable_sin.neg.differentiableOn
    · intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_cos']
      change 0 ≤ deriv (-Real.sin) y
      rw [(Real.hasDerivAt_sin y).neg.deriv]
      exact neg_nonneg.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le hy.1 (by linarith [hy.2, Real.pi_pos]))
  have hz : center ∈ Set.Icc (Real.pi / 2) Real.pi :=
    ⟨by unfold center; linarith [Real.pi_lt_d20], by unfold center; linarith [Real.pi_gt_d20]⟩
  rcases lt_trichotomy x center with hlt | rfl | hgt
  · have h := hc.slope_le_of_hasDerivAt ⟨hlo, hhi⟩ hz hlt (Real.hasDerivAt_cos center)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h
    linarith only [h]
  · simp
  · have h := hc.le_slope_of_hasDerivAt hz ⟨hlo, hhi⟩ hgt (Real.hasDerivAt_cos center)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h
    linarith only [h]

theorem target_bound : target_pred 0.87856720578 := by
  intro x hx hπ
  let c : ℝ := 0.87856720578
  change c * (1 - Real.cos x) ≤ 2 / Real.pi * x
  by_cases hsmall : x ≤ Real.pi / 2
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one x)) (by norm_num [c])).trans
      (near_zero x hx.le hsmall)
  · let a : ℝ := 0.63661977236758134
    have ha : a ≤ 2 / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      unfold a
      linarith [Real.pi_lt_d20]
    have h0 : 0.0000000000080 ≤ a * center - c * (1 - Real.cos center) := by
      have hc := center_values.1
      unfold a center c at ⊢
      unfold center at hc
      linarith only [hc]
    have hd : |a - c * Real.sin center| ≤ 0.00000000000005 := by
      unfold a c
      exact abs_le.mpr ⟨by linarith only [center_values.2.2], by linarith only [center_values.2.1]⟩
    have hx0 : |x - center| ≤ 2 := by
      unfold center
      exact abs_le.mpr ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩
    have hErr : |(a - c * Real.sin center) * (x - center)| ≤ 0.0000000000001 := by
      rw [abs_mul]
      have h := mul_le_mul hd hx0 (abs_nonneg _) (by norm_num : 0 ≤ (0.00000000000005 : ℝ))
      norm_num at h ⊢
      exact h
    have he := (abs_le.mp hErr).1
    calc
      c * (1 - Real.cos x) ≤ c * (1 - (Real.cos center - Real.sin center * (x - center))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (cos_support x (le_of_not_ge hsmall) hπ) _)
          (by norm_num [c])
      _ = a * x - ((a * center - c * (1 - Real.cos center)) +
          (a - c * Real.sin center) * (x - center)) := by ring
      _ ≤ a * x := sub_le_self _ ((by norm_num : (0 : ℝ) ≤ 0.0000000000080 + -0.0000000000001).trans
        (add_le_add h0 he))
      _ ≤ 2 / Real.pi * x := mul_le_mul_of_nonneg_right ha hx.le

#print axioms target_bound

end SharpBounds
