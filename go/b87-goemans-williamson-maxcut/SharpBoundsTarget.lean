/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under go/b87-goemans-williamson-maxcut/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Taylor

open scoped Classical

namespace CrowdSharpGW
private noncomputable def cosTaylor (x : ℝ) : ℝ :=
    ((1 : ℝ) / 1) * x ^ 0 +
    ((-1 : ℝ) / 2) * x ^ 2 +
    ((1 : ℝ) / 24) * x ^ 4 +
    ((-1 : ℝ) / 720) * x ^ 6 +
    ((1 : ℝ) / 40320) * x ^ 8 +
    ((-1 : ℝ) / 3628800) * x ^ 10 +
    ((1 : ℝ) / 479001600) * x ^ 12 +
    ((-1 : ℝ) / 87178291200) * x ^ 14 +
    ((1 : ℝ) / 20922789888000) * x ^ 16 +
    ((-1 : ℝ) / 6402373705728000) * x ^ 18 +
    ((1 : ℝ) / 2432902008176640000) * x ^ 20 +
    ((-1 : ℝ) / 1124000727777607680000) * x ^ 22 +
    ((1 : ℝ) / 620448401733239439360000) * x ^ 24 +
    ((-1 : ℝ) / 403291461126605635584000000) * x ^ 26

private theorem cosDerivAtZero (m : ℕ) :
    iteratedDeriv m Real.cos 0 = if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) else 0 := by
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    have he : m = 2 * (m / 2) := by omega
    conv_lhs => rw [he]
    simp
  · rw [if_neg hm]
    have he : m = 2 * (m / 2) + 1 := by omega
    conv_lhs => rw [he]
    simp [Real.iteratedDeriv_odd_cos]

private theorem cosTaylorError (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ (13 : ℝ) / 4) :
    |Real.cos x - cosTaylor x| ≤ x ^ 28 / (10888869450418352160768000000 : ℝ) := by
  let I : Set ℝ := Set.Icc 0 (13 / 4)
  have hI : (0 : ℝ) < 13 / 4 := by norm_num
  have hz : (0 : ℝ) ∈ Set.Icc 0 (13 / 4) := ⟨le_rfl, hI.le⟩
  have hd (y : ℝ) (hy : y ∈ I) : ‖iteratedDerivWithin 28 Real.cos I y‖ ≤ (1 : ℝ) := by
    dsimp only [I] at hy ⊢
    rw [Real.iteratedDerivWithin_cos_Icc _ hI hy, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one 28 y
  have hf : ContDiffOn ℝ (27 + 1 : ℕ) Real.cos I := Real.contDiff_cos.contDiffOn
  have hh := taylor_mean_remainder_bound (n := 27) hf (show x ∈ I from ⟨hx, hu⟩) hd
  have hsum : taylorWithinEval Real.cos 27 I 0 x = cosTaylor x := by
    rw [taylor_within_apply]
    simp only [I, Real.iteratedDerivWithin_cos_Icc _ hI hz, cosDerivAtZero,
      sub_zero, smul_eq_mul]
    norm_num [Finset.sum_range_succ, Nat.factorial, cosTaylor] <;> ring
  rw [hsum, Real.norm_eq_abs] at hh
  norm_num [Nat.factorial] at hh ⊢
  exact hh

private noncomputable def sinTaylor (x : ℝ) : ℝ :=
    ((1 : ℝ) / 1) * x ^ 1 +
    ((-1 : ℝ) / 6) * x ^ 3 +
    ((1 : ℝ) / 120) * x ^ 5 +
    ((-1 : ℝ) / 5040) * x ^ 7 +
    ((1 : ℝ) / 362880) * x ^ 9 +
    ((-1 : ℝ) / 39916800) * x ^ 11 +
    ((1 : ℝ) / 6227020800) * x ^ 13 +
    ((-1 : ℝ) / 1307674368000) * x ^ 15 +
    ((1 : ℝ) / 355687428096000) * x ^ 17 +
    ((-1 : ℝ) / 121645100408832000) * x ^ 19 +
    ((1 : ℝ) / 51090942171709440000) * x ^ 21 +
    ((-1 : ℝ) / 25852016738884976640000) * x ^ 23 +
    ((1 : ℝ) / 15511210043330985984000000) * x ^ 25 +
    ((-1 : ℝ) / 10888869450418352160768000000) * x ^ 27

private theorem sinDerivAtZero (m : ℕ) :
    iteratedDeriv m Real.sin 0 = if m % 2 = 0 then 0 else (-1 : ℝ) ^ (m / 2) := by
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    have he : m = 2 * (m / 2) := by omega
    conv_lhs => rw [he]
    simp
  · rw [if_neg hm]
    have he : m = 2 * (m / 2) + 1 := by omega
    conv_lhs => rw [he]
    simp [Real.iteratedDeriv_odd_sin]

private theorem sinTaylorError (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ (13 : ℝ) / 4) :
    |Real.sin x - sinTaylor x| ≤ x ^ 28 / (10888869450418352160768000000 : ℝ) := by
  let I : Set ℝ := Set.Icc 0 (13 / 4)
  have hI : (0 : ℝ) < 13 / 4 := by norm_num
  have hz : (0 : ℝ) ∈ Set.Icc 0 (13 / 4) := ⟨le_rfl, hI.le⟩
  have hd (y : ℝ) (hy : y ∈ I) : ‖iteratedDerivWithin 28 Real.sin I y‖ ≤ (1 : ℝ) := by
    dsimp only [I] at hy ⊢
    rw [Real.iteratedDerivWithin_sin_Icc _ hI hy, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one 28 y
  have hf : ContDiffOn ℝ (27 + 1 : ℕ) Real.sin I := Real.contDiff_sin.contDiffOn
  have hh := taylor_mean_remainder_bound (n := 27) hf (show x ∈ I from ⟨hx, hu⟩) hd
  have hsum : taylorWithinEval Real.sin 27 I 0 x = sinTaylor x := by
    rw [taylor_within_apply]
    simp only [I, Real.iteratedDerivWithin_sin_Icc _ hI hz, sinDerivAtZero,
      sub_zero, smul_eq_mul]
    norm_num [Finset.sum_range_succ, Nat.factorial, sinTaylor] <;> ring
  rw [hsum, Real.norm_eq_abs] at hh
  norm_num [Nat.factorial] at hh ⊢
  exact hh

private theorem squareDeficit (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs (n := 2)
  rw [sq_abs, sq_abs] at hsq
  have he := Real.cos_two_mul' (x := x / 2)
  rw [show 2 * (x / 2) = x by ring] at he
  nlinarith only [he, hsq, Real.sin_sq_add_cos_sq (x / 2)]

private theorem convexCos : ConvexOn ℝ (Set.Icc (Real.pi / 2) Real.pi) Real.cos := by
  have hderiv : deriv Real.cos = fun x => -Real.sin x := funext fun x => Real.deriv_cos (x := x)
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _) Real.differentiable_cos.differentiableOn
  · rw [hderiv]
    exact Real.differentiable_sin.neg.differentiableOn
  · intro x hx
    change 0 ≤ deriv (deriv Real.cos) x
    rw [hderiv]
    change 0 ≤ deriv (-Real.sin) x
    rw [(Real.hasDerivAt_sin x).neg.deriv]
    exact neg_nonneg.mpr
      (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith only [hx.2, Real.pi_pos]))

private theorem tangentCos {a x : ℝ} (ha : a ∈ Set.Icc (Real.pi / 2) Real.pi)
    (hx : x ∈ Set.Icc (Real.pi / 2) Real.pi) :
    Real.cos a - Real.sin a * (x - a) ≤ Real.cos x := by
  rcases lt_trichotomy a x with h | rfl | h
  · have hs := convexCos.le_slope_of_hasDerivAt ha hx h (Real.hasDerivAt_cos a)
    rw [slope_def_field] at hs
    have h' := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith only [h']
  · simp
  · have hs := convexCos.slope_le_of_hasDerivAt hx ha h (Real.hasDerivAt_cos a)
    rw [slope_def_field] at hs
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith only [h']

theorem gw_lower (x : ℝ) (hx : 0 < x) (hxpi : x ≤ Real.pi) :
    (0.87856720578485 : ℝ) * (1 - Real.cos x) ≤ (2 / Real.pi) * x := by
  have hp : Real.pi ≤ 3.14159265358979323847 := Real.pi_lt_d20.le
  have hpl : 3.14159265358979323846 ≤ Real.pi := Real.pi_gt_d20.le
  let P : ℝ := 2.7601002793785968562204355995631795
  have hP : (0.87856720578485 : ℝ) * 3.14159265358979323847 = P := by norm_num [P]
  have hPpos : 0 ≤ P := by norm_num [P]
  have upper : P * (1 - Real.cos x) ≤ 2 * x := by
    by_cases hsmall : x ≤ 7 / 5
    · have hsq := squareDeficit x
      calc
        _ ≤ P * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left hsq hPpos
        _ = x * (P * (x / 2)) := by ring
        _ ≤ x * 2 := mul_le_mul_of_nonneg_left (by norm_num [P]; linarith only [hsmall]) hx.le
        _ = _ := by ring
    by_cases hmid : x ≤ Real.pi / 2
    · have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (show -(Real.pi / 2) ≤ x by linarith only [hx, Real.pi_pos]) hmid
      calc
        _ ≤ P * 1 := mul_le_mul_of_nonneg_left (by linarith only [hc]) hPpos
        _ ≤ _ := by norm_num [P]; linarith only [hsmall]
    let a : ℝ := 2.3311223704144226
    have ha : a ∈ Set.Icc (Real.pi / 2) Real.pi := by
      constructor <;> norm_num [a] <;> linarith only [hp, hpl]
    have hxa : x ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨le_of_not_ge hmid, hxpi⟩
    have hcErr := cosTaylorError a (by norm_num [a]) (by norm_num [a])
    have hsErr := sinTaylorError a (by norm_num [a]) (by norm_num [a])
    have hc : (-0.68915773664516444 : ℝ) ≤ Real.cos a := by
      calc
        _ ≤ cosTaylor a - a ^ 28 / 10888869450418352160768000000 := by norm_num [a,cosTaylor]
        _ ≤ _ := by linarith only [(abs_le.mp hcErr).1]
    obtain ⟨hsl, hsu⟩ : (0.72461135377670847 : ℝ) ≤ Real.sin a ∧
        Real.sin a ≤ (0.72461135377670850 : ℝ) := by
      constructor
      · calc
          _ ≤ sinTaylor a - a ^ 28 / 10888869450418352160768000000 := by norm_num [a,sinTaylor]
          _ ≤ _ := by linarith only [(abs_le.mp hsErr).1]
      · calc
          _ ≤ sinTaylor a + a ^ 28 / 10888869450418352160768000000 := by linarith only [(abs_le.mp hsErr).2]
          _ ≤ _ := by norm_num [a,sinTaylor]
    have htan := tangentCos ha hxa
    have hb0 : P * (1 - Real.cos a) ≤ 2 * a - 0.000000000000005 := by
      norm_num [P, a]
      linarith only [hc]
    have hb1 : |P * Real.sin a - 2| ≤ (0.000000000000005 : ℝ) := by
      rw [abs_le]
      constructor <;> norm_num [P] <;> linarith only [hsl, hsu]
    have hb2 : |x - a| ≤ 1 := by
      rw [abs_le]
      constructor <;> norm_num [a] <;> linarith only [hmid, hp, hpl, hxpi]
    have herr : (P * Real.sin a - 2) * (x - a) ≤ (0.000000000000005 : ℝ) := by
      calc
        _ ≤ |(P * Real.sin a - 2) * (x - a)| := le_abs_self _
        _ = |P * Real.sin a - 2| * |x - a| := abs_mul _ _
        _ ≤ ((0.000000000000005 : ℝ)) * 1 :=
          mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have ht := mul_le_mul_of_nonneg_left (show 1 - Real.cos x ≤
      1 - Real.cos a + Real.sin a * (x - a) by linarith only [htan]) hPpos
    calc
      _ ≤ P * (1 - Real.cos a + Real.sin a * (x - a)) := ht
      _ = P * (1 - Real.cos a) + 2 * (x - a) + (P * Real.sin a - 2) * (x - a) := by ring
      _ ≤ (2 * a - 0.000000000000005) + 2 * (x - a) + 0.000000000000005 :=
        add_le_add (add_le_add hb0 le_rfl) herr
      _ = _ := by ring
  rw [show 2 / Real.pi * x = (2 * x) / Real.pi by ring]
  apply (le_div_iff₀ Real.pi_pos).2
  calc
    (0.87856720578485 : ℝ) * (1 - Real.cos x) * Real.pi =
        ((0.87856720578485 : ℝ) * Real.pi) * (1 - Real.cos x) := by ring
    _ ≤ ((0.87856720578485 : ℝ) * 3.14159265358979323847) *
          (1 - Real.cos x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
        (sub_nonneg.mpr (Real.cos_le_one x))
    _ ≤ _ := hP.symm ▸ upper
end CrowdSharpGW


namespace SharpBounds

/-- Goemans–Williamson MAX-CUT SDP approximation ratio `0.878567 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
    C ≤ (2 / Real.pi) * (θ / (1 - Real.cos θ))

theorem target_bound : target_pred (0.87856720578485) := by
  intro θ hθ
  have hp : 0 < 1 - Real.cos θ :=
    sub_pos.mpr (by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hθ.2.le hθ.1)
  rw [show 2 / Real.pi * (θ / (1 - Real.cos θ)) = (2 / Real.pi * θ) / (1 - Real.cos θ) by ring]
  exact (le_div_iff₀ hp).2 (CrowdSharpGW.gw_lower θ hθ.1 hθ.2.le)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
