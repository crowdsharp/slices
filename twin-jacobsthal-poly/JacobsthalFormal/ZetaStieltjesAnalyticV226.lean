import JacobsthalFormal.ZetaSecondOrderContinuationV225
import JacobsthalFormal.MertensWeightedConstantBoundsV225

/-! Closed-form derivatives of `zetaEulerApprox2 N` at `s = 1`, exact Laurent
identifications `deriv zetaPoleRemoved 1 = Real.eulerMascheroniConstant` and
`deriv (deriv zetaPoleRemoved) 1 = -2 * stieltjesGamma1`, convergence of the
classical Stieltjes sequence `∑_{k=1}^M (log k)/k - (log M)^2/2 -> stieltjesGamma1`
with `O(N^(-3/2))` trapezoidal rate, kernel-checked `N = 256` enclosures for
`gamma` and `gamma_1`, and the tightened 3-decimal bracket `-1.3343 < D = E_w < -1.3320`. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 300000
namespace JacobsthalFormal
open JacobsthalLean Set Filter
open scoped BigOperators Topology

noncomputable section

theorem hasDerivAt_nat_cpow_neg {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((k : ℕ) : ℂ) ^ (-z))
      (-((Real.log (k : ℝ) : ℝ) : ℂ) * ((k : ℕ) : ℂ) ^ (-s)) s := by
  have hkC : ((k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : Complex.log ((k : ℕ) : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hkR]
  have heq : (fun z : ℂ => ((k : ℕ) : ℂ) ^ (-z)) =
      (fun z : ℂ => Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-z))) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero hkC, hlog]
  rw [heq]
  have hd := (Complex.hasDerivAt_exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-s))).comp s
    (((hasDerivAt_id s).neg).const_mul ((Real.log (k : ℝ) : ℝ) : ℂ))
  convert hd using 1
  rw [Complex.cpow_def_of_ne_zero hkC, hlog]
  ring

theorem hasDerivAt_nat_cpow_one_sub {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((k : ℕ) : ℂ) ^ ((1 : ℂ) - z))
      (-((Real.log (k : ℝ) : ℝ) : ℂ) * ((k : ℕ) : ℂ) ^ ((1 : ℂ) - s)) s := by
  have h := (hasDerivAt_nat_cpow_neg hk (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  simp only [id_eq] at h
  convert h using 1
  · funext z
    congr 1
    ring
  · have he : -(s - 1) = (1 : ℂ) - s := by ring
    rw [he]
    ring

def zetaEulerApprox2DerivFormula (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) -
    (s - 1) * (∑ n ∈ Finset.range N, ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) -
    ((Real.log (N + 1 : ℝ) : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) - s) +
    ((1 / 2 : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) -
    ((s - 1) / 2) * (((Real.log (N + 1 : ℝ) : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))

private theorem hasDerivAt_dirichlet_sum (N : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.range N, ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))) s := by
  induction N with
  | zero =>
    simpa using hasDerivAt_const s (0 : ℂ)
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hterm := hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s
    have h := ih.add hterm
    convert h using 1
    push_cast
    ring

private theorem hasDerivAt_weighted_dirichlet_sum (N : ℕ) (s : ℂ) :
    HasDerivAt
      (fun z : ℂ => ∑ n ∈ Finset.range N,
        ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.range N,
        (((Real.log (n + 1 : ℝ))^2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))) s := by
  induction N with
  | zero =>
    simpa using hasDerivAt_const s (0 : ℂ)
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hterm := (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s).const_mul
      ((Real.log (N + 1 : ℝ) : ℝ) : ℂ)
    have h := ih.add hterm
    convert h using 1
    push_cast
    ring

theorem zetaEulerApprox2_hasDerivAt (N : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerApprox2 N) (zetaEulerApprox2DerivFormula N s) s := by
  have heq : zetaEulerApprox2 N = fun z : ℂ =>
      (z - 1) * (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z)) +
        ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) - z) + ((z - 1) / 2) * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
    funext z
    simpa only [Nat.cast_add, Nat.cast_one] using zetaEulerCell2_partial_sum N z
  rw [heq]
  have hd1 := ((hasDerivAt_id s).sub_const 1).mul (hasDerivAt_dirichlet_sum N s)
  have hd2 := hasDerivAt_nat_cpow_one_sub (by omega : 1 ≤ N + 1) s
  have hd3 := (((hasDerivAt_id s).sub_const 1).div_const 2).mul
    (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s)
  have h := (hd1.add hd2).add hd3
  simp only [id_eq] at h
  convert h using 1
  unfold zetaEulerApprox2DerivFormula
  push_cast
  ring

theorem zetaEulerApprox2_deriv_eq (N : ℕ) (s : ℂ) :
    deriv (zetaEulerApprox2 N) s = zetaEulerApprox2DerivFormula N s :=
  (zetaEulerApprox2_hasDerivAt N s).deriv

private theorem harmonic_sum_eq (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ)⁻¹) = ((harmonic N : ℝ) : ℂ) := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    ring

/-- Closed-form identity: `G_N'(1)` equals the midpoint Euler--Mascheroni approximant `eulerMidSeq (N+1)`. -/
theorem zetaEulerApprox2_deriv_one (N : ℕ) :
    deriv (zetaEulerApprox2 N) 1 = ((eulerMidSeq (N + 1) : ℝ) : ℂ) := by
  rw [zetaEulerApprox2_deriv_eq]
  unfold zetaEulerApprox2DerivFormula eulerMidSeq
  simp only [sub_self, zero_mul, sub_zero, Complex.cpow_zero, mul_one, zero_div]
  have hsum : (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) = ((harmonic N : ℝ) : ℂ) := by
    rw [← harmonic_sum_eq N]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.cpow_neg, Complex.cpow_one]
  rw [hsum, Complex.cpow_neg, Complex.cpow_one, harmonic_succ]
  have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
  have hN1R : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hN1 ⊢
  field_simp [hN1, hN1R]
  ring

/-- Exact complex identification `G'(1) = gamma` for `zetaPoleRemoved`. -/
private theorem inv_nat_sub_one_tendsto_zero (C : ℝ) :
    Tendsto (fun M : ℕ => C * (((M - 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun M : ℕ => ((M - 1 : ℕ) : ℝ)) atTop atTop :=
    hcast.comp (tendsto_sub_atTop_nat 1)
  have hi : Tendsto (fun M : ℕ => (((M - 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  simpa only [mul_zero] using hi.const_mul C

private theorem rpow_three_halves_ge_self {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hkR (by norm_num : (1 : ℝ) ≤ 3 / 2)

theorem tendsto_eulerMidSeq : Tendsto eulerMidSeq atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ht : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ))) atTop (𝓝 0) := by
    have hi : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm] using
      hi.const_mul (1 / 2 : ℝ)
  simpa only [eulerMidSeq, sub_zero] using Real.tendsto_harmonic_sub_log.sub ht

theorem zetaPoleRemoved_deriv_one :
    deriv zetaPoleRemoved 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have hlim_mid : Tendsto (fun M : ℕ => ((eulerMidSeq M : ℝ) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_eulerMidSeq
  have hconv : Tendsto (fun M : ℕ => ((eulerMidSeq M : ℝ) : ℂ)) atTop
      (𝓝 (deriv zetaPoleRemoved 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (inv_nat_sub_one_tendsto_zero (5 / 24))
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM1 : 1 ≤ M - 1 := by omega
    have herr := zetaPoleRemoved_deriv_one_approx2_error hM1
    rw [zetaEulerApprox2_deriv_one, Nat.sub_add_cancel (by omega : 1 ≤ M), norm_sub_rev] at herr
    have hrp := rpow_three_halves_ge_self hM1
    have hk_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM1
    exact herr.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith : 24 * ((M - 1 : ℕ) : ℝ) ≤ 24 * ((M - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))).trans_eq (by ring))
  exact tendsto_nhds_unique hconv hlim_mid

theorem eulerMascheroni_gammaMid_error {N : ℕ} (hN : 1 ≤ N) :
    |Real.eulerMascheroniConstant - eulerMidSeq (N + 1)| ≤ 5 / (24 * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := zetaPoleRemoved_deriv_one_approx2_error hN
  rw [zetaPoleRemoved_deriv_one, zetaEulerApprox2_deriv_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Classical Stieltjes sequence `gamma_{1,M} = sum_{k=1}^M (log k)/k - (log M)^2 / 2`. -/
def stieltjesGamma1Seq (M : ℕ) : ℝ :=
  (∑ n ∈ Finset.range M, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) - (Real.log (M : ℝ))^2 / 2

/-- Trapezoidal Stieltjes approximant `gamma_1^mid(M) = gamma_{1,M} - (log M)/(2M)`. -/
def stieltjesGamma1Mid (M : ℕ) : ℝ :=
  stieltjesGamma1Seq M - Real.log (M : ℝ) / (2 * (M : ℝ))

/-- First Stieltjes constant `gamma_1 = -Re(G''(1)) / 2`. -/
def stieltjesGamma1 : ℝ :=
  -(deriv (deriv zetaPoleRemoved) 1).re / 2

/-- Exact closed-form evaluation `G_N''(1) = -2 * stieltjesGamma1Mid (N + 1)`. -/
theorem zetaEulerApprox2_second_deriv_one (N : ℕ) :
    deriv (deriv (zetaEulerApprox2 N)) 1 = ((-2 * stieltjesGamma1Mid (N + 1) : ℝ) : ℂ) := by
  rw [show deriv (zetaEulerApprox2 N) = zetaEulerApprox2DerivFormula N from
    funext (zetaEulerApprox2_deriv_eq N)]
  unfold zetaEulerApprox2DerivFormula
  have hd1 := hasDerivAt_dirichlet_sum N 1
  have hd2 := ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul (hasDerivAt_weighted_dirichlet_sum N 1)
  have hd3 := (hasDerivAt_nat_cpow_one_sub (by omega : 1 ≤ N + 1) 1).const_mul
    ((Real.log (N + 1 : ℝ) : ℝ) : ℂ)
  have hd4 := (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) 1).const_mul ((1 / 2 : ℝ) : ℂ)
  have hd5 := (((hasDerivAt_id (1 : ℂ)).sub_const 1).div_const 2).mul
    ((hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) 1).const_mul ((Real.log (N + 1 : ℝ) : ℝ) : ℂ))
  have hd := (((hd1.sub hd2).sub hd3).add hd4).sub hd5
  simp only [id_eq] at hd
  rw [hd.deriv]
  simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul, Complex.cpow_zero]
  have hsum_cast : (∑ n ∈ Finset.range N,
      ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) =
      ((∑ n ∈ Finset.range N, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.cpow_neg, Complex.cpow_one, div_eq_mul_inv]

  rw [hsum_cast, Complex.cpow_neg, Complex.cpow_one]
  unfold stieltjesGamma1Mid stieltjesGamma1Seq
  rw [Finset.sum_range_succ]
  have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
  have hN1R : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hN1 ⊢
  field_simp [hN1, hN1R]
  ring

theorem zetaPoleRemoved_second_deriv_one :
    deriv (deriv zetaPoleRemoved) 1 = ((-2 * stieltjesGamma1 : ℝ) : ℂ) := by
  have him_lim : Tendsto (fun _ : ℕ => |(deriv (deriv zetaPoleRemoved) 1).im|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
      (inv_nat_sub_one_tendsto_zero (5 / 3))
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM1 : 1 ≤ M - 1 := by omega
    have herr := zetaPoleRemoved_second_deriv_one_approx2_error hM1
    have him_le := Complex.abs_im_le_abs
      (deriv (deriv zetaPoleRemoved) 1 - deriv (deriv (zetaEulerApprox2 (M - 1))) 1)
    rw [zetaEulerApprox2_second_deriv_one] at herr
    rw [Complex.sub_im, zetaEulerApprox2_second_deriv_one, Complex.ofReal_im, sub_zero] at him_le
    change |(deriv (deriv zetaPoleRemoved) 1).im| ≤ ‖deriv (deriv zetaPoleRemoved) 1 -
      ((-2 * stieltjesGamma1Mid (M - 1 + 1) : ℝ) : ℂ)‖ at him_le
    have hrp := rpow_three_halves_ge_self hM1
    have hk_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM1
    exact (him_le.trans herr).trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith : 3 * ((M - 1 : ℕ) : ℝ) ≤ 3 * ((M - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))).trans_eq (by ring))
  have him_abs0 : |(deriv (deriv zetaPoleRemoved) 1).im| = 0 :=
    tendsto_nhds_unique tendsto_const_nhds him_lim
  have him_zero : (deriv (deriv zetaPoleRemoved) 1).im = 0 := by
    have hle : |(deriv (deriv zetaPoleRemoved) 1).im| ≤ 0 := by linarith [him_abs0]
    have hbd := abs_le.mp hle
    linarith
  apply Complex.ext
  · simp only [stieltjesGamma1, Complex.ofReal_re]
    ring
  · simp [him_zero]

/-- Explicit `O(N^(-3/2))` error bound for the trapezoidal Stieltjes approximant. -/
theorem stieltjesGamma1_mid_error {N : ℕ} (hN : 1 ≤ N) :
    |stieltjesGamma1 - stieltjesGamma1Mid (N + 1)| ≤ 5 / (6 * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := zetaPoleRemoved_second_deriv_one_approx2_error hN
  rw [zetaPoleRemoved_second_deriv_one, zetaEulerApprox2_second_deriv_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show -2 * stieltjesGamma1 - -2 * stieltjesGamma1Mid (N + 1) =
      (-2 : ℝ) * (stieltjesGamma1 - stieltjesGamma1Mid (N + 1)) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at h
  have hid : 5 / (3 * (N : ℝ) ^ (3 / 2 : ℝ)) =
      2 * (5 / (6 * (N : ℝ) ^ (3 / 2 : ℝ))) := by ring
  rw [hid] at h
  linarith only [h]

theorem tendsto_stieltjesGamma1Mid :
    Tendsto stieltjesGamma1Mid atTop (𝓝 stieltjesGamma1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
    (inv_nat_sub_one_tendsto_zero (5 / 6))
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hM1 : 1 ≤ M - 1 := by omega
  have herr := stieltjesGamma1_mid_error hM1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M), abs_sub_comm] at herr
  have hrp := rpow_three_halves_ge_self hM1
  have hk_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM1
  exact herr.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith : 6 * ((M - 1 : ℕ) : ℝ) ≤ 6 * ((M - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))).trans_eq (by ring))

/-- Convergence of the classical textbook Stieltjes limit `lim_{M -> infty} gamma_{1,M} = gamma_1`. -/
theorem tendsto_stieltjesGamma1Seq :
    Tendsto stieltjesGamma1Seq atTop (𝓝 stieltjesGamma1) := by
  have hlog_div : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (2 * (M : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) * (Real.log (M : ℝ) / (M : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    apply h2.congr'
    filter_upwards [eventually_ge_atTop 1] with M _
    ring
  have h := tendsto_stieltjesGamma1Mid.add hlog_div
  simpa only [stieltjesGamma1Mid, sub_add_cancel, add_zero] using h

end


end JacobsthalFormal
