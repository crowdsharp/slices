import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.GLogCoefficientNumerics
import TwinJacobsthal.GLogCoefficientPrimeSum
import TwinJacobsthal.GLogMomentFactors
import TwinJacobsthal.MertensLogCorrection
import TwinJacobsthal.Pass100Prime
import TwinJacobsthal.PrimeLogChebyshev
import TwinJacobsthal.PrimeLogFirstMertens
import TwinJacobsthal.SieveProductFactorization
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.NumberTheory.Harmonic.GammaDeriv
open scoped BigOperators Topology
open Filter Topology Set MeasureTheory
namespace TwinJacobsthal.Pass100Replay
noncomputable section
set_option maxHeartbeats 4000000

theorem shifted_pseries_sum_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-1 - t)) ≤ 1 + 1 / t := by
  by_cases hN0 : N = 0
  · simp only [hN0, Finset.range_zero, Finset.sum_empty]
    positivity
  have hN : 1 ≤ N := by omega
  have ha : AntitoneOn (fun x : ℝ => x ^ (-1 - t)) (Set.Icc (1 : ℝ) N) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hi := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-1-t)) hN
    (by simpa only [Nat.cast_one] using ha)
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by exact_mod_cast hN)]
    simp⟩)] at hi
  simp only [Nat.cast_one, Nat.cast_add, Real.one_rpow,
    show -1 - t + 1 = -t by ring] at hi
  have hu : ((N : ℝ) ^ (-t) - 1) / (-t) ≤ 1 / t := by
    have he : ((N : ℝ) ^ (-t) - 1) / (-t) = 1 / t - (N : ℝ)^(-t) / t := by
      field_simp [ht.ne']
      ring
    rw [he]
    exact sub_le_self _ (by positivity)
  have hs := Finset.sum_range_add_sum_Ico (fun n : ℕ => ((n : ℝ) + 1)^(-1-t)) hN
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow] at hs
  linarith

theorem shifted_pseries_tsum_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (n : ℝ)^(-1-t)) ≤ 1 + 1 / t := by
  have hs : Summable (fun n : ℕ => (n : ℝ)^(-1-t)) := Real.summable_nat_rpow.mpr (by linarith)
  have hz : (0 : ℝ)^(-1-t) = 0 := Real.zero_rpow (by linarith)
  have hshift := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, hz, zero_add] at hshift
  rw [← hshift]
  apply le_of_tendsto (hs.comp_injective (fun a b h => by omega)).hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro N
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using shifted_pseries_sum_le ht N

def shiftedMertensProduct (t : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ N.primesBelow, (1 - (p : ℝ)^(-1-t))

def primeReciprocalSeriesConstant : ℝ :=
  Real.eulerMascheroniConstant-mertensLogCorrectionConstant

def primeReciprocalError (z : ℝ) : ℝ :=
  primeReciprocalSum z-Real.log (Real.log z)-primeReciprocalSeriesConstant

theorem mertensProduct_log_pos {z : ℝ} (hz : 1 < z) :
    0 < mertensProduct z*Real.log z :=
  mul_pos (mertensPartialProduct_pos _) (Real.log_pos hz)

theorem log_mertensProduct_log {z : ℝ} (hz : 1 < z) :
    Real.log (mertensProduct z*Real.log z) =
      Real.log (Real.log z)-primeReciprocalSum z-mertensLogCorrectionPartial ⌈z⌉₊ := by
  have hm : mertensProduct z ≠ 0 := (mertensPartialProduct_pos ⌈z⌉₊).ne'
  rw [Real.log_mul hm (Real.log_pos hz).ne', log_mertensProduct]
  ring

theorem mertens_prime_reciprocal_error_identity {z : ℝ} (hz : 1 < z) :
    Real.log (mertensProduct z*Real.log z)+Real.eulerMascheroniConstant+
      primeReciprocalError z =
      mertensLogCorrectionConstant-mertensLogCorrectionPartial ⌈z⌉₊ := by
  rw [log_mertensProduct_log hz]
  unfold primeReciprocalError primeReciprocalSeriesConstant
  ring

theorem mertens_prime_reciprocal_error_bounds {z : ℝ} (hz : 1 < z) :
    0 ≤ Real.log (mertensProduct z*Real.log z)+Real.eulerMascheroniConstant+
      primeReciprocalError z ∧
    Real.log (mertensProduct z*Real.log z)+Real.eulerMascheroniConstant+
      primeReciprocalError z ≤ 1/(z-1) := by
  rw [mertens_prime_reciprocal_error_identity hz]
  exact mertensLogCorrection_real_tail hz

theorem mertensProduct_log_lower_of_prime_error {z η : ℝ} (hz : 1 < z)
    (hE : primeReciprocalError z ≤ η) :
    Real.exp (-Real.eulerMascheroniConstant-η) ≤ mertensProduct z*Real.log z := by
  have he := (mertens_prime_reciprocal_error_bounds hz).1
  have h := Real.exp_le_exp.mpr (show -Real.eulerMascheroniConstant-η ≤
      Real.log (mertensProduct z*Real.log z) by linarith)
  rwa [Real.exp_log (mertensProduct_log_pos hz)] at h

theorem mertensProduct_log_upper_of_prime_error {z η : ℝ} (hz : 1 < z)
    (hE : -η ≤ primeReciprocalError z) :
    mertensProduct z*Real.log z ≤ Real.exp (-Real.eulerMascheroniConstant+η+1/(z-1)) := by
  have he := (mertens_prime_reciprocal_error_bounds hz).2
  have h := Real.exp_le_exp.mpr (show Real.log (mertensProduct z*Real.log z) ≤
      -Real.eulerMascheroniConstant+η+1/(z-1) by linarith)
  rwa [Real.exp_log (mertensProduct_log_pos hz)] at h

def primeLogPartial (N : ℕ) : ℝ :=
  ∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p

def primeLogError (N : ℕ) : ℝ := primeLogPartial N-Real.log N

def reciprocalLogWeight (n : ℕ) : ℝ :=
  1/Real.log (n+2:ℕ)-1/Real.log (n+3:ℕ)

def reciprocalLogCorrection (n : ℕ) : ℝ :=
  Real.log (n+2:ℕ)*reciprocalLogWeight n-
    (Real.log (Real.log (n+3:ℕ))-Real.log (Real.log (n+2:ℕ)))

def primeReciprocalAbelTerm (n : ℕ) : ℝ :=
  primeLogError (n+2)*reciprocalLogWeight n+reciprocalLogCorrection n

theorem primeLogError_abs_le_two {N : ℕ} (hN : 1 ≤ N) :
    |primeLogError N| ≤ 2 := prime_log_div_sum_abs_error hN

theorem reciprocalLogWeight_nonneg (n : ℕ) : 0 ≤ reciprocalLogWeight n := by
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le
  · exact Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  · apply Real.log_le_log (by positivity)
    exact_mod_cast (show n+2≤n+3 by omega)

theorem reciprocalLogWeight_sum (N k : ℕ) :
    (∑ i ∈ Finset.range k, reciprocalLogWeight (N+i)) =
      1/Real.log (N+2:ℕ)-1/Real.log (N+k+2:ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold reciprocalLogWeight
    rw [show N+(k+1)+2=N+k+3 by omega]
    ring

theorem reciprocalLogWeight_summable : Summable reciprocalLogWeight := by
  apply summable_of_sum_range_le reciprocalLogWeight_nonneg (c:=1/Real.log 2)
  intro n
  have h := reciprocalLogWeight_sum 0 n
  simp only [zero_add] at h
  rw [h]
  have hp : 0 ≤ 1/Real.log (n+2:ℕ) :=
    one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1≤n+2 by omega)))
  linarith

theorem reciprocalLogCorrection_bounds (n : ℕ) :
    -reciprocalLogWeight n ≤ reciprocalLogCorrection n ∧
      reciprocalLogCorrection n ≤ 0 := by
  let a : ℝ := Real.log (n+2:ℕ)
  let b : ℝ := Real.log (n+3:ℕ)
  have ha : 0<a := Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<n+3 by omega))
  have hab : a≤b := Real.log_le_log (by positivity) (by exact_mod_cast (show n+2≤n+3 by omega))
  have hstep : b-a ≤ 1 := by
    have hn : (0:ℝ)<(n+2:ℕ) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ)<(n+3:ℕ)) hn)
    rw [Real.log_div (by positivity) hn.ne'] at h
    have hr : ((n+3:ℕ):ℝ)/(n+2:ℕ)-1 ≤ 1 := by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hn).mpr
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact h.trans hr
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  have hu := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hl hu
  have hi : (b/a)⁻¹=a/b := by field_simp
  rw [hi] at hl
  have hw : 0≤1/a-1/b := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
  have hid : b/a-1-a*(1/a-1/b) = (b-a)*(1/a-1/b) := by
    field_simp
    ring
  have haid : a*(1/a-1/b)=1-a/b := by field_simp; ring
  change -(1/a-1/b) ≤ a*(1/a-1/b)-(Real.log b-Real.log a) ∧
    a*(1/a-1/b)-(Real.log b-Real.log a) ≤ 0
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hstep hw]
  · linarith

theorem primeReciprocalAbelTerm_abs_le (n : ℕ) :
    |primeReciprocalAbelTerm n| ≤ 3*reciprocalLogWeight n := by
  have he := primeLogError_abs_le_two (N:=n+2) (by omega)
  have hc := reciprocalLogCorrection_bounds n
  have hw := reciprocalLogWeight_nonneg n
  rw [abs_le] at he ⊢
  unfold primeReciprocalAbelTerm
  constructor <;> nlinarith

theorem primeReciprocalAbelTerm_summable : Summable primeReciprocalAbelTerm := by
  apply Summable.of_norm_bounded (fun n => 3*reciprocalLogWeight n)
    (reciprocalLogWeight_summable.mul_left 3)
  intro n
  simpa only [Real.norm_eq_abs] using primeReciprocalAbelTerm_abs_le n

theorem primeLogPartial_succ (N : ℕ) :
    primeLogPartial (N+1)=primeLogPartial N+
      Real.log (N+1:ℕ)*primeReciprocalTerm (N+1) := by
  simp only [primeLogPartial, Nat.primesBelow, Finset.sum_filter]
  rw [Finset.sum_range_succ]
  unfold primeReciprocalTerm
  split_ifs <;> simp_all [div_eq_mul_inv]

theorem primeReciprocal_abel_identity (n : ℕ) :
    primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ)) =
      1-Real.log (Real.log 2)+primeLogError (n+2)/Real.log (n+2:ℕ)+
        ∑ i ∈ Finset.range n, primeReciprocalAbelTerm i := by
  induction n with
  | zero =>
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    norm_num [primeReciprocalPartial, primeReciprocalTerm, primeLogError,
      primeLogPartial, Nat.primesBelow, Finset.sum_filter, Finset.sum_range_succ]
    field_simp
    ring
  | succ n ih =>
    have hs : primeReciprocalPartial (n+1+3)=primeReciprocalPartial (n+3)+
        primeReciprocalTerm (n+3) := by
      unfold primeReciprocalPartial
      rw [show n+1+3=(n+3)+1 by omega, Finset.sum_range_succ]
    rw [hs, Finset.sum_range_succ]
    have ha : Real.log (n+2:ℕ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))).ne'
    have hb : Real.log (n+3:ℕ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1<n+3 by omega))).ne'
    rw [show n+1+2=n+3 by omega]
    have he : primeLogError (n+3)=primeLogError (n+2)+Real.log (n+2:ℕ)+
        Real.log (n+3:ℕ)*primeReciprocalTerm (n+3)-Real.log (n+3:ℕ) := by
      unfold primeLogError
      rw [show n+3=(n+2)+1 by omega, primeLogPartial_succ]
      ring
    rw [he]
    rw [show primeReciprocalPartial (n+3) =
      1-Real.log (Real.log 2)+primeLogError (n+2)/Real.log (n+2:ℕ)+
        (∑ i ∈ Finset.range n, primeReciprocalAbelTerm i)+
          Real.log (Real.log (n+2:ℕ)) by linarith [ih]]
    unfold primeReciprocalAbelTerm reciprocalLogCorrection reciprocalLogWeight
    simp only [Nat.cast_add, Nat.cast_ofNat] at ha hb ⊢
    field_simp
    ring

def primeReciprocalAbelConstant : ℝ :=
  1-Real.log (Real.log 2)+∑' n : ℕ, primeReciprocalAbelTerm n

theorem primeReciprocalAbel_finite_tail (N k : ℕ) :
    |∑ i ∈ Finset.range k, primeReciprocalAbelTerm (N+i)| ≤
      3*(1/Real.log (N+2:ℕ)-1/Real.log (N+k+2:ℕ)) := by
  calc
    _ ≤ ∑ i ∈ Finset.range k, |primeReciprocalAbelTerm (N+i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range k, 3*reciprocalLogWeight (N+i) :=
      Finset.sum_le_sum (fun i _ => primeReciprocalAbelTerm_abs_le (N+i))
    _ = _ := by rw [← Finset.mul_sum, reciprocalLogWeight_sum]

theorem primeReciprocalAbel_series_tail (N : ℕ) :
    |(∑' n : ℕ, primeReciprocalAbelTerm n)-
      ∑ i ∈ Finset.range N, primeReciprocalAbelTerm i| ≤ 3/Real.log (N+2:ℕ) := by
  apply le_of_tendsto ((primeReciprocalAbelTerm_summable.hasSum.tendsto_sum_nat.sub_const
    (∑ i ∈ Finset.range N, primeReciprocalAbelTerm i)).abs)
  filter_upwards [eventually_ge_atTop N] with M hM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.sum_range_add, add_sub_cancel_left]
  have h := primeReciprocalAbel_finite_tail N k
  have hp : 0 ≤ 1/Real.log (N+k+2:ℕ) :=
    one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1≤N+k+2 by omega)))
  simp only [div_eq_mul_inv, one_mul] at h hp ⊢
  linarith

theorem primeReciprocal_centered_error (n : ℕ) :
    |primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ))-
      primeReciprocalAbelConstant| ≤ 5/Real.log (n+2:ℕ) := by
  have hl : 0<Real.log (n+2:ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have he : |primeLogError (n+2)/Real.log (n+2:ℕ)| ≤ 2/Real.log (n+2:ℕ) := by
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (primeLogError_abs_le_two (by omega)) hl.le
  rw [primeReciprocal_abel_identity]
  unfold primeReciprocalAbelConstant
  have hid : 1-Real.log (Real.log 2)+primeLogError (n+2)/Real.log (n+2:ℕ)+
      (∑ i ∈ Finset.range n, primeReciprocalAbelTerm i)-
        (1-Real.log (Real.log 2)+∑' i : ℕ, primeReciprocalAbelTerm i) =
      primeLogError (n+2)/Real.log (n+2:ℕ)-
        ((∑' i : ℕ, primeReciprocalAbelTerm i)-∑ i ∈ Finset.range n, primeReciprocalAbelTerm i) := by ring
  rw [hid]
  apply (abs_sub _ _).trans
  have ht := primeReciprocalAbel_series_tail n
  simp only [div_eq_mul_inv] at he ht ⊢
  linarith

theorem reciprocal_log_nat_tendsto_zero :
    Tendsto (fun n : ℕ => 1/Real.log (n+2:ℕ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn)

theorem primeReciprocal_centered_tendsto :
    Tendsto (fun n : ℕ => primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ)))
      atTop (𝓝 primeReciprocalAbelConstant) := by
  have hz : Tendsto (fun n : ℕ => primeReciprocalPartial (n+3)-
      Real.log (Real.log (n+2:ℕ))-primeReciprocalAbelConstant) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n => 5/Real.log (n+2:ℕ))
    · intro n
      simpa only [Real.norm_eq_abs] using primeReciprocal_centered_error n
    · simpa only [mul_zero, div_eq_mul_inv, one_mul] using
        reciprocal_log_nat_tendsto_zero.const_mul 5
  have h := hz.add_const primeReciprocalAbelConstant
  simpa only [sub_add_cancel, zero_add] using h

theorem log_log_unit_increment {x y : ℝ} (hx : 1<x) (hxy : x≤y) (hy : y≤x+1) :
    0 ≤ Real.log (Real.log y)-Real.log (Real.log x) ∧
      Real.log (Real.log y)-Real.log (Real.log x) ≤ 1/Real.log x := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := hx0.trans_le hxy
  have ha : 0<Real.log x := Real.log_pos hx
  have hb : 0<Real.log y := Real.log_pos (hx.trans_le hxy)
  have hab : Real.log x≤Real.log y := Real.log_le_log hx0 hxy
  have hu := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hu
  have hs := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hs
  have hstep : Real.log y-Real.log x ≤ 1 := by
    have hr : y/x-1≤1 := by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hx0).mpr
      linarith
    exact hs.trans hr
  refine ⟨sub_nonneg.mpr (Real.log_le_log ha hab), ?_⟩
  have hr : Real.log y/Real.log x-1 = (Real.log y-Real.log x)/Real.log x := by
    field_simp
  rw [hr] at hu
  exact hu.trans (div_le_div_of_nonneg_right hstep ha.le)

def primeZetaTerm (t : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (n:ℝ)^(-1-t) else 0

def primeZetaSum (t : ℝ) : ℝ := ∑' n : ℕ, primeZetaTerm t n

def shiftedLogCorrectionTerm (t : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1-(n:ℝ)^(-1-t))-(n:ℝ)^(-1-t) else 0

def shiftedLogCorrectionSum (t : ℝ) : ℝ := ∑' n : ℕ, shiftedLogCorrectionTerm t n

theorem log_correction_monotone {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v<1) :
    -Real.log (1-u)-u ≤ -Real.log (1-v)-v := by
  have hu1 : 0<1-u := by linarith
  have hv1 : 0<1-v := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hu1 hv1)
  rw [Real.log_div hu1.ne' hv1.ne', inv_div] at h
  have he : 1-(1-v)/(1-u)=(v-u)/(1-u) := by field_simp
  rw [he] at h
  have hlo : v-u ≤ (v-u)/(1-u) := by
    apply (le_div_iff₀ hu1).mpr
    nlinarith
  linarith

theorem shiftedLogCorrectionTerm_zero (n : ℕ) :
    shiftedLogCorrectionTerm 0 n=mertensLogCorrectionTerm n := by
  simp [shiftedLogCorrectionTerm, mertensLogCorrectionTerm, Real.rpow_neg_one, one_div]

theorem shiftedLogCorrectionTerm_bounds {t : ℝ} (ht : 0≤t) (n : ℕ) :
    0≤shiftedLogCorrectionTerm t n ∧
      shiftedLogCorrectionTerm t n≤mertensLogCorrectionTerm n := by
  by_cases hp : n.Prime
  · have hn : (1:ℝ)<n := by exact_mod_cast hp.one_lt
    have hu : 0≤(n:ℝ)^(-1-t) := Real.rpow_nonneg (by positivity) _
    have hv : 1/(n:ℝ)<1 := (div_lt_one (by linarith)).mpr hn
    have huv : (n:ℝ)^(-1-t)≤1/(n:ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
    have hl := Real.log_le_sub_one_of_pos (show 0<1-(n:ℝ)^(-1-t) by linarith)
    have hm := log_correction_monotone hu huv hv
    simp only [shiftedLogCorrectionTerm, mertensLogCorrectionTerm, if_pos hp]
    exact ⟨by linarith, hm⟩
  · simp [shiftedLogCorrectionTerm, mertensLogCorrectionTerm, hp]

theorem shiftedLogCorrectionTerm_summable {t : ℝ} (ht : 0≤t) :
    Summable (shiftedLogCorrectionTerm t) := by
  apply Summable.of_nonneg_of_le
    (fun n => (shiftedLogCorrectionTerm_bounds ht n).1)
    (fun n => (shiftedLogCorrectionTerm_bounds ht n).2)
    mertensLogCorrectionTerm_summable

theorem shiftedLogCorrectionTerm_tendsto_zero (n : ℕ) :
    Tendsto (fun t : ℝ => shiftedLogCorrectionTerm t n) (𝓝 0)
      (𝓝 (mertensLogCorrectionTerm n)) := by
  rw [← shiftedLogCorrectionTerm_zero n]
  apply ContinuousAt.tendsto
  by_cases hp : n.Prime
  · have hn : (1:ℝ)<n := by exact_mod_cast hp.one_lt
    have hpow : ContinuousAt (fun t : ℝ => (n:ℝ)^(-1-t)) 0 :=
      (Real.continuous_const_rpow (by linarith : (n:ℝ)≠0)).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)
    have hne : 1-(n:ℝ)^(-1-(0:ℝ))≠0 := by
      have hh : 1/(n:ℝ)<1 := (div_lt_one (by linarith)).mpr hn
      simp only [sub_zero, Real.rpow_neg_one]
      rw [one_div] at hh
      linarith
    simpa only [shiftedLogCorrectionTerm, if_pos hp] using
      (((continuousAt_const.sub hpow).log hne).neg.sub hpow)
  · simp only [shiftedLogCorrectionTerm, if_neg hp]
    exact continuousAt_const

theorem shiftedLogCorrectionSum_tendsto_zero :
    Tendsto shiftedLogCorrectionSum (𝓝[≥] (0:ℝ)) (𝓝 mertensLogCorrectionConstant) := by
  apply tendsto_tsum_of_dominated_convergence mertensLogCorrectionTerm_summable
  · intro n
    exact (shiftedLogCorrectionTerm_tendsto_zero n).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (shiftedLogCorrectionTerm_bounds ht n).1]
    exact (shiftedLogCorrectionTerm_bounds ht n).2

theorem shiftedLogCorrectionSum_tendsto_right :
    Tendsto shiftedLogCorrectionSum (𝓝[>] (0:ℝ)) (𝓝 mertensLogCorrectionConstant) :=
  shiftedLogCorrectionSum_tendsto_zero.mono_left
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

def shiftedZetaSum (t : ℝ) : ℝ := ∑' n : ℕ, (n:ℝ)^(-1-t)

theorem primeZetaTerm_nonneg (t : ℝ) (n : ℕ) : 0≤primeZetaTerm t n := by
  unfold primeZetaTerm
  split_ifs <;> positivity

theorem primeZetaTerm_summable {t : ℝ} (ht : 0<t) : Summable (primeZetaTerm t) := by
  apply Summable.of_nonneg_of_le (primeZetaTerm_nonneg t) (f:=fun n : ℕ => (n:ℝ)^(-1-t))
  · intro n
    unfold primeZetaTerm
    split_ifs <;> first | rfl | positivity
  · exact Real.summable_nat_rpow.mpr (by linarith)

theorem shiftedZetaSum_one_le {t : ℝ} (ht : 0<t) : 1≤shiftedZetaSum t := by
  have hs : Summable (fun n : ℕ => (n:ℝ)^(-1-t)) := Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_one, Real.one_rpow] using hs.le_tsum 1 (fun n _ => by positivity)

theorem shiftedMertensProduct_inv_tendsto {t : ℝ} (ht : 0<t) :
    Tendsto (fun N : ℕ => (shiftedMertensProduct t N)⁻¹) atTop (𝓝 (shiftedZetaSum t)) := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => (n:ℝ)^(-1-t)
    map_zero' := by simpa only [Nat.cast_zero] using Real.zero_rpow (show -1-t≠0 by linarith)
    map_one' := by simp
    map_mul' := by intro a b; simp only [Nat.cast_mul]; exact Real.mul_rpow (by positivity) (by positivity) }
  have hs : Summable (fun n => ‖f n‖) := by
    change Summable (fun n : ℕ => ‖(n:ℝ)^(-1-t)‖)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      (Real.summable_nat_rpow.mpr (show -1-t < -1 by linarith))
  simpa only [shiftedMertensProduct, ← Finset.prod_inv_distrib] using
    EulerProduct.eulerProduct_completely_multiplicative hs

theorem log_shiftedMertensProduct_inv {t : ℝ} (ht : 0<t) (N : ℕ) :
    Real.log ((shiftedMertensProduct t N)⁻¹) =
      (∑ n ∈ Finset.range N, primeZetaTerm t n)+
        ∑ n ∈ Finset.range N, shiftedLogCorrectionTerm t n := by
  rw [Real.log_inv, shiftedMertensProduct, Real.log_prod]
  · simp only [primeZetaTerm, shiftedLogCorrectionTerm, ← Finset.sum_add_distrib]
    rw [← Finset.sum_neg_distrib, Nat.primesBelow, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> ring
  · intro p hp
    have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
    exact (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))).ne'

theorem primeZetaSum_add_correction {t : ℝ} (ht : 0<t) :
    primeZetaSum t+shiftedLogCorrectionSum t=Real.log (shiftedZetaSum t) := by
  have hs := (primeZetaTerm_summable ht).hasSum.tendsto_sum_nat.add
    (shiftedLogCorrectionTerm_summable ht.le).hasSum.tendsto_sum_nat
  have hp : shiftedZetaSum t≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (shiftedZetaSum_one_le ht))
  have hl := (Real.continuousAt_log hp).tendsto.comp (shiftedMertensProduct_inv_tendsto ht)
  apply tendsto_nhds_unique hs
  apply hl.congr'
  exact Filter.Eventually.of_forall (log_shiftedMertensProduct_inv ht)

theorem shiftedZetaSum_lower {t : ℝ} (ht : 0<t) : 1/t≤shiftedZetaSum t := by
  have hs : Summable (fun n : ℕ => (n:ℝ)^(-1-t)) := Real.summable_nat_rpow.mpr (by linarith)
  have hlim : Tendsto (fun N : ℕ => ((N:ℝ)^(-t)-1)/(-t)) atTop (𝓝 (1/t)) := by
    have h := ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop).sub_const 1
    simpa using h.div_const (-t)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have ha : AntitoneOn (fun x : ℝ => x^(-1-t)) (Set.Icc (1:ℝ) N) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hi := AntitoneOn.integral_le_sum_Ico (f:=fun x : ℝ => x^(-1-t)) hN
    (by simpa only [Nat.cast_one] using ha)
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by exact_mod_cast hN)]
    simp⟩)] at hi
  simp only [Nat.cast_one, Real.one_rpow, show -1-t+1=-t by ring] at hi
  exact hi.trans (hs.sum_le_tsum (Finset.Ico 1 N) (fun n _ => by positivity))

theorem shiftedZetaSum_residue_bounds {t : ℝ} (ht : 0<t) :
    1≤t*shiftedZetaSum t ∧ t*shiftedZetaSum t≤1+t := by
  have hl := mul_le_mul_of_nonneg_left (shiftedZetaSum_lower ht) ht.le
  have hu := mul_le_mul_of_nonneg_left (shifted_pseries_tsum_le ht) ht.le
  change t*shiftedZetaSum t≤t*(1+1/t) at hu
  field_simp at hl hu
  constructor <;> nlinarith

theorem shiftedZetaSum_residue_one :
    Tendsto (fun t : ℝ => t*shiftedZetaSum t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun _ : ℝ => (1:ℝ)) (h:=fun t : ℝ => 1+t) tendsto_const_nhds
  · simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℝ => 1+t) (𝓝[>] (0:ℝ)) (𝓝 (1+0)))
  · filter_upwards [self_mem_nhdsWithin] with t ht using (shiftedZetaSum_residue_bounds ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht using (shiftedZetaSum_residue_bounds ht).2

theorem log_shiftedZetaSum_normalized_tendsto :
    Tendsto (fun t : ℝ => Real.log (shiftedZetaSum t)+Real.log t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp shiftedZetaSum_residue_one
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hz : shiftedZetaSum t≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (shiftedZetaSum_one_le ht))
  change Real.log (t*shiftedZetaSum t)=Real.log (shiftedZetaSum t)+Real.log t
  rw [Real.log_mul ht.ne' hz]
  ring

theorem primeZetaSum_normalized_tendsto :
    Tendsto (fun t : ℝ => primeZetaSum t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-mertensLogCorrectionConstant)) := by
  have h := log_shiftedZetaSum_normalized_tendsto.sub shiftedLogCorrectionSum_tendsto_right
  simp only [zero_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := primeZetaSum_add_correction ht
  change Real.log (shiftedZetaSum t)+Real.log t-shiftedLogCorrectionSum t =
    primeZetaSum t+Real.log t
  linarith

def primeZetaKernel (t : ℝ) (n : ℕ) : ℝ :=
  (n+1:ℕ)^(-t)-(n+2:ℕ)^(-t)

theorem primeReciprocalPartial_nonneg (N : ℕ) : 0≤primeReciprocalPartial N := by
  apply Finset.sum_nonneg
  intro n hn
  unfold primeReciprocalTerm
  split_ifs <;> positivity

theorem primeReciprocalPartial_le_harmonic (N : ℕ) :
    primeReciprocalPartial (N+1)≤(harmonic N:ℝ) := by
  induction N with
  | zero => norm_num [primeReciprocalPartial, primeReciprocalTerm]
  | succ N ih =>
    rw [primeReciprocalPartial, Finset.sum_range_succ, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast]
    change primeReciprocalPartial (N+1)+primeReciprocalTerm (N+1) ≤ _
    apply add_le_add ih
    unfold primeReciprocalTerm
    split_ifs
    · simp [one_div]
    · positivity

theorem primeZetaKernel_nonneg {t : ℝ} (ht : 0≤t) (n : ℕ) : 0≤primeZetaKernel t n := by
  apply sub_nonneg.mpr
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith)
  linarith

theorem primeZetaKernel_sum (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, primeZetaKernel t n)=1-(N+1:ℕ)^(-t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold primeZetaKernel
    rw [show N+1+1=N+2 by omega]
    ring

theorem primeZetaKernel_hasSum {t : ℝ} (ht : 0<t) : HasSum (primeZetaKernel t) 1 := by
  have hn : Tendsto (fun N : ℕ => ((N+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hs : Summable (primeZetaKernel t) := by
    apply summable_of_sum_range_le (primeZetaKernel_nonneg ht.le) (c:=1)
    intro N
    rw [primeZetaKernel_sum]
    exact sub_le_self _ (by positivity)
  have h : Tendsto (fun N : ℕ => 1-((N+1:ℕ):ℝ)^(-t)) atTop (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop ht).comp hn)
  simp only [sub_zero] at h
  have hh : Tendsto (fun N => ∑ n ∈ Finset.range N, primeZetaKernel t n) atTop (𝓝 (1:ℝ)) := by
    simpa only [primeZetaKernel_sum] using h
  have he := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hh
  exact he ▸ hs.hasSum

theorem primeZetaKernel_tendsto_zero (n : ℕ) :
    Tendsto (fun t : ℝ => primeZetaKernel t n) (𝓝 0) (𝓝 0) := by
  have h1 := ((Real.continuous_const_rpow (by positivity : ((n+1:ℕ):ℝ)≠0)).comp continuous_neg).tendsto (0:ℝ)
  have h2 := ((Real.continuous_const_rpow (by positivity : ((n+2:ℕ):ℝ)≠0)).comp continuous_neg).tendsto (0:ℝ)
  simpa only [Function.comp_def, primeZetaKernel, neg_zero, Real.rpow_zero, sub_self] using h1.sub h2

theorem primeZetaTerm_eq_damped_reciprocal (t : ℝ) (n : ℕ) :
    primeZetaTerm t (n+1)=(n+1:ℕ)^(-t)*primeReciprocalTerm (n+1) := by
  by_cases hp : (n+1).Prime
  · simp only [primeZetaTerm, primeReciprocalTerm, if_pos hp]
    rw [show -1-t=-t+(-1) by ring, Real.rpow_add (by positivity), Real.rpow_neg_one, one_div]
  · simp [primeZetaTerm, primeReciprocalTerm, hp]

theorem primeZeta_finite_partial_summation (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), primeZetaTerm t n) =
      (N+1:ℕ)^(-t)*primeReciprocalPartial (N+1)+
        ∑ n ∈ Finset.range N, primeReciprocalPartial (n+2)*primeZetaKernel t n := by
  induction N with
  | zero => norm_num [primeZetaTerm, primeReciprocalPartial, primeReciprocalTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, primeZetaTerm_eq_damped_reciprocal]
    have he : primeReciprocalPartial (N+1+1)=
        primeReciprocalPartial (N+1)+primeReciprocalTerm (N+1) := by
      exact Finset.sum_range_succ _ _
    rw [he]
    unfold primeZetaKernel
    rw [show N+1+1=N+2 by omega]
    ring

theorem primeZeta_boundary_tendsto_zero {t : ℝ} (ht : 0<t) :
    Tendsto (fun N : ℕ => (N+1:ℕ)^(-t)*primeReciprocalPartial (N+1)) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => ((N+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hpow := (tendsto_rpow_neg_atTop ht).comp hn
  have hlog := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero.comp hn
  have hu : Tendsto (fun N : ℕ => (N+1:ℕ)^(-t)*(1+Real.log (N+1:ℕ))) atTop (𝓝 0) := by
    have h := hpow.add hlog
    simp only [add_zero] at h
    apply h.congr'
    apply Filter.Eventually.of_forall
    intro N
    dsimp only [Function.comp_def]
    rw [Real.rpow_neg (by positivity)]
    ring
  apply squeeze_zero (fun N => mul_nonneg (by positivity) (primeReciprocalPartial_nonneg _))
    (fun N => ?_) hu
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm : (harmonic N:ℝ)≤harmonic (N+1) := by
    rw [harmonic_succ, Rat.cast_add]
    have hp : (0:ℝ)≤((↑(N+1):ℚ)⁻¹:ℚ) := by positivity
    linarith
  exact (primeReciprocalPartial_le_harmonic N).trans (hm.trans (harmonic_le_one_add_log (N+1)))

theorem primeZeta_weighted_kernel_summable {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℕ => primeReciprocalPartial (n+2)*primeZetaKernel t n) := by
  apply summable_of_sum_range_le
    (fun n => mul_nonneg (primeReciprocalPartial_nonneg _) (primeZetaKernel_nonneg ht.le n))
    (c:=primeZetaSum t)
  intro N
  have hi := primeZeta_finite_partial_summation t N
  have hp : 0≤(N+1:ℕ)^(-t)*primeReciprocalPartial (N+1) :=
    mul_nonneg (by positivity) (primeReciprocalPartial_nonneg _)
  have hu := (primeZetaTerm_summable ht).sum_le_tsum (Finset.range (N+1))
    (fun n _ => primeZetaTerm_nonneg t n)
  change _ ≤ primeZetaSum t at hu
  linarith

theorem primeZetaSum_eq_weighted_kernel {t : ℝ} (ht : 0<t) :
    primeZetaSum t=∑' n : ℕ, primeReciprocalPartial (n+2)*primeZetaKernel t n := by
  have hl := (primeZetaTerm_summable ht).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hr := (primeZeta_boundary_tendsto_zero ht).add
    (primeZeta_weighted_kernel_summable ht).hasSum.tendsto_sum_nat
  simp only [zero_add] at hr
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Filter.Eventually.of_forall (fun N => (primeZeta_finite_partial_summation t N).symm)

def primeZetaMean (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, a n*primeZetaKernel t n

theorem primeZetaMean_summable_of_bounded {a : ℕ → ℝ} {C t : ℝ}
    (ha : ∀ n, |a n|≤C) (ht : 0<t) :
    Summable (fun n => a n*primeZetaKernel t n) := by
  apply Summable.of_norm_bounded (fun n => C*primeZetaKernel t n)
    ((primeZetaKernel_hasSum ht).summable.mul_left C)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (primeZetaKernel_nonneg ht.le n)]
  exact mul_le_mul_of_nonneg_right (ha n) (primeZetaKernel_nonneg ht.le n)

theorem primeZetaMean_summable_of_tendsto {a : ℕ → ℝ} {L t : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (ht : 0<t) :
    Summable (fun n => a n*primeZetaKernel t n) := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  apply primeZetaMean_summable_of_bounded (C:=C) _ ht
  intro n
  simpa only [Real.norm_eq_abs] using hC (a n) (Set.mem_range_self n)

theorem primeZetaKernel_finite_tail_le_one {t : ℝ} (ht : 0<t) (N k : ℕ) :
    (∑ i ∈ Finset.range k, primeZetaKernel t (N+i))≤1 := by
  have hs := sum_le_hasSum (Finset.range (N+k))
    (fun n _ => primeZetaKernel_nonneg ht.le n) (primeZetaKernel_hasSum ht)
  rw [Finset.sum_range_add] at hs
  have hn := Finset.sum_nonneg (s:=Finset.range N) (fun n _ => primeZetaKernel_nonneg ht.le n)
  linarith

theorem primeZetaMean_abs_le_head {a : ℕ → ℝ} {t ε : ℝ} (ht : 0<t) (hε : 0≤ε)
    (hs : Summable (fun n => a n*primeZetaKernel t n)) (N : ℕ)
    (ha : ∀ n, N≤n → |a n|≤ε) :
    |primeZetaMean a t|≤(∑ n ∈ Finset.range N, |a n| *primeZetaKernel t n)+ε := by
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.abs
  filter_upwards [eventually_ge_atTop N] with M hM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.sum_range_add]
  have hhead : |∑ n ∈ Finset.range N, a n*primeZetaKernel t n|≤
      ∑ n ∈ Finset.range N, |a n| *primeZetaKernel t n := by
    convert Finset.abs_sum_le_sum_abs (fun n => a n*primeZetaKernel t n) (Finset.range N) using 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [abs_mul, abs_of_nonneg (primeZetaKernel_nonneg ht.le n)]
  have htail : |∑ n ∈ Finset.range k, a (N+n)*primeZetaKernel t (N+n)|≤ε := by
    calc
      _ ≤ ∑ n ∈ Finset.range k, |a (N+n)*primeZetaKernel t (N+n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range k, ε*primeZetaKernel t (N+n) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul, abs_of_nonneg (primeZetaKernel_nonneg ht.le (N+n))]
        exact mul_le_mul_of_nonneg_right (ha (N+n) (by omega)) (primeZetaKernel_nonneg ht.le _)
      _ = ε*(∑ n ∈ Finset.range k, primeZetaKernel t (N+n)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left (primeZetaKernel_finite_tail_le_one ht N k) hε
  exact (abs_add _ _).trans (add_le_add hhead htail)

theorem primeZetaMean_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (primeZetaMean a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ha (ε/2) (by positivity)
  have hhead : Tendsto (fun t : ℝ => ∑ n ∈ Finset.range N, |a n| *primeZetaKernel t n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := tendsto_finset_sum (x:=𝓝[>] (0:ℝ)) (Finset.range N) (fun n _ =>
      ((primeZetaKernel_tendsto_zero n).mono_left nhdsWithin_le_nhds).const_mul |a n|)
    simpa only [mul_zero, Finset.sum_const_zero] using h
  filter_upwards [self_mem_nhdsWithin, hhead.eventually (gt_mem_nhds (by positivity : (0:ℝ)<ε/2))]
    with t ht hsmall
  rw [Real.dist_eq, sub_zero]
  have hb := primeZetaMean_abs_le_head ht (by positivity : (0:ℝ)≤ε/2)
    (primeZetaMean_summable_of_tendsto ha ht) N (fun n hn => by
      have h := hN n hn
      simpa only [Real.dist_eq, sub_zero] using h.le)
  linarith

theorem primeZetaMean_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (primeZetaMean a) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hz := primeZetaMean_tendsto_zero (by simpa using ha.sub_const L)
  have h := hz.add_const L
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (∑' n : ℕ, (a n-L)*primeZetaKernel t n)+L=primeZetaMean a t
  simp_rw [sub_mul]
  rw [Summable.tsum_sub (primeZetaMean_summable_of_tendsto ha ht)
    ((primeZetaKernel_hasSum ht).summable.mul_left L), tsum_mul_left, (primeZetaKernel_hasSum ht).tsum_eq,
    mul_one, sub_add_cancel]
  rfl

def primeReciprocalCenteredSequence (n : ℕ) : ℝ :=
  primeReciprocalPartial (n+2)-Real.log (Real.log (n+1:ℕ))

def primeZetaLogLogModel (t : ℝ) : ℝ :=
  primeZetaMean (fun n => Real.log (Real.log (n+1:ℕ))) t

theorem primeReciprocalCenteredSequence_tendsto :
    Tendsto primeReciprocalCenteredSequence atTop (𝓝 primeReciprocalAbelConstant) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact primeReciprocal_centered_tendsto

theorem primeZeta_centered_mean_tendsto :
    Tendsto (primeZetaMean primeReciprocalCenteredSequence) (𝓝[>] (0:ℝ))
      (𝓝 primeReciprocalAbelConstant) :=
  primeZetaMean_tendsto primeReciprocalCenteredSequence_tendsto

theorem primeZetaLogLogModel_summable {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℕ => Real.log (Real.log (n+1:ℕ))*primeZetaKernel t n) := by
  have hs := (primeZeta_weighted_kernel_summable ht).sub
    (primeZetaMean_summable_of_tendsto primeReciprocalCenteredSequence_tendsto ht)
  apply hs.congr
  intro n
  unfold primeReciprocalCenteredSequence
  ring

theorem primeZetaSum_sub_logLogModel {t : ℝ} (ht : 0<t) :
    primeZetaSum t-primeZetaLogLogModel t=primeZetaMean primeReciprocalCenteredSequence t := by
  rw [primeZetaSum_eq_weighted_kernel ht]
  unfold primeZetaLogLogModel primeZetaMean
  rw [← Summable.tsum_sub (primeZeta_weighted_kernel_summable ht) (primeZetaLogLogModel_summable ht)]
  apply tsum_congr
  intro n
  unfold primeReciprocalCenteredSequence
  ring

theorem primeZetaSum_sub_logLogModel_tendsto :
    Tendsto (fun t : ℝ => primeZetaSum t-primeZetaLogLogModel t) (𝓝[>] (0:ℝ))
      (𝓝 primeReciprocalAbelConstant) := by
  apply primeZeta_centered_mean_tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (primeZetaSum_sub_logLogModel ht).symm

theorem primeZetaLogLogModel_normalized_tendsto :
    Tendsto (fun t : ℝ => primeZetaLogLogModel t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-mertensLogCorrectionConstant-primeReciprocalAbelConstant)) := by
  have h := primeZetaSum_normalized_tendsto.sub primeZetaSum_sub_logLogModel_tendsto
  apply h.congr'
  exact Filter.Eventually.of_forall (fun t => by dsimp; ring)

theorem primeReciprocal_constants_equal_of_logLogModel_limit
    (h : Tendsto (fun t : ℝ => primeZetaLogLogModel t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-Real.eulerMascheroniConstant))) :
    primeReciprocalAbelConstant=primeReciprocalSeriesConstant := by
  have he := tendsto_nhds_unique primeZetaLogLogModel_normalized_tendsto h
  unfold primeReciprocalSeriesConstant
  linarith

theorem integral_log_mul_exp_neg :
    (∫ x : ℝ in Set.Ioi 0, Real.log x*Real.exp (-x)) = -Real.eulerMascheroniConstant := by
  have hI := Complex.hasDerivAt_GammaIntegral (s:=(1:ℂ)) (by norm_num)
  have heq : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    have hpos : ∀ᶠ s : ℂ in 𝓝 1, 0<s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))
    filter_upwards [hpos] with s hs
    exact Complex.Gamma_eq_integral hs
  have hd := hI.congr_of_eventuallyEq heq
  have hu := hd.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_neg, Complex.ofReal_inj] at hu
  exact hu

theorem integrableOn_log_mul_exp_neg :
    IntegrableOn (fun x : ℝ => Real.log x*Real.exp (-x)) (Set.Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_log_mul_exp_neg]
  have h := Real.one_half_lt_eulerMascheroniConstant
  linarith

def logarithmicSmoothingIntegral (t : ℝ) : ℝ :=
  ∫ u : ℝ in Set.Ioi 0, Real.exp (-u)*Real.log (u/t)

theorem integrableOn_logarithmicSmoothing {t : ℝ} (ht : 0<t) :
    IntegrableOn (fun u : ℝ => Real.exp (-u)*Real.log (u/t)) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using
      Real.GammaIntegral_convergent (s:=1) (by norm_num)
  apply (integrableOn_log_mul_exp_neg.sub (hexp.const_mul (Real.log t))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  dsimp only [Pi.sub_apply]
  rw [Real.log_div (ne_of_gt hu) ht.ne']
  ring

theorem logarithmicSmoothingIntegral_eq {t : ℝ} (ht : 0<t) :
    logarithmicSmoothingIntegral t = -Real.eulerMascheroniConstant-Real.log t := by
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using
      Real.GammaIntegral_convergent (s:=1) (by norm_num)
  unfold logarithmicSmoothingIntegral
  rw [show (∫ u : ℝ in Set.Ioi 0, Real.exp (-u)*Real.log (u/t)) =
      ∫ u : ℝ in Set.Ioi 0, (Real.log u*Real.exp (-u)-Real.log t*Real.exp (-u)) by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        dsimp only
        rw [Real.log_div (ne_of_gt hu) ht.ne']
        ring,
    integral_sub integrableOn_log_mul_exp_neg (hexp.const_mul (Real.log t)),
    integral_const_mul, integral_log_mul_exp_neg, integral_exp_neg_Ioi_zero, mul_one]

theorem logarithmicSmoothingIntegral_normalized_tendsto :
    Tendsto (fun t : ℝ => logarithmicSmoothingIntegral t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [logarithmicSmoothingIntegral_eq ht]
  ring

theorem logLogModel_limit_of_sum_integral_error
    (h : Tendsto (fun t : ℝ => primeZetaLogLogModel t-logarithmicSmoothingIntegral t)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t : ℝ => primeZetaLogLogModel t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hh := h.add logarithmicSmoothingIntegral_normalized_tendsto
  simp only [zero_add] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun t => by dsimp; ring)

def logLaplaceDensity (t x : ℝ) : ℝ := t*Real.exp (-t*x)*Real.log x

theorem logLaplace_intervalIntegrable (t a b : ℝ) :
    IntervalIntegrable (logLaplaceDensity t) volume a b := by
  exact intervalIntegral.intervalIntegrable_log'.continuousOn_mul (g:=fun x => t*Real.exp (-t*x)) (by fun_prop)

theorem logLaplace_integrableOn {t : ℝ} (ht : 0<t) :
    IntegrableOn (logLaplaceDensity t) (Set.Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => Real.exp (-u)*Real.log (u/t)) 0 ht).mpr
      (by simpa only [mul_zero] using integrableOn_logarithmicSmoothing ht)
  have hh := h.const_mul t
  change Integrable (logLaplaceDensity t) (volume.restrict (Set.Ioi 0))
  apply hh.congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [logLaplaceDensity]
  rw [mul_div_cancel_left₀ x ht.ne']
  ring_nf

theorem logLaplace_integral_eq {t : ℝ} (ht : 0<t) :
    (∫ x : ℝ in Set.Ioi 0, logLaplaceDensity t x)=logarithmicSmoothingIntegral t := by
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u)*Real.log (u/t)) 0 ht
  simp only [mul_zero, smul_eq_mul] at h
  have he : logLaplaceDensity t = fun x : ℝ => t*(Real.exp (-(t*x))*Real.log ((t*x)/t)) := by
    funext x
    unfold logLaplaceDensity
    rw [mul_div_cancel_left₀ x ht.ne']
    ring_nf
  rw [he, MeasureTheory.integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rfl

theorem logLaplace_initial_bound {t : ℝ} (ht : 0≤t) :
    |∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x| ≤
      t*(∫ x in (0:ℝ)..Real.log 2, |Real.log x|) := by
  have hb : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h := intervalIntegral.norm_integral_le_integral_norm (f:=logLaplaceDensity t) (μ:=volume) hb
  rw [Real.norm_eq_abs] at h
  apply h.trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb (logLaplace_intervalIntegrable t 0 (Real.log 2)).norm
    (intervalIntegral.intervalIntegrable_log'.norm.const_mul t)
  intro x hx
  unfold logLaplaceDensity
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-t*x)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
  calc
    t*Real.exp (-t*x)*|Real.log x| ≤ t*1*|Real.log x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) (abs_nonneg _)
    _ = t*|Real.log x| := by ring

theorem logLaplace_initial_tendsto_zero :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun t : ℝ => t*(∫ x in (0:ℝ)..Real.log 2, |Real.log x|))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Real.norm_eq_abs] using logLaplace_initial_bound ht.le
  · simpa only [zero_mul] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const
        (∫ x in (0:ℝ)..Real.log 2, |Real.log x|)

theorem logLaplace_tail_tendsto {t : ℝ} (ht : 0<t) :
    Tendsto (fun N : ℕ => ∫ x in (Real.log 2)..Real.log (N+2:ℕ), logLaplaceDensity t x)
      atTop (𝓝 (logarithmicSmoothingIntegral t-
        ∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)) := by
  have hn : Tendsto (fun N : ℕ => Real.log (N+2:ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (logLaplace_integrableOn ht) hn).sub_const
    (∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)
  rw [logLaplace_integral_eq ht] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro N
  have he := intervalIntegral.integral_add_adjacent_intervals
    (logLaplace_intervalIntegrable t 0 (Real.log 2))
    (logLaplace_intervalIntegrable t (Real.log 2) (Real.log (N+2:ℕ)))
  dsimp only
  linarith

def logLogCellGap (n : ℕ) : ℝ :=
  if n=0 then 0 else Real.log (Real.log (n+2:ℕ))-Real.log (Real.log (n+1:ℕ))

theorem logLogCellGap_succ_bounds (n : ℕ) :
    0≤logLogCellGap (n+1) ∧ logLogCellGap (n+1)≤1/Real.log (n+2:ℕ) := by
  have h := log_log_unit_increment (x:=((n+2:ℕ):ℝ)) (y:=((n+3:ℕ):ℝ))
    (by exact_mod_cast (show 1<n+2 by omega))
    (by exact_mod_cast (show n+2≤n+3 by omega)) (by push_cast; linarith)
  simpa only [logLogCellGap, if_neg (show n+1≠0 by omega),
    show n+1+2=n+3 by omega, show n+1+1=n+2 by omega] using h

theorem logLogCellGap_tendsto_zero : Tendsto logLogCellGap atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact squeeze_zero (fun n => (logLogCellGap_succ_bounds n).1)
    (fun n => (logLogCellGap_succ_bounds n).2) reciprocal_log_nat_tendsto_zero

theorem logLogCellGap_mean_tendsto_zero :
    Tendsto (primeZetaMean logLogCellGap) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  primeZetaMean_tendsto_zero logLogCellGap_tendsto_zero

theorem logLaplace_cell_mass (t : ℝ) (n : ℕ) :
    (∫ x in (Real.log (n+2:ℕ))..Real.log (n+3:ℕ), t*Real.exp (-t*x))=
      primeZetaKernel t (n+1) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-t*x)) (t*Real.exp (-t*x)) x := by
    convert (((hasDerivAt_id x).const_mul (-t)).exp.neg) using 1
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold primeZetaKernel
  rw [show n+1+1=n+2 by omega, show n+1+2=n+3 by omega,
    Real.rpow_def_of_pos (by positivity : (0:ℝ)<(n+2:ℕ)),
    Real.rpow_def_of_pos (by positivity : (0:ℝ)<(n+3:ℕ))]
  simp only [neg_mul, mul_neg, mul_comm]
  ring

theorem logLaplace_cell_bounds {t : ℝ} (ht : 0≤t) (n : ℕ) :
    Real.log (Real.log (n+2:ℕ))*primeZetaKernel t (n+1) ≤
      (∫ x in (Real.log (n+2:ℕ))..Real.log (n+3:ℕ), logLaplaceDensity t x) ∧
    (∫ x in (Real.log (n+2:ℕ))..Real.log (n+3:ℕ), logLaplaceDensity t x) ≤
      Real.log (Real.log (n+3:ℕ))*primeZetaKernel t (n+1) := by
  have ha : 0<Real.log (n+2:ℕ) := Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have hab : Real.log (n+2:ℕ)≤Real.log (n+3:ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show n+2≤n+3 by omega))
  have hi := logLaplace_intervalIntegrable t (Real.log (n+2:ℕ)) (Real.log (n+3:ℕ))
  have hconst (c : ℝ) : IntervalIntegrable (fun x : ℝ => c*(t*Real.exp (-t*x))) volume
      (Real.log (n+2:ℕ)) (Real.log (n+3:ℕ)) := by
    apply Continuous.intervalIntegrable
    fun_prop
  constructor
  · have h := intervalIntegral.integral_mono_on hab (hconst (Real.log (Real.log (n+2:ℕ)))) hi
      (fun x hx => show Real.log (Real.log (n+2:ℕ))*(t*Real.exp (-t*x))≤logLaplaceDensity t x from by
        unfold logLaplaceDensity
        have hl := Real.log_le_log ha hx.1
        nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg ht (Real.exp_pos (-t*x)).le)])
    rwa [intervalIntegral.integral_const_mul, logLaplace_cell_mass] at h
  · have h := intervalIntegral.integral_mono_on hab hi (hconst (Real.log (Real.log (n+3:ℕ))))
      (fun x hx => show logLaplaceDensity t x≤Real.log (Real.log (n+3:ℕ))*(t*Real.exp (-t*x)) from by
        unfold logLaplaceDensity
        have hl := Real.log_le_log (ha.trans_le hx.1) hx.2
        nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg ht (Real.exp_pos (-t*x)).le)])
    rwa [intervalIntegral.integral_const_mul, logLaplace_cell_mass] at h

theorem logLaplace_finite_cells (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∫ x in (Real.log (n+2:ℕ))..Real.log (n+3:ℕ), logLaplaceDensity t x)=
      ∫ x in (Real.log 2)..Real.log (N+2:ℕ), logLaplaceDensity t x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun n : ℕ => Real.log (n+2:ℕ)) (n:=N)
    (fun k _ => logLaplace_intervalIntegrable t _ _)
  exact h

theorem logLaplace_finite_comparison {t : ℝ} (ht : 0≤t) (N : ℕ) :
    0≤(∫ x in (Real.log 2)..Real.log (N+2:ℕ), logLaplaceDensity t x)-
      (∑ n ∈ Finset.range N, Real.log (Real.log (n+2:ℕ))*primeZetaKernel t (n+1)) ∧
    (∫ x in (Real.log 2)..Real.log (N+2:ℕ), logLaplaceDensity t x)-
      (∑ n ∈ Finset.range N, Real.log (Real.log (n+2:ℕ))*primeZetaKernel t (n+1)) ≤
      ∑ n ∈ Finset.range N, logLogCellGap (n+1)*primeZetaKernel t (n+1) := by
  rw [← logLaplace_finite_cells, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (logLaplace_cell_bounds ht n).1)
  · apply Finset.sum_le_sum
    intro n hn
    have h := (logLaplace_cell_bounds ht n).2
    simp only [logLogCellGap, if_neg (show n+1≠0 by omega),
      show n+1+2=n+3 by omega, show n+1+1=n+2 by omega]
    nlinarith

theorem shifted_sum_tendsto_of_zero {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0=0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f (n+1)) atTop (𝓝 (∑' n, f n)) := by
  have h := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Finset.sum_range_succ', h0, add_zero] using h

theorem logLogModel_shifted_sum_tendsto {t : ℝ} (ht : 0<t) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      Real.log (Real.log (n+2:ℕ))*primeZetaKernel t (n+1)) atTop
      (𝓝 (primeZetaLogLogModel t)) := by
  exact shifted_sum_tendsto_of_zero (primeZetaLogLogModel_summable ht)
    (by simp only [zero_add, Nat.cast_one, Real.log_one, Real.log_zero, zero_mul])

theorem logLogGap_shifted_sum_tendsto {t : ℝ} (ht : 0<t) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, logLogCellGap (n+1)*primeZetaKernel t (n+1))
      atTop (𝓝 (primeZetaMean logLogCellGap t)) := by
  exact shifted_sum_tendsto_of_zero
    (primeZetaMean_summable_of_tendsto logLogCellGap_tendsto_zero ht)
    (by simp [logLogCellGap])

theorem logLaplace_global_comparison {t : ℝ} (ht : 0<t) :
    0≤logarithmicSmoothingIntegral t-
      (∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)-primeZetaLogLogModel t ∧
    logarithmicSmoothingIntegral t-
      (∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)-primeZetaLogLogModel t ≤
      primeZetaMean logLogCellGap t := by
  have h := (logLaplace_tail_tendsto ht).sub (logLogModel_shifted_sum_tendsto ht)
  constructor
  · exact ge_of_tendsto h (Filter.Eventually.of_forall (fun N =>
      (logLaplace_finite_comparison ht.le N).1))
  · have hh := le_of_tendsto (h.sub (logLogGap_shifted_sum_tendsto ht))
      (Filter.Eventually.of_forall (fun N =>
        sub_nonpos.mpr (logLaplace_finite_comparison ht.le N).2))
    exact sub_nonpos.mp hh

theorem logLaplace_tail_error_tendsto_zero :
    Tendsto (fun t : ℝ => logarithmicSmoothingIntegral t-
      (∫ x in (0:ℝ)..Real.log 2, logLaplaceDensity t x)-primeZetaLogLogModel t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero' _ _ logLogCellGap_mean_tendsto_zero
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (logLaplace_global_comparison ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (logLaplace_global_comparison ht).2

theorem logLogModel_sum_integral_error_tendsto_zero :
    Tendsto (fun t : ℝ => primeZetaLogLogModel t-logarithmicSmoothingIntegral t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (logLaplace_initial_tendsto_zero.add logLaplace_tail_error_tendsto_zero).neg
  simp only [zero_add, neg_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun t => by dsimp; ring)

theorem logLogModel_normalized_tendsto_euler :
    Tendsto (fun t : ℝ => primeZetaLogLogModel t+Real.log t) (𝓝[>] (0:ℝ))
      (𝓝 (-Real.eulerMascheroniConstant)) :=
  logLogModel_limit_of_sum_integral_error logLogModel_sum_integral_error_tendsto_zero

theorem primeReciprocal_constants_equal :
    primeReciprocalAbelConstant=primeReciprocalSeriesConstant :=
  primeReciprocal_constants_equal_of_logLogModel_limit logLogModel_normalized_tendsto_euler

theorem log_unit_increment_sharp {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤x+1) :
    Real.log y-Real.log x ≤ 1/x := by
  have hy0 := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx)
  rw [Real.log_div hy0.ne' hx.ne'] at h
  have hr : y/x-1≤1/x := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hx).mpr
    field_simp
    nlinarith
  exact h.trans hr

theorem log_log_unit_increment_sharp {x y : ℝ} (hx : 1<x) (hxy : x≤y) (hy : y≤x+1) :
    0≤Real.log (Real.log y)-Real.log (Real.log x) ∧
      Real.log (Real.log y)-Real.log (Real.log x)≤(1/x)/Real.log x := by
  have ha := Real.log_pos hx
  have hb := Real.log_pos (hx.trans_le hxy)
  have hu := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hu
  have hr : Real.log y/Real.log x-1 = (Real.log y-Real.log x)/Real.log x := by
    field_simp
  rw [hr] at hu
  exact ⟨(log_log_unit_increment hx hxy hy).1,
    hu.trans (div_le_div_of_nonneg_right (log_unit_increment_sharp (by linarith) hxy hy) ha.le)⟩

theorem reciprocalLogCorrection_sharp_bounds (n : ℕ) :
    -(1/(n+2:ℕ):ℝ)*reciprocalLogWeight n≤reciprocalLogCorrection n ∧
      reciprocalLogCorrection n≤0 := by
  let a : ℝ := Real.log (n+2:ℕ)
  let b : ℝ := Real.log (n+3:ℕ)
  have ha : 0<a := Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<n+3 by omega))
  have hstep : b-a≤1/(n+2:ℕ) := log_unit_increment_sharp (by positivity)
    (by exact_mod_cast (show n+2≤n+3 by omega)) (by push_cast; linarith)
  have hu := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hu
  have hw := reciprocalLogWeight_nonneg n
  have hid : b/a-1-a*(1/a-1/b)=(b-a)*(1/a-1/b) := by
    field_simp
    ring
  refine ⟨?_, (reciprocalLogCorrection_bounds n).2⟩
  change -(1/(n+2:ℕ):ℝ)*(1/a-1/b)≤a*(1/a-1/b)-(Real.log b-Real.log a)
  change 0≤1/a-1/b at hw
  nlinarith [mul_le_mul_of_nonneg_right hstep hw]

theorem prime_log_denominator_correction_sum_le_series (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p)≤
      Real.log 2/2+Real.log 3/6+gPrimeLogSum/2 := by
  have he : (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p)=
      (∑ p ∈ s, if p=2 then Real.log 2/2 else 0)+
      (∑ p ∈ s, if p=3 then Real.log 3/6 else 0)+(∑ p ∈ s, gPrimeLogTerm p)/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ p ∈ s, ((if p=2 then Real.log 2/2 else 0)+
        (if p=3 then Real.log 3/6 else 0)+gPrimeLogTerm p/2) :=
          Finset.sum_congr rfl (fun p hp => prime_log_denominator_correction (hs p hp))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
  have h2 : (∑ p ∈ s, if p=2 then Real.log 2/2 else 0)≤Real.log 2/2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have h3 : (∑ p ∈ s, if p=3 then Real.log 3/6 else 0)≤Real.log 3/6 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have hg : (∑ p ∈ s, gPrimeLogTerm p)≤gPrimeLogSum :=
    gPrimeLogTerm_summable.sum_le_tsum s (fun p _ => gPrimeLogTerm_nonneg p)
  rw [he]
  linarith

theorem prime_log_denominator_correction_sum_le_076 (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p)≤(19/25:ℝ) := by
  have h := prime_log_denominator_correction_sum_le_series s hs
  linarith [gPrimeLogSum_enclosure.2, Real.log_two_lt_d9, log_three_enclosure_pass34.2]

theorem prime_log_div_sum_lower_tighter {N : ℕ} (hN : 1≤N) :
    Real.log N-44/25≤∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p := by
  have hc := prime_log_denominator_correction_sum_le_076 (N+1).primesBelow
    (fun p hp => (Nat.mem_primesBelow.mp hp).2)
  linarith [prime_log_pred_sum_lower hN]

theorem reciprocalLogWeight_shifted_tsum (N : ℕ) :
    (∑' i : ℕ, reciprocalLogWeight (i+N))=1/Real.log (N+2:ℕ) := by
  have hs := (summable_nat_add_iff N).mpr reciprocalLogWeight_summable
  have h := (tendsto_const_nhds (x:=(1/Real.log (N+2:ℕ):ℝ))).sub (reciprocal_log_nat_tendsto_zero.comp (tendsto_add_atTop_nat N))
  simp only [sub_zero] at h
  have ht : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, reciprocalLogWeight (i+N))
      atTop (𝓝 (1/Real.log (N+2:ℕ))) := by
    apply h.congr'
    apply Filter.Eventually.of_forall
    intro k
    dsimp only [Function.comp_apply]
    simpa only [Nat.add_comm] using (reciprocalLogWeight_sum N k).symm
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht

theorem primeReciprocalAbel_tail_of_log_bounds (n : ℕ) {a b : ℝ}
    (hE : ∀ N : ℕ, n+2≤N → a≤primeLogError N ∧ primeLogError N≤b) :
    (a-1/(n+2:ℕ):ℝ)/Real.log (n+2:ℕ)≤
      (∑' i : ℕ, primeReciprocalAbelTerm i)-∑ i ∈ Finset.range n, primeReciprocalAbelTerm i ∧
    (∑' i : ℕ, primeReciprocalAbelTerm i)-∑ i ∈ Finset.range n, primeReciprocalAbelTerm i≤
      b/Real.log (n+2:ℕ) := by
  have hs := (summable_nat_add_iff n).mpr primeReciprocalAbelTerm_summable
  have hw := (summable_nat_add_iff n).mpr reciprocalLogWeight_summable
  have hp (i : ℕ) : (a-1/(n+2:ℕ):ℝ)*reciprocalLogWeight (i+n)≤primeReciprocalAbelTerm (i+n) ∧
      primeReciprocalAbelTerm (i+n)≤b*reciprocalLogWeight (i+n) := by
    have he := hE (i+n+2) (by omega)
    have hc := reciprocalLogCorrection_sharp_bounds (i+n)
    have hpos := reciprocalLogWeight_nonneg (i+n)
    have hi : (1/(i+n+2:ℕ):ℝ)≤1/(n+2:ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n+2 ≤ i+n+2 by omega))
    unfold primeReciprocalAbelTerm
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right he.1 hpos, mul_le_mul_of_nonneg_right hi hpos]
    · nlinarith [mul_le_mul_of_nonneg_right he.2 hpos]
  have hlo := Summable.tsum_le_tsum (fun i => (hp i).1) (hw.mul_left (a-1/(n+2:ℕ):ℝ)) hs
  have hhi := Summable.tsum_le_tsum (fun i => (hp i).2) hs (hw.mul_left b)
  rw [tsum_mul_left, reciprocalLogWeight_shifted_tsum] at hlo hhi
  have he := primeReciprocalAbelTerm_summable.sum_add_tsum_nat_add n
  constructor <;> simp only [div_eq_mul_inv, one_mul] at * <;> linarith

theorem primeReciprocal_centered_of_log_bounds (n : ℕ) {a b : ℝ}
    (hE : ∀ N : ℕ, n+2≤N → a≤primeLogError N ∧ primeLogError N≤b) :
    (a-b)/Real.log (n+2:ℕ)≤
      primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ))-primeReciprocalSeriesConstant ∧
    primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ))-primeReciprocalSeriesConstant≤
      (b-a+1/(n+2:ℕ):ℝ)/Real.log (n+2:ℕ) := by
  have hl : 0<Real.log (n+2:ℕ) := Real.log_pos (by exact_mod_cast (show 1<n+2 by omega))
  have he := hE (n+2) le_rfl
  have hlo := div_le_div_of_nonneg_right he.1 hl.le
  have hhi := div_le_div_of_nonneg_right he.2 hl.le
  have ht := primeReciprocalAbel_tail_of_log_bounds n hE
  rw [← primeReciprocal_constants_equal, primeReciprocal_abel_identity]
  unfold primeReciprocalAbelConstant
  constructor <;> simp only [div_eq_mul_inv] at * <;> nlinarith

theorem primeReciprocalError_ceil_of_log_bounds {z a b : ℝ} (hz : 3≤z)
    (hE : ∀ N : ℕ, ⌈z⌉₊-3+2≤N → a≤primeLogError N ∧ primeLogError N≤b) :
    |primeReciprocalError z|≤
      (b-a+1/(⌈z⌉₊-3+2:ℕ):ℝ)/Real.log (⌈z⌉₊-3+2:ℕ) := by
  have hc : 3≤⌈z⌉₊ := by
    have h : (3:ℝ)≤⌈z⌉₊ := hz.trans (Nat.le_ceil z)
    exact_mod_cast h
  let n := ⌈z⌉₊-3
  have hn : n+3=⌈z⌉₊ := by dsimp [n]; omega
  have hlow : ((n+2:ℕ):ℝ)≤z := by
    have h := Nat.ceil_lt_add_one (by linarith : 0≤z)
    rw [← hn] at h
    push_cast at h ⊢
    linarith
  have hupp : z≤((n+2:ℕ):ℝ)+1 := by
    have h := Nat.le_ceil z
    rw [← hn] at h
    push_cast at h ⊢
    linarith
  have hl := log_log_unit_increment_sharp
    (show (1:ℝ)<(n+2:ℕ) by exact_mod_cast (show 1<n+2 by omega)) hlow hupp
  have he := primeReciprocal_centered_of_log_bounds n hE
  have hid : primeReciprocalError z =
      (primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ))-primeReciprocalSeriesConstant)-
        (Real.log (Real.log z)-Real.log (Real.log (n+2:ℕ))) := by
    rw [hn]
    unfold primeReciprocalError primeReciprocalSum
    ring
  rw [hid, abs_le]
  change -((b-a+1/(n+2:ℕ):ℝ)/Real.log (n+2:ℕ))≤_ ∧
    _≤(b-a+1/(n+2:ℕ):ℝ)/Real.log (n+2:ℕ)
  constructor <;> simp only [div_eq_mul_inv] at he hl ⊢ <;> nlinarith

end
end TwinJacobsthal.Pass100Replay
