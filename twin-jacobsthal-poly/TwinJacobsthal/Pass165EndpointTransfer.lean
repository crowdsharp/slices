import TwinJacobsthal.Pass163EndpointWindow
import TwinJacobsthal.Pass121VTail

namespace TwinJacobsthal.Pass165
open Pass126 Pass127 Pass163
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

def endpointError (L : ℝ) : ℝ := (665701/1000000)/(L-1)

def densityExponent (Lx Ly : ℝ) : ℝ := 2*(endpointError Lx+endpointError Ly)+2/10^14

def densityMultiplier (Lx Ly : ℝ) : ℝ := (800000/799999)/(1-densityExponent Lx Ly)

private theorem cutoff_size {x L : ℝ} (hx : 0 < x) (hL : 101 ≤ L) (hl : L ≤ Real.log x) :
    Real.exp (L-1)+1 ≤ x ∧ 100000000000010 ≤ x := by
  have he := (Real.le_log_iff_exp_le hx).mp hl
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (L-1)).le
  rw [← Real.exp_add,sub_add_cancel] at hm
  have h₁ : Real.exp (L-1)+1 ≤ x := by
    linarith only [he,hm,Real.one_le_exp (by linarith : 0 ≤ L-1)]
  have hseries := Real.sum_le_exp_of_nonneg (x:=(100:ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at hseries
  have hmono := Real.exp_le_exp.mpr (show (100:ℝ) ≤ L-1 by linarith)
  exact ⟨h₁,by linarith only [h₁,hseries,hmono]⟩

theorem reciprocal_error_at_low_endpoint {x L : ℝ} (hx : 0 < x) (hL : 101 ≤ L)
    (hl : L ≤ Real.log x) : |Pass100Replay.primeReciprocalError x| ≤ endpointError L := by
  obtain ⟨hcut,hbig⟩ := cutoff_size hx hL hl
  have hlog : L-1 ≤ Real.log (x-1) := by
    simpa using Real.log_le_log (Real.exp_pos (L-1)) (show Real.exp (L-1) ≤ x-1 by linarith)
  exact (Pass121.reciprocal_error hbig).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog)

private theorem endpoint_error_antitone {L M : ℝ} (hL : 101 ≤ L) (h : L ≤ M) :
    endpointError M ≤ endpointError L :=
  div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

private theorem density_exponent_bounds {Lx Ly : ℝ} (hLx : 101 ≤ Lx) (hLy : 101 ≤ Ly) :
    0 ≤ densityExponent Lx Ly ∧ densityExponent Lx Ly < 1 := by
  have hx : 0 ≤ endpointError Lx := div_nonneg (by norm_num) (by linarith)
  have hy : 0 ≤ endpointError Ly := div_nonneg (by norm_num) (by linarith)
  have hux : endpointError Lx ≤ (665701/100000000:ℝ) :=
    (endpoint_error_antitone (by norm_num : (101:ℝ) ≤ 101) hLx).trans_eq (by norm_num [endpointError])
  have huy : endpointError Ly ≤ (665701/100000000:ℝ) :=
    (endpoint_error_antitone (by norm_num : (101:ℝ) ≤ 101) hLy).trans_eq (by norm_num [endpointError])
  unfold densityExponent
  constructor <;> linarith only [hx,hy,hux,huy]

theorem density_multiplier_antitone {Lx Ly Mx My : ℝ}
    (hLx : 101 ≤ Lx) (hLy : 101 ≤ Ly) (hx : Lx ≤ Mx) (hy : Ly ≤ My) :
    densityMultiplier Mx My ≤ densityMultiplier Lx Ly := by
  unfold densityMultiplier
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith only [(density_exponent_bounds hLx hLy).2])
  unfold densityExponent
  linarith only [endpoint_error_antitone hLx hx,endpoint_error_antitone hLy hy]

theorem density_ratio_at_low_endpoints {x y Lx Ly : ℝ}
    (hx₀ : 0 < x) (hy₀ : 0 < y) (hLx : 101 ≤ Lx) (hLy : 101 ≤ Ly)
    (hx : Lx ≤ Real.log x) (hy : Ly ≤ Real.log y) :
    sieveV x/sieveV y ≤ densityMultiplier Lx Ly*(Real.log y/Real.log x)^2 := by
  have hxB := (cutoff_size hx₀ hLx hx).2
  have hyB := (cutoff_size hy₀ hLy hy).2
  have hx₁ : 1 < x := by linarith
  have hy₁ : 1 < y := by linarith
  have heX := reciprocal_error_at_low_endpoint hx₀ hLx hx
  have heY := reciprocal_error_at_low_endpoint hy₀ hLy hy
  let e := endpointError Lx+endpointError Ly+1/(x-1)
  have hu := Pass100Replay.mertensProduct_log_upper_of_prime_error hx₁ (abs_le.mp heX).1
  have hl := Pass100Replay.mertensProduct_log_lower_of_prime_error hy₁ (abs_le.mp heY).2
  have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos e).le
  rw [← Real.exp_add, show e + (-Real.eulerMascheroniConstant-endpointError Ly) =
    -Real.eulerMascheroniConstant+endpointError Lx+1/(x-1) by unfold e; ring] at hm
  have hs := pow_le_pow_left₀ (Pass100Replay.mertensProduct_log_pos hx₁).le (hu.trans hm) 2
  rw [mul_pow (Real.exp _) _,sq (Real.exp _),← Real.exp_add] at hs
  have hb : (1:ℝ)/(x-1) ≤ 1/10^14 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hex := (Real.exp_le_exp.mpr (show e+e ≤ densityExponent Lx Ly by
    unfold e densityExponent
    linarith only [hb])).trans
      (Real.exp_bound_div_one_sub_of_interval
        (density_exponent_bounds hLx hLy).1 (density_exponent_bounds hLx hLy).2)
  have hM := hs.trans (mul_le_mul_of_nonneg_right hex (sq_nonneg _))
  have hT := twin_partial_ratio (by linarith : 200000 ≤ x) (by linarith : 3 < y)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hT hM (sq_nonneg _) (by
    have := twinPrimePartialProduct_pos ⌈y⌉₊
    positivity : 0 ≤ (800000/799999:ℝ)*twinPrimePartialProduct ⌈y⌉₊)) (by norm_num : (0:ℝ) ≤ 12)
  have hnorm : sieveV x*(Real.log x)^2 ≤ densityMultiplier Lx Ly*(sieveV y*(Real.log y)^2) := by
    rw [sieveV_factorization (by linarith : 3 < x),sieveV_factorization (by linarith : 3 < y)]
    unfold densityMultiplier
    convert h using 1 <;> ring
  have hpos : 0 < Real.log x := Real.log_pos hx₁
  apply (div_le_iff₀ (sieveV_pos y)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  convert hnorm using 1
  field_simp [hpos.ne']
  ring

theorem manuscript_mesh_log_lower {z : ℝ} (hz : 1 < z) (hlog : 6000 ≤ Real.log z)
    {i j : ℕ} (hi : 4374 ≤ i) (hj : 0 < j) (hjb : j ≤ 32256) :
    813 ≤ Real.log (meshCut z i j) := by
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hJ : (j:ℝ) ≤ 32256 := by exact_mod_cast hjb
  have hI : (4374:ℝ) ≤ i := by exact_mod_cast hi
  rw [meshCut,Real.log_rpow (by linarith : 0 < z),div_mul_eq_mul_div]
  apply (le_div_iff₀ hjR).mpr
  have h := mul_le_mul hI hlog (by norm_num) (Nat.cast_nonneg _)
  linarith only [h,hJ]

theorem manuscript_mesh_density {z x : ℝ} (hz : 1 < z) (hlog : 6000 ≤ Real.log z)
    {i j : ℕ} (hi : 4374 ≤ i) (hj : 0 < j) (hjb : j ≤ 32256)
    (hx : meshCut z i j ≤ x) :
    (i:ℝ)^2*(sieveV x/sieveV z) ≤ (10019/10000:ℝ)*(j:ℝ)^2 := by
  have hx₀ := (meshCut_pos (by linarith : 0 < z) i j).trans_le hx
  have hc := manuscript_mesh_log_lower hz hlog hi hj hjb
  have hl := hc.trans (Real.log_le_log (meshCut_pos (by linarith : 0 < z) i j) hx)
  have hratio := density_ratio_at_low_endpoints hx₀ (show 0 < z by linarith)
    (by norm_num : (101:ℝ) ≤ 813) (by norm_num : (101:ℝ) ≤ 6000) hl hlog
  have hK : densityMultiplier 813 6000 ≤ (10019/10000:ℝ) := by
    norm_num [densityMultiplier,densityExponent,endpointError]
  have hg := hratio.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
  have hscale := log_scale_above_mesh hz (show 0 < i by omega) hj hx
  have hp := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg i) (Real.log_pos hz).le) hscale.2 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hscale.1)
  calc
    _ ≤ ((i:ℝ)^2*((10019/10000:ℝ)*(Real.log z/Real.log x)^2))*(Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) (sq_nonneg _)
    _ = (10019/10000:ℝ)*((i:ℝ)*Real.log z)^2 := by field_simp [hscale.1.ne']; ring
    _ ≤ (10019/10000:ℝ)*((j:ℝ)*Real.log x)^2 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring

theorem manuscript_mesh_prime_error {z : ℝ} (hz : 1 < z) (hlog : 6000 ≤ Real.log z)
    {i j : ℕ} (hi : 4374 ≤ i) (hj : 0 < j) (hjb : j ≤ 32256) :
    |2*primeReciprocalSum (meshCut z i j)-2*Real.log (Real.log (meshCut z i j))-
      2*Pass100Replay.primeReciprocalSeriesConstant| ≤ (164/100000:ℝ) := by
  have h := reciprocal_error_at_low_endpoint (meshCut_pos (by linarith : 0 < z) i j)
    (by norm_num : (101:ℝ) ≤ 813) (manuscript_mesh_log_lower hz hlog hi hj hjb)
  have hb := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have he : 2*endpointError 813 ≤ (164/100000:ℝ) := by norm_num [endpointError]
  have h' := hb.trans he
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul] at h'
  convert h' using 1
  unfold Pass100Replay.primeReciprocalError
  ring

end
end TwinJacobsthal.Pass165
