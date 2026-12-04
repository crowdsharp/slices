import TwinJacobsthal.Pass146FrontierDensity

namespace TwinJacobsthal.Pass155
open Pass126 Pass127 Pass137 Pass146
noncomputable section

private def endpointError (L : ℝ) : ℝ := (104/125)/(L-1)

private def endpointExponent (Lx Ly : ℝ) : ℝ :=
  2*endpointError Lx+2*endpointError Ly+1/500000000

/-- Normalized density factor with a separate log-height bound for each endpoint. -/
def endpointMultiplier (Lx Ly : ℝ) : ℝ :=
  (800000/799999)/(1-endpointExponent Lx Ly)

private theorem endpoint_error_bounds {L : ℝ} (hL : 6000 ≤ L) :
    0 ≤ endpointError L ∧ endpointError L ≤ (104/125)/5999 := by
  unfold endpointError
  exact ⟨div_nonneg (by norm_num) (by linarith),
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)⟩

private theorem endpoint_exponent_bounds {Lx Ly : ℝ} (hx : 6000 ≤ Lx) (hy : 6000 ≤ Ly) :
    0 ≤ endpointExponent Lx Ly ∧ endpointExponent Lx Ly < 1 := by
  obtain ⟨hx₀,hx₁⟩ := endpoint_error_bounds hx
  obtain ⟨hy₀,hy₁⟩ := endpoint_error_bounds hy
  unfold endpointExponent
  exact ⟨by linarith only [hx₀,hy₀],by linarith only [hx₁,hy₁]⟩

private theorem endpoint_cutoff {L x : ℝ} (hL : 6000 ≤ L) (hx : L ≤ Real.log x) (hx₀ : 0 < x) :
    Real.exp (L-1)+1 ≤ x ∧ 1000000001 ≤ x := by
  have h := (Real.le_log_iff_exp_le hx₀).mp hx
  have hpos : 0 ≤ L-1 := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (L-1)).le
  rw [← Real.exp_add,sub_add_cancel] at he
  have hx' : Real.exp (L-1)+1 ≤ x := by
    linarith only [h,he,Real.one_le_exp hpos]
  have hf := Real.sum_le_exp_of_nonneg (x := (5999:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hf
  have hg := Real.exp_le_exp.mpr (show (5999:ℝ) ≤ L-1 by linarith)
  exact ⟨hx',by linarith only [hf,hg,hx']⟩

private theorem endpoint_prime_error {L x : ℝ} (hL : 6000 ≤ L)
    (hx : Real.exp (L-1)+1 ≤ x) : |Pass100Replay.primeReciprocalError x| ≤ endpointError L := by
  have h := reciprocal_error_after (show (100:ℝ) ≤ L-1 by linarith) hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold endpointError
  have he : (208/125:ℝ)/(L-1) = 2*((104/125)/(L-1)) := by ring
  rw [he] at h
  linarith only [h]

private theorem mertens_endpoint_ratio {x y ex ey : ℝ} (hx : 1 < x) (hy : 1 < y)
    (heX : |Pass100Replay.primeReciprocalError x| ≤ ex)
    (heY : |Pass100Replay.primeReciprocalError y| ≤ ey) :
    mertensProduct x * Real.log x ≤
      Real.exp (ex+ey+1/(x-1))*(mertensProduct y * Real.log y) := by
  have hu := Pass100Replay.mertensProduct_log_upper_of_prime_error hx (abs_le.mp heX).1
  have hl := Pass100Replay.mertensProduct_log_lower_of_prime_error hy (abs_le.mp heY).2
  have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos (ex+ey+1/(x-1))).le
  rw [← Real.exp_add] at hm
  have he : ex+ey+1/(x-1)+(-Real.eulerMascheroniConstant-ey) =
      -Real.eulerMascheroniConstant+ex+1/(x-1) := by ring
  rw [he] at hm
  exact hu.trans hm

theorem density_ratio_at_endpoints {Lx Ly x y : ℝ} (hLx : 6000 ≤ Lx) (hLy : 6000 ≤ Ly)
    (hx₀ : 0 < x) (hy₀ : 0 < y) (hx : Lx ≤ Real.log x) (hy : Ly ≤ Real.log y) :
    sieveV x/sieveV y ≤ endpointMultiplier Lx Ly*(Real.log y/Real.log x)^2 := by
  obtain ⟨hcutx,hbigx⟩ := endpoint_cutoff hLx hx hx₀
  obtain ⟨hcuty,hbigy⟩ := endpoint_cutoff hLy hy hy₀
  have hx₁ : 1 < x := by linarith
  have hy₁ : 1 < y := by linarith
  have hX := (Pass100Replay.mertensProduct_log_pos hx₁).le
  have hY := (Pass100Replay.mertensProduct_log_pos hy₁).le
  have hm := mertens_endpoint_ratio hx₁ hy₁
    (endpoint_prime_error hLx hcutx) (endpoint_prime_error hLy hcuty)
  have hsq := pow_le_pow_left₀ hX hm 2
  rw [mul_pow (Real.exp _) _,sq (Real.exp _),← Real.exp_add] at hsq
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1000000000)
    (show (1000000000:ℝ) ≤ x-1 by linarith)
  have ha : endpointError Lx+endpointError Ly+1/(x-1)+
      (endpointError Lx+endpointError Ly+1/(x-1)) ≤ endpointExponent Lx Ly := by
    unfold endpointExponent
    linarith only [he]
  have hd := endpoint_exponent_bounds hLx hLy
  have hex := (Real.exp_le_exp.mpr ha).trans (Real.exp_bound_div_one_sub_of_interval hd.1 hd.2)
  have hp := hsq.trans (mul_le_mul_of_nonneg_right hex (sq_nonneg _))
  have ht := twin_partial_ratio (by linarith : 200000 ≤ x) (by linarith : 3 < y)
  have hr := mul_le_mul ht hp (sq_nonneg _) (by
    have hy := twinPrimePartialProduct_pos ⌈y⌉₊
    positivity : 0 ≤ (800000/799999:ℝ)*twinPrimePartialProduct ⌈y⌉₊)
  have hnorm : sieveV x*(Real.log x)^2 ≤ endpointMultiplier Lx Ly*(sieveV y*(Real.log y)^2) := by
    rw [sieveV_factorization (by linarith : 3 < x),sieveV_factorization (by linarith : 3 < y)]
    have h := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 12)
    unfold endpointMultiplier
    convert h using 1 <;> ring
  have hl : 0 < Real.log x := by linarith
  apply (div_le_iff₀ (sieveV_pos _)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  convert hnorm using 1
  field_simp [hl.ne']
  ring

theorem endpoint_multiplier_antitone {Lx Ly Mx My : ℝ}
    (hLx : 6000 ≤ Lx) (hLy : 6000 ≤ Ly) (hx : Lx ≤ Mx) (hy : Ly ≤ My) :
    endpointMultiplier Mx My ≤ endpointMultiplier Lx Ly := by
  have herr {L M : ℝ} (hL : 6000 ≤ L) (h : L ≤ M) : endpointError M ≤ endpointError L :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h := (endpoint_exponent_bounds hLx hLy).2
  unfold endpointMultiplier
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  unfold endpointExponent
  linarith only [herr hLx hx,herr hLy hy]

theorem endpoint_multiplier_eq_common (L : ℝ) :
    endpointMultiplier L L = frontierMultiplier L := by
  unfold endpointMultiplier endpointExponent frontierMultiplier
  congr 1
  change 1-(2*endpointError L+2*endpointError L+1/500000000) =
    1-(4*endpointError L+1/500000000)
  ring

theorem endpoint_multiplier_bounds :
    endpointMultiplier 6000 14188 ≤ 1000397/1000000 ∧
    endpointMultiplier 6000 42519 ≤ 1000318/1000000 ∧
    endpointMultiplier 6000 9600016 ≤ 1000279/1000000 ∧
    endpointMultiplier 14188 42519 ≤ 1000158/1000000 ∧
    endpointMultiplier 42519 9600016 ≤ 1000041/1000000 ∧
    endpointMultiplier 6590 42519 ≤ 1000294/1000000 ∧
    endpointMultiplier 378310 9600016 ≤ 1000006/1000000 := by
  norm_num [endpointMultiplier,endpointExponent,endpointError]

/-- Charge a recursive endpoint by the product of its own mesh ratios. -/
theorem recursive_density_at_endpoints (z : ℝ) (prime row bin : ℕ → ℕ) (n : ℕ)
    (hz : 1 < z) (hrows : ∀ d < n, 0 < row d ∧ 0 < bin d)
    (hpath : ∀ d < n, prime d ∈
      primeBin (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d+1))
        (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d)))
    {Lx Ly : ℝ} (hLx : 6000 ≤ Lx) (hLy : 6000 ≤ Ly) (hroot : Ly ≤ Real.log z)
    (hbranch : Lx ≤ (∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1))*Real.log z) :
    let x := if n=0 then z else (prime (n-1):ℝ)
    let ratio := ∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1)
    sieveV x/sieveV z ≤ endpointMultiplier Lx Ly*(1/ratio)^2 := by
  let x := if n=0 then z else (prime (n-1):ℝ)
  let ratio := ∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1)
  have hx₀ : 0 < x := by
    by_cases hn : n=0
    · simpa [x,hn] using (show 0 < z by linarith)
    · have hp := (mem_primeBin.mp (hpath (n-1) (by omega))).1.pos
      simpa only [x,if_neg hn] using (show (0:ℝ) < prime (n-1) by exact_mod_cast hp)
  have hpathLog : ratio*Real.log z ≤ Real.log x :=
    recursive_branch_log_lower z prime row bin n hz hrows hpath
  have hpos : 0 < ratio := by
    apply Finset.prod_pos
    intro d hd
    have hr : (0:ℝ) < row d := by exact_mod_cast (hrows d (Finset.mem_range.mp hd)).1
    exact div_pos hr (by positivity)
  have hlx : 0 < Real.log x := by linarith only [hpathLog,hbranch,hLx]
  have hs : Real.log z/Real.log x ≤ 1/ratio := by
    apply (div_le_div_iff₀ hlx hpos).mpr
    linarith only [hpathLog]
  have hc : 0 ≤ endpointMultiplier Lx Ly := by
    unfold endpointMultiplier
    exact div_nonneg (by norm_num) (sub_nonneg.mpr (endpoint_exponent_bounds hLx hLy).2.le)
  exact (density_ratio_at_endpoints hLx hLy hx₀ (by linarith) (hbranch.trans hpathLog) hroot).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Real.log_pos hz).le hlx.le) hs 2) hc)

end
end TwinJacobsthal.Pass155
