import TwinJacobsthal.Pass127DensityRatio
import TwinJacobsthal.Pass137BranchHeights

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass137
noncomputable section

private def frontierError (L : ℝ) : ℝ := (104/125)/(L-1)

private def frontierExponent (L : ℝ) : ℝ := 4*frontierError L+1/500000000

/-- A common normalized density factor at log height L. -/
def frontierMultiplier (L : ℝ) : ℝ :=
  (800000/799999)/(1-frontierExponent L)

private theorem frontier_exponent_bounds {L : ℝ} (hL : 6000 ≤ L) :
    0 ≤ frontierExponent L ∧ frontierExponent L < 1 := by
  have hpos : 0 < L-1 := by linarith
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 104/125 by norm_num)
    (show (0:ℝ) < 5999 by norm_num) (show (5999:ℝ) ≤ L-1 by linarith)
  unfold frontierExponent frontierError
  exact ⟨by positivity, by linarith⟩

private theorem frontier_cutoff {L x : ℝ} (hL : 6000 ≤ L) (hx : L ≤ Real.log x) (hx₀ : 0 < x) :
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

private theorem frontier_prime_error {L x : ℝ} (hL : 6000 ≤ L)
    (hx : Real.exp (L-1)+1 ≤ x) : |Pass100Replay.primeReciprocalError x| ≤ frontierError L := by
  have h := reciprocal_error_after (show (100:ℝ) ≤ L-1 by linarith) hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold frontierError
  have he : (208/125:ℝ)/(L-1) = 2*((104/125)/(L-1)) := by ring
  rw [he] at h
  linarith only [h]

theorem density_ratio_at_frontier {L x y : ℝ} (hL : 6000 ≤ L) (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : L ≤ Real.log x) (hy : L ≤ Real.log y) :
    sieveV x/sieveV y ≤ frontierMultiplier L*(Real.log y/Real.log x)^2 := by
  obtain ⟨hcutx,hbigx⟩ := frontier_cutoff hL hx hx₀
  obtain ⟨hcuty,hbigy⟩ := frontier_cutoff hL hy hy₀
  have hx₁ : 1 < x := by linarith
  have hy₁ : 1 < y := by linarith
  have hX := (Pass100Replay.mertensProduct_log_pos hx₁).le
  have hY := (Pass100Replay.mertensProduct_log_pos hy₁).le
  have hm := mertens_normalized_ratio hx₁ hy₁
    (frontier_prime_error hL hcutx) (frontier_prime_error hL hcuty)
  have hsq := pow_le_pow_left₀ hX hm 2
  rw [mul_pow (Real.exp _) _,sq (Real.exp _),← Real.exp_add] at hsq
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1000000000)
    (show (1000000000:ℝ) ≤ x-1 by linarith)
  have ha : 2*frontierError L+1/(x-1)+(2*frontierError L+1/(x-1)) ≤
      frontierExponent L := by
    unfold frontierExponent
    linarith only [he]
  have hd := frontier_exponent_bounds hL
  have hex := (Real.exp_le_exp.mpr ha).trans (Real.exp_bound_div_one_sub_of_interval hd.1 hd.2)
  have hp := hsq.trans (mul_le_mul_of_nonneg_right hex (sq_nonneg _))
  have ht := twin_partial_ratio (by linarith : 200000 ≤ x) (by linarith : 3 < y)
  have hr := mul_le_mul ht hp (sq_nonneg _) (by
    have hy := twinPrimePartialProduct_pos ⌈y⌉₊
    positivity : 0 ≤ (800000/799999:ℝ)*twinPrimePartialProduct ⌈y⌉₊)
  have hnorm : sieveV x*(Real.log x)^2 ≤ frontierMultiplier L*(sieveV y*(Real.log y)^2) := by
    rw [sieveV_factorization (by linarith : 3 < x),sieveV_factorization (by linarith : 3 < y)]
    have h := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 12)
    unfold frontierMultiplier
    convert h using 1 <;> ring
  have hl : 0 < Real.log x := by linarith
  apply (div_le_iff₀ (sieveV_pos _)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  convert hnorm using 1
  field_simp [hl.ne']
  <;> ring

theorem frontier_multiplier_bounds :
    frontierMultiplier 6000 ≤ 1000557/1000000 ∧
    frontierMultiplier 14188 ≤ 1000237/1000000 ∧
    frontierMultiplier 42519 ≤ 1000081/1000000 := by
  norm_num [frontierMultiplier,frontierExponent,frontierError]

/-- Charge a recursive endpoint by the product of its own mesh ratios. -/
theorem recursive_density_at_frontier (z : ℝ) (prime row bin : ℕ → ℕ) (n : ℕ)
    (hz : 1 < z) (hrows : ∀ d < n, 0 < row d ∧ 0 < bin d)
    (hpath : ∀ d < n, prime d ∈
      primeBin (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d+1))
        (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d)))
    {L : ℝ} (hL : 6000 ≤ L) (hroot : L ≤ Real.log z)
    (hbranch : L ≤ (∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1))*Real.log z) :
    let x := if n=0 then z else (prime (n-1):ℝ)
    let ratio := ∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1)
    sieveV x/sieveV z ≤ frontierMultiplier L*(1/ratio)^2 := by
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
  have hlx : 0 < Real.log x := by linarith only [hpathLog,hbranch,hL]
  have hs : Real.log z/Real.log x ≤ 1/ratio := by
    apply (div_le_div_iff₀ hlx hpos).mpr
    linarith only [hpathLog]
  have hc : 0 ≤ frontierMultiplier L := by
    unfold frontierMultiplier
    exact div_nonneg (by norm_num) (sub_nonneg.mpr (frontier_exponent_bounds hL).2.le)
  exact (density_ratio_at_frontier hL hx₀ (by linarith) (hbranch.trans hpathLog) hroot).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Real.log_pos hz).le hlx.le) hs 2) hc)

end
end TwinJacobsthal.Pass146
