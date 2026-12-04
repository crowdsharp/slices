import TwinJacobsthal.Pass109Mass
import TwinJacobsthal.Pass100VGlobal
open Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass109
noncomputable section

theorem reciprocal_error {z : ℝ} (hz : 100000000000010≤z) :
    |Pass100Replay.primeReciprocalError z| ≤ (666/1000)/Real.log (z-1) := by
  have hc : 100000000000010≤⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  let N : ℕ := ⌈z⌉₊-3+2
  have hN : 100000000000000≤N := by dsimp [N]; omega
  have he : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNr : (10000:ℝ)≤N := by exact_mod_cast (show 10000≤N by omega)
  have hNz : z-1≤(N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← he] at h
    push_cast at h
    linarith
  have hl : 0<Real.log (z-1) := Real.log_pos (by linarith)
  have hlog : Real.log (z-1)≤Real.log N := Real.log_le_log (by linarith) hNz
  have hi : (1/(N:ℝ))≤1/10000 := one_div_le_one_div_of_le (by norm_num) hNr
  have hn : (-(968/1000):ℝ)-(-(16337/10000))+1/(N:ℝ)≤666/1000 := by linarith
  have h := Pass100Replay.primeReciprocalError_ceil_of_log_bounds (a:=-(16337/10000:ℝ)) (b:=(-(968/1000):ℝ))
    (by linarith : 3≤z) (by
      intro k hk
      have h180 := hN.trans hk
      unfold Pass100Replay.primeLogError Pass100Replay.primeLogPartial
      constructor <;> linarith only [prime_log_mass_lower (N:=k) (by omega),
        Pass105.prime_log_mass_upper_fractional (by omega : 4000000≤k)])
  exact h.trans ((div_le_div_of_nonneg_right hn (hl.trans_le hlog).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hl hlog))

private theorem scaled (L : ℝ) : (83/50)/(1660/666*L)=(666/1000)/L := by
  by_cases h : L=0
  · simp [h]
  · field_simp
    <;> ring

theorem upper_after {z : ℝ} (hz : Real.exp 157+1≤z)
    (hM : mertensProduct z*Real.log z ≤ Real.exp (-Real.eulerMascheroniConstant+
      (666/1000)/Real.log (z-1)+1/(z-1))) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧ sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hL : 157≤Real.log (z-1) := by
    simpa using Real.log_le_log (Real.exp_pos _) (show Real.exp 157 ≤ z-1 by linarith)
  have he := Real.sum_le_exp_of_nonneg (x:=(157:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hz0 : 1000000 ≤ z-1 := by linarith
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000) hz0
  have ha := Pass95.upper_tail_arithmetic (L:=1660/666*Real.log (z-1)) (by linarith)
    eulerMascheroniConstant_enclosure_pass34.1 (le_refl (66016325/100000000:ℝ)) hd
  rw [scaled] at ha
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    have : (40000:ℝ)≤⌈z⌉₊ := (show (40000:ℝ)≤z by linarith).trans (Nat.le_ceil z)
    exact_mod_cast this)).2
  have hv := sieveV_normalized_eq_twin_partial (by linarith : 3<z)
  have heq := (div_eq_iff (show 12*(mertensProduct z)^2≠0 by
    have := mertensPartialProduct_pos ⌈z⌉₊; change 12*(mertensPartialProduct ⌈z⌉₊)^2≠0; positivity)).mp hv
  have hpos : 0 ≤ mertensProduct z*Real.log z := mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith))
  have hsq := pow_le_pow_left₀ hpos hM 2
  have hh := mul_le_mul (hr.trans (show (66016325/100000000:ℝ) ≤ 66016325/100000000+1/(z-1) by
    have : 0 ≤ 1/(z-1) := by positivity
    linarith)) hsq (sq_nonneg _) (by positivity)
  have H : sieveV z*(Real.log z)^2 ≤ 2518824/1000000 := by rw [heq]; nlinarith only [hh,ha]
  exact ⟨H,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans H⟩
theorem upper_both_after_exp157 {z : ℝ} (hz : Real.exp 157+1≤z) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
    sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have he := Real.sum_le_exp_of_nonneg (x:=(157:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hz0 : 100000000000010 ≤ z := by linarith
  exact upper_after hz (Pass100Replay.mertensProduct_log_upper_of_prime_error
    (by linarith) (abs_le.mp (reciprocal_error hz0)).1)

end
end TwinJacobsthal.Pass109
