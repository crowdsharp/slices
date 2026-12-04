import TwinJacobsthal.Pass212PrimePowers
import TwinJacobsthal.Pass207PrimeLog

namespace TwinJacobsthal.Pass212
open Pass168 Pass173 Pass205
open scoped BigOperators
noncomputable section

theorem exp199div10_large : (400000000:ℝ)≤Real.exp (199/10) := by
  have h := Real.sum_le_exp_of_nonneg (x:=(199/10:ℝ)) (by norm_num) 30
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

/-- An explicit Chebyshev enclosure from logarithmic index 18.5. -/
theorem chebyshev_lower_index {N : ℕ} (hlog : 37/2≤Real.log (N:ℝ)) :
    (97644/100000:ℝ)*N≤Pass100.primeLogBefore (N+1) ∧
      Pass100.primeLogBefore (N+1)≤(102338/100000:ℝ)*N := by
  have hN := index_at_log_floor hlog
  have hD := signed_small_discrepancy hlog
  dsimp only at hD
  have hsplit := weighted_log_factorial_split N
  have hS := abs_le.mp (weighted_factorial_stirling_error (N:=N) (by omega))
  have hsc := stirling_constant_enclosure
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have hsl := mul_le_mul_of_nonneg_right hsc.1 hn
  have hsu := mul_le_mul_of_nonneg_right hsc.2 hn
  have ha := prime_power_error_low_log hlog
  have hb := le_abs_self (∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
    (mobiusStep (N/p^e):ℝ)*Real.log p)
  have hc := neg_le_abs (∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
    (mobiusStep (N/p^e):ℝ)*Real.log p)
  have hBase : (10000872/10^7:ℝ)*N-95*(Real.log (N:ℝ)+1)≤weightedLogFactorial N := by
    linarith only [hS.1,hsl]
  have hLoss : (10000872/10^7:ℝ)*N-Pass100.primeLogBefore (N+1)≤
      (2257/100000+107/100000:ℝ)*N := by
    linarith only [hBase,hsplit,hD.2,hb,ha]
  have hConstant := mul_le_mul_of_nonneg_right
    (show (97644/100000:ℝ)≤10000872/10^7-2257/100000-107/100000 by norm_num) hn
  exact ⟨by linarith only [hLoss,hConstant],
    by linarith only [hsplit,hD.1,hc,hS.2,hsu,ha,hn]⟩

private theorem grid_floor_low {N d : ℕ} (hlog : 199/10≤Real.log (N:ℝ))
    (hd : 0<d) (hd' : d≤512) : 37/2≤Real.log (⌊gridCut N 128 d⌋₊:ℝ) := by
  have hN := index_at_log_floor (N:=N) (by linarith only [hlog])
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNt := (Real.le_log_iff_exp_le hpos).mp hlog
  have h := Real.sum_le_exp_of_nonneg (x:=(7/5:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hExp : (101/25:ℝ)*Real.exp (37/2)≤Real.exp (199/10) := by
    have hh := mul_le_mul_of_nonneg_right
      (show (101/25:ℝ)≤Real.exp (7/5) by linarith only [h]) (Real.exp_pos (37/2)).le
    rwa [← Real.exp_add,show (7/5:ℝ)+37/2=199/10 by norm_num] at hh
  have hCut : (N:ℝ)/4≤gridCut N 128 d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
    have hdR : (d:ℝ)≤512 := by exact_mod_cast hd'
    nlinarith only [mul_le_mul_of_nonneg_left hdR (show (0:ℝ)≤N/4 by positivity)]
  have hm : Real.exp (37/2)≤(⌊gridCut N 128 d⌋₊:ℝ) := by
    linarith only [hExp,hNt,hCut,Nat.lt_floor_add_one (gridCut N 128 d),exp_log_floor]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hm)).mpr hm

theorem lower_index_grid_mass {N d : ℕ} (hlog : 199/10≤Real.log (N:ℝ)) (hd : 0<d) (hd' : d≤512) :
    (97644/100000:ℝ)*gridCut N 128 d-1≤gridTheta N 128 d ∧
      gridTheta N 128 d≤(102338/100000:ℝ)*gridCut N 128 d := by
  have h := chebyshev_lower_index (grid_floor_low hlog hd hd')
  have h₁ := Nat.lt_floor_add_one (gridCut N 128 d)
  have h₂ := Nat.floor_le (show 0≤gridCut N 128 d by unfold gridCut; positivity)
  exact ⟨by unfold gridTheta; linarith only [h.1,h₁],
    h.2.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

end
end TwinJacobsthal.Pass212
