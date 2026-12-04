import TwinJacobsthal.Pass207PrimeLog
import TwinJacobsthal.Pass200VTailExp665
import TwinJacobsthal.Pass200Chebyshev

namespace TwinJacobsthal.Pass208
open Pass100Replay Pass173 Pass207
open scoped BigOperators
noncomputable section

theorem smooth_weight_bounds {N p : ℕ} (hp : 0<p) (hpN : p≤N) :
    (2071/2500:ℝ)≤smoothWeight N p ∧ smoothWeight N p≤1 := by
  have hN := hp.trans_le hpN
  rw [weight_eq_at hN hp]
  let y : ℝ := (N:ℝ)/p
  let s : ℝ := y-((N/p:ℕ):ℝ)
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hu : (1:ℝ)≤((N/p:ℕ):ℝ) := by
    exact_mod_cast (show 1≤N/p from (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpN))
  have hsEq : s=((N%p:ℕ):ℝ)/p := by
    have h : (((N%p:ℕ):ℝ)+(p:ℝ)*((N/p:ℕ):ℝ))=N := by exact_mod_cast Nat.mod_add_div N p
    unfold s y
    field_simp [hpR.ne']
    linarith only [h]
  have hs : 0≤s := by rw [hsEq]; positivity
  have hs₁ : s≤1 := by
    rw [hsEq]
    exact (div_le_one hpR).mpr (by exact_mod_cast (Nat.mod_lt N hp).le)
  have hys : 1+s≤y := by dsimp [s]; linarith only [hu]
  have hy : 0<y := by linarith only [hys,hs]
  change (2071/2500:ℝ)≤1-s*(1-s)/y ∧ 1-s*(1-s)/y≤1
  have hf : s*(1-s)/y≤429/2500 := by
    apply (div_le_iff₀ hy).mpr
    calc
      s*(1-s) ≤ (429/2500:ℝ)*(1+s) := by nlinarith only [sq_nonneg (s-(2071/5000:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hys (by norm_num)
  exact ⟨by linarith only [hf],sub_le_self _ (div_nonneg (mul_nonneg hs (sub_nonneg.mpr hs₁)) hy.le)⟩

theorem smooth_mass_of_chebyshev {N : ℕ} {a b : ℝ}
    (h : a*N≤Pass100.primeLogBefore (N+1) ∧ Pass100.primeLogBefore (N+1)≤b*N) :
    (2071/2500:ℝ)*a*N≤smoothSum N ∧ smoothSum N≤b*N := by
  let P := (N+1).primesBelow
  have hw (p : ℕ) (hp : p∈P) := smooth_weight_bounds (Nat.prime_of_mem_primesBelow hp).pos
    (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1)
  have hlog (p : ℕ) (hp : p∈P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
  have hlo := Finset.sum_le_sum (s:=P)
    (fun p hp => mul_le_mul_of_nonneg_right (hw p hp).1 (hlog p hp))
  have hhi := Finset.sum_le_sum (s:=P)
    (fun p hp => mul_le_mul_of_nonneg_right (hw p hp).2 (hlog p hp))
  simp only [← Finset.mul_sum] at hlo
  simp only [one_mul] at hhi
  change (2071/2500:ℝ)*Pass100.primeLogBefore (N+1)≤smoothSum N at hlo
  change smoothSum N≤Pass100.primeLogBefore (N+1) at hhi
  exact ⟨(by linarith only [mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ)≤2071/2500)] : _≤_).trans hlo,
    hhi.trans h.2⟩

theorem prime_log_error_of_chebyshev {N : ℕ} (hN : 49≤Real.log (N:ℝ)) {a b : ℝ}
    (h : a*N≤Pass100.primeLogBefore (N+1) ∧ Pass100.primeLogBefore (N+1)≤b*N) :
    (2071/2500:ℝ)*a-3/2-7557/10000-1/100000≤primeLogError N ∧
      primeLogError N≤b-3/2-3767681/5000000+1/100000 := by
  obtain ⟨hlo,hhi⟩ := smooth_mass_of_chebyshev h
  exact prime_log_error_of_smoothed_mass hN ⟨by linarith only [hlo],by linarith only [hhi]⟩

theorem prime_log_error_after_log60 {N : ℕ} (hN : 60≤Real.log (N:ℝ)) :
    (-144128/100000:ℝ)≤primeLogError N ∧ primeLogError N≤(-123670/100000:ℝ) := by
  have h := prime_log_error_of_chebyshev (by linarith only [hN] : 49≤Real.log (N:ℝ))
    (Pass200.mid_chebyshev_enclosure hN)
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end
end TwinJacobsthal.Pass208
