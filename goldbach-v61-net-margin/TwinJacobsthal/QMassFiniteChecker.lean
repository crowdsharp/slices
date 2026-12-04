import TwinJacobsthal.QMassTailBound

open scoped BigOperators
namespace TwinJacobsthal

/-- The rational local majorant uses a certified lower bound m/100 for n^(3/4). -/
def qMassRationalFactor (n m : ℕ) : ℚ :=
  let x : ℚ := n
  let t : ℚ := (m:ℚ)/100
  1+6/((x-2)*t)+(3*x+6)/((x-2)*t^2)+(2*x+2)/((x-2)*t^3)

def qMassRationalTerm (n m : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then qMassRationalFactor n m else 1

noncomputable section

theorem three_quarter_lower_of_fourth_power {n m : ℕ}
    (h : m^4≤n^3*100^4) : (m:ℝ)/100≤(n:ℝ)^(3/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_pow]
  norm_num
  have hn3 : (n:ℝ)^(3:ℝ)=(n:ℝ)^(3:ℕ) := by simpa using Real.rpow_natCast (n:ℝ) 3
  rw [hn3]
  have hr : (m:ℝ)^4≤(n:ℝ)^3*(100:ℝ)^4 := by exact_mod_cast h
  norm_num at hr
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr hr

theorem qMassRationalTerm_sound (n m : ℕ)
    (hc : qLeadingPrimeCheck n=true → 0<m ∧ m^4≤n^3*100^4) :
    qMassPrimeFactorNat n≤(qMassRationalTerm n m:ℝ) := by
  by_cases hp : qLeadingPrimeCheck n=true
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    have hm := hc hp
    have hmpos : (0:ℝ)<m := by exact_mod_cast hm.1
    have hs : (0:ℝ)<(m:ℝ)/100 := div_pos hmpos (by norm_num)
    have h := qMassFactorAt_antitone (x:=(n:ℝ)) (by exact_mod_cast hn.2) hs
      (three_quarter_lower_of_fourth_power hm.2)
    simpa only [qMassPrimeFactorNat, if_pos hn, qMassLocalFactor, qMassFactorAt,
      qMassRationalTerm, hp, Bool.true_eq, if_true, qMassRationalFactor,
      Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow] using h
  · have hn : ¬(n.Prime ∧ 5≤n) := by simpa only [qLeadingPrimeCheck_iff] using hp
    simp [qMassPrimeFactorNat, hn, qMassRationalTerm, hp]

theorem qMassPartialProduct_le_certificate (N : ℕ) (m : ℕ → ℕ)
    (hc : ∀ n ∈ Finset.range N, qLeadingPrimeCheck n=true → 0<m n ∧ (m n)^4≤n^3*100^4) :
    qMassPartialProduct N≤((∏ n ∈ Finset.range N, qMassRationalTerm n (m n) : ℚ):ℝ) := by
  rw [Rat.cast_prod]
  exact Finset.prod_le_prod (fun n _ => (qMassPrimeFactorNat_pos n).le)
    (fun n hn => qMassRationalTerm_sound n (m n) (hc n hn))

end
end TwinJacobsthal
