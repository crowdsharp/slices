import TwinJacobsthal.GMassTailBound

open scoped BigOperators
namespace TwinJacobsthal

/-- The rational local majorant uses a certified lower bound m/100 for n^(3/4). -/
def gMassRationalFactor (n m : ℕ) : ℚ :=
  let x : ℚ := n
  let t : ℚ := (m:ℚ)/100
  1+4/((x-2)*t)+(3*x+2)/((x-2)*t^2)+(2*x)/((x-2)*t^3)

def gMassRationalTerm (n m : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then gMassRationalFactor n m else 1

noncomputable section

theorem gMassRationalTerm_sound (n m : ℕ)
    (hc : qLeadingPrimeCheck n=true → 0<m ∧ m^4≤n^3*100^4) :
    gMassPrimeFactorNat n≤(gMassRationalTerm n m:ℝ) := by
  by_cases hp : qLeadingPrimeCheck n=true
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    have hm := hc hp
    have hmpos : (0:ℝ)<m := by exact_mod_cast hm.1
    have hs : (0:ℝ)<(m:ℝ)/100 := div_pos hmpos (by norm_num)
    have h := gMassFactorAt_antitone (x:=(n:ℝ)) (by exact_mod_cast hn.2) hs
      (three_quarter_lower_of_fourth_power hm.2)
    simpa only [gMassPrimeFactorNat, if_pos hn, gMassLocalFactor, gMassFactorAt,
      gMassRationalTerm, hp, Bool.true_eq, if_true, gMassRationalFactor,
      Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow] using h
  · have hn : ¬(n.Prime ∧ 5≤n) := by simpa only [qLeadingPrimeCheck_iff] using hp
    simp [gMassPrimeFactorNat, hn, gMassRationalTerm, hp]

theorem gMassPartialProduct_le_certificate (N : ℕ) (m : ℕ → ℕ)
    (hc : ∀ n ∈ Finset.range N, qLeadingPrimeCheck n=true → 0<m n ∧ (m n)^4≤n^3*100^4) :
    gMassPartialProduct N≤((∏ n ∈ Finset.range N, gMassRationalTerm n (m n) : ℚ):ℝ) := by
  rw [Rat.cast_prod]
  exact Finset.prod_le_prod (fun n _ => (gMassPrimeFactorNat_pos n).le)
    (fun n hn => gMassRationalTerm_sound n (m n) (hc n hn))

/-- A checked rational block extends a bound for the actual real Euler product. -/
theorem gMassPartialProduct_step_upper {N k : ℕ} {B C D : ℚ} (m : ℕ → ℕ)
    (hm : ∀ i ∈ Finset.range k,qLeadingPrimeCheck (N+i)=true →
      0<m (N+i) ∧ (m (N+i))^4≤(N+i)^3*100^4)
    (hb : gMassPartialProduct N≤(B:ℝ)) (hC : 0≤C)
    (hc : (∏ i ∈ Finset.range k,gMassRationalTerm (N+i) (m (N+i)))≤C)
    (hd : B*C≤D) : gMassPartialProduct (N+k)≤(D:ℝ) := by
  have hp : (∏ i ∈ Finset.range k,gMassPrimeFactorNat (N+i))≤(C:ℝ) := by
    have hs : (∏ i ∈ Finset.range k,gMassPrimeFactorNat (N+i))≤
        ((∏ i ∈ Finset.range k,gMassRationalTerm (N+i) (m (N+i)):ℚ):ℝ) := by
      rw [Rat.cast_prod]
      apply Finset.prod_le_prod (fun i _ => (gMassPrimeFactorNat_pos _).le)
      intro i hi
      exact gMassRationalTerm_sound (N+i) (m (N+i)) (hm i hi)
    exact hs.trans ((Rat.cast_le (K:=ℝ)).mpr hc)
  rw [gMassPartialProduct_add]
  calc
    _ ≤ gMassPartialProduct N*(C:ℝ) := mul_le_mul_of_nonneg_left hp (gMassPartialProduct_pos N).le
    _ ≤ (B:ℝ)*(C:ℝ) := mul_le_mul_of_nonneg_right hb ((Rat.cast_nonneg (K:=ℝ)).mpr hC)
    _ ≤ (D:ℝ) := by exact_mod_cast hd

end
end TwinJacobsthal
