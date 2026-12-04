import TwinJacobsthal.QCoefficientLocalFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def qLeadingPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then qLeadingLocalFactor (n:ℝ) else 1

def qLeadingPartialProduct (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, qLeadingPrimeFactorNat n

theorem qLeadingPrimeFactorNat_pos (n : ℕ) : 0<qLeadingPrimeFactorNat n := by
  unfold qLeadingPrimeFactorNat
  split_ifs with h
  · exact qLeadingLocalFactor_pos (by exact_mod_cast h.2)
  · norm_num

theorem qLeadingPrimeFactorNat_one_le (n : ℕ) : 1≤qLeadingPrimeFactorNat n := by
  unfold qLeadingPrimeFactorNat
  split_ifs with h
  · exact qLeadingLocalFactor_one_le (by exact_mod_cast h.2)
  · rfl

theorem qLeadingPrimeFactorNat_le_twin_inverse_cube {n : ℕ} (hn : 5≤n) :
    qLeadingPrimeFactorNat n≤((twinLocalFactor (n:ℝ))⁻¹)^3 := by
  have hnr : (5:ℝ)≤n := by exact_mod_cast hn
  have htf := twinLocalFactor_pos (x:=(n:ℝ)) (by linarith)
  unfold qLeadingPrimeFactorNat
  split_ifs
  · exact qLeadingLocalFactor_le_twin_inverse_cube hnr
  · have h : 1≤(twinLocalFactor (n:ℝ))⁻¹ := (one_le_inv₀ htf).mpr (twinLocalFactor_le_one _)
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 3
    simpa using h3

theorem qLeadingPrimeFactorNat_hasProd :
    HasProd qLeadingPrimeFactorNat (9*qContourLeadingCoefficient) := by
  let f : ℕ → ℝ := fun n => if 5≤n then qLeadingLocalFactor (n:ℝ) else 1
  have hv : (∑' n : ℕ, qContourNormalized n)=9*qContourLeadingCoefficient := by
    rw [qContourLeadingCoefficient, kernelLogMoment_zero]
    ring
  have hp : HasProd (f ∘ Subtype.val : {n : ℕ // n.Prime} → ℝ)
      (9*qContourLeadingCoefficient) := by
    rw [← hv]
    exact qContourNormalized_rational_eulerProduct
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  change HasProd ({n : ℕ | n.Prime}.mulIndicator f) (9*qContourLeadingCoefficient) at h
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [qLeadingPrimeFactorNat, hn, f]
  · rw [Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [qLeadingPrimeFactorNat, hn]

theorem qLeadingPartialProduct_tendsto :
    Tendsto qLeadingPartialProduct atTop (𝓝 (9*qContourLeadingCoefficient)) :=
  qLeadingPrimeFactorNat_hasProd.tendsto_prod_nat

theorem qLeadingPartialProduct_pos (N : ℕ) : 0<qLeadingPartialProduct N :=
  Finset.prod_pos (fun n _ => qLeadingPrimeFactorNat_pos n)

theorem qLeadingPartialProduct_add (N k : ℕ) :
    qLeadingPartialProduct (N+k)=qLeadingPartialProduct N*
      (∏ i ∈ Finset.range k, qLeadingPrimeFactorNat (N+i)) :=
  Finset.prod_range_add _ _ _

theorem qLeadingPartialProduct_monotone : Monotone qLeadingPartialProduct := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [qLeadingPartialProduct_add]
  have h : 1≤∏ i ∈ Finset.range k, qLeadingPrimeFactorNat (N+i) := by
    calc
      1 = ∏ _i ∈ Finset.range k, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (by intros; norm_num) (fun i _ => qLeadingPrimeFactorNat_one_le _)
  simpa using mul_le_mul_of_nonneg_left h (qLeadingPartialProduct_pos N).le

/-- Consecutive-integer twin factors telescope, giving a rational infinite-tail budget. -/
theorem qLeadingPartialProduct_tail_upper {N : ℕ} (hN : 5≤N) (k : ℕ) :
    qLeadingPartialProduct (N+k)≤qLeadingPartialProduct N*(((N:ℝ)-1)/((N:ℝ)-2))^3 := by
  have hNr : (5:ℝ)≤N := by exact_mod_cast hN
  have hbase : 0<((N:ℝ)-2)/((N:ℝ)-1) := div_pos (by linarith) (by linarith)
  have ht := twinLocalFactor_prod_range_lower (x:=(N:ℝ)) (by linarith) k
  rw [qLeadingPartialProduct_add]
  apply mul_le_mul_of_nonneg_left _ (qLeadingPartialProduct_pos N).le
  calc
    _ ≤ ∏ i ∈ Finset.range k, ((twinLocalFactor ((N:ℝ)+(i:ℝ)))⁻¹)^3 := by
      apply Finset.prod_le_prod (fun i _ => (qLeadingPrimeFactorNat_pos _).le)
      intro i _
      simpa only [Nat.cast_add] using qLeadingPrimeFactorNat_le_twin_inverse_cube (n:=N+i) (by omega)
    _ = ((∏ i ∈ Finset.range k, twinLocalFactor ((N:ℝ)+(i:ℝ)))⁻¹)^3 := by
      rw [Finset.prod_pow, Finset.prod_inv_distrib]
    _ ≤ ((((N:ℝ)-2)/((N:ℝ)-1))⁻¹)^3 := by
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hbase.le.trans ht)) (inv_anti₀ hbase ht) 3
    _ = _ := by rw [inv_div]

/-- Both sides of a coefficient enclosure follow from any finite product cutoff. -/
theorem qContourLeadingCoefficient_partial_bounds {N : ℕ} (hN : 5≤N) :
    qLeadingPartialProduct N/9≤qContourLeadingCoefficient ∧
      qContourLeadingCoefficient≤qLeadingPartialProduct N/9*(((N:ℝ)-1)/((N:ℝ)-2))^3 := by
  have hlo : qLeadingPartialProduct N≤9*qContourLeadingCoefficient := by
    apply ge_of_tendsto qLeadingPartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact qLeadingPartialProduct_monotone hM
  have hhi : 9*qContourLeadingCoefficient≤qLeadingPartialProduct N*(((N:ℝ)-1)/((N:ℝ)-2))^3 := by
    apply le_of_tendsto qLeadingPartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    exact qLeadingPartialProduct_tail_upper hN k
  constructor <;> linarith

theorem qContourLeadingCoefficient_positive : 0<qContourLeadingCoefficient := by
  have h := (qContourLeadingCoefficient_partial_bounds (N:=5) (by norm_num)).1
  exact lt_of_lt_of_le (div_pos (qLeadingPartialProduct_pos 5) (by norm_num)) h

end
end TwinJacobsthal
