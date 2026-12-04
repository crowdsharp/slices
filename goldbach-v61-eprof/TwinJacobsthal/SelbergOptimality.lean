import TwinJacobsthal.SelbergMainIdentity

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- The quadratic main term is nonnegative for local densities in [0,1]. -/
theorem selbergSquare_main_nonneg (Q : Finset ι) (rho : Finset ι → ℚ) (g : ι → ℚ)
    (hg0 : ∀ p ∈ Q, 0≤g p) (hg1 : ∀ p ∈ Q, g p≤1) :
    0≤sieveMain Q (selbergSquare Q rho) g := by
  rw [sieveMain_eq_theta_atoms]
  apply Finset.sum_nonneg
  intro U hU
  have hu := Finset.mem_powerset.mp hU
  rw [selbergSquare_theta Q U hu rho]
  apply mul_nonneg (sq_nonneg _)
  exact mul_nonneg (Finset.prod_nonneg (fun p hp => hg0 p (hu hp)))
    (Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hg1 p (Finset.mem_sdiff.mp hp).1)))

/-- Symmetry of the finite union-kernel bilinear form. -/
theorem selbergKernel_bilinear_symm (Q : Finset ι) (rho sigma : Finset ι → ℚ) (g : ι → ℚ) :
    (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, rho d*sigma e*(∏ p ∈ d ∪ e, g p))=
      ∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, sigma d*rho e*(∏ p ∈ d ∪ e, g p) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.union_comm]
  ring

/-- Completing the square in the finite Selberg quadratic form. -/
theorem selbergSquare_main_sub (Q : Finset ι) (rho sigma : Finset ι → ℚ) (g : ι → ℚ) :
    sieveMain Q (selbergSquare Q (fun d => sigma d-rho d)) g=
      sieveMain Q (selbergSquare Q sigma) g+sieveMain Q (selbergSquare Q rho) g-
        2*(∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset,
          rho d*sigma e*(∏ p ∈ d ∪ e, g p)) := by
  simp only [selbergSquare_main_eq_double]
  have h := selbergKernel_bilinear_symm Q rho sigma g
  calc
    _ = (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, sigma d*sigma e*(∏ p ∈ d ∪ e, g p))+
        (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, rho d*rho e*(∏ p ∈ d ∪ e, g p))-
        (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, rho d*sigma e*(∏ p ∈ d ∪ e, g p))-
        (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, sigma d*rho e*(∏ p ∈ d ∪ e, g p)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by rw [← h]; ring

noncomputable section

/-- The optimal weight pairs to sigma(empty)/G with every weight supported below the cutoff. -/
theorem selbergPrimeWeight_bilinear {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) (sigma : Finset ℕ → ℚ)
    (hs : ∀ d ∈ Q.powerset, d ∉ selbergDivisorFamily Q x → sigma d=0) :
    (∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset,
      selbergPrimeWeight Q x d*sigma e*(∏ p ∈ d ∪ e, 2/(p:ℚ)))=
      sigma ∅/selbergG2 Q x := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ Q.powerset, sigma e*
        (∑ d ∈ Q.powerset, selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ e ∈ selbergDivisorFamily Q x, sigma e*
        (∑ d ∈ Q.powerset, selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ))) := by
      symm
      apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
      intro e he heD
      rw [hs e he heD, zero_mul]
    _ = ∑ e ∈ selbergDivisorFamily Q x,
        if e=∅ then sigma ∅/selbergG2 Q x else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [selbergPrimeWeight_dual_powerset hQ he]
      by_cases he0 : e=∅ <;> simp [he0, div_eq_mul_inv]
    _ = _ := by simp [selbergDivisorFamily_empty hx]

/-- Exact excess above the optimum is itself a nonnegative quadratic main term. -/
theorem selbergPrimeSquare_excess {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) (sigma : Finset ℕ → ℚ) (hzero : sigma ∅=1)
    (hs : ∀ d ∈ Q.powerset, d ∉ selbergDivisorFamily Q x → sigma d=0) :
    sieveMain Q (selbergSquare Q sigma) (fun p => 2/(p:ℚ))-1/selbergG2 Q x=
      sieveMain Q (selbergSquare Q (fun d => sigma d-selbergPrimeWeight Q x d))
        (fun p => 2/(p:ℚ)) := by
  rw [selbergSquare_main_sub, selbergPrimeSquare_main hQ hx,
    selbergPrimeWeight_bilinear hQ hx sigma hs, hzero]
  ring

/-- Variational optimality among all normalized rational weights with the same strict cutoff. -/
theorem selbergPrimeSquare_optimal {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) (sigma : Finset ℕ → ℚ) (hzero : sigma ∅=1)
    (hs : ∀ d ∈ Q.powerset, d ∉ selbergDivisorFamily Q x → sigma d=0) :
    1/selbergG2 Q x≤sieveMain Q (selbergSquare Q sigma) (fun p => 2/(p:ℚ)) := by
  apply sub_nonneg.mp
  rw [selbergPrimeSquare_excess hQ hx sigma hzero hs]
  apply selbergSquare_main_nonneg
  · intro p hp
    exact div_nonneg (by norm_num) (Nat.cast_nonneg p)
  · intro p hp
    have h : (5:ℚ)≤p := by exact_mod_cast hQ p hp
    exact (div_le_one (by linarith)).mpr (by linarith)

end
end TwinJacobsthal
