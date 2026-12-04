import TwinJacobsthal.SelbergKernelCancellation
import TwinJacobsthal.SelbergRemainderBound

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- The aggregated square has the usual union-kernel quadratic main term. -/
theorem selbergSquare_main_eq_double (Q : Finset ι) (rho : Finset ι → ℚ) (g : ι → ℚ) :
    sieveMain Q (selbergSquare Q rho) g=
      ∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, rho d*rho e*(∏ p ∈ d ∪ e, g p) := by
  unfold sieveMain selbergSquare
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hu : d ∪ e ∈ Q.powerset := Finset.mem_powerset.mpr
    (Finset.union_subset (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp he))
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hu]

noncomputable section

/-- Reciprocal local densities and their Selberg masses have the required cancellation. -/
theorem selbergPrime_local_cancellation {p : ℕ} (hp : 5≤p) :
    ((p:ℚ)/2)*(2/(p:ℚ))=1 ∧
      (2/((p:ℚ)-2))*(1-(p:ℚ)/2)= -1 := by
  have h : (5:ℚ)≤p := by exact_mod_cast hp
  have hp0 : (p:ℚ)≠0 := by linarith
  have hp2 : (p:ℚ)-2≠0 := by linarith
  constructor
  all_goals field_simp
  all_goals ring

/-- Multiplying each signed kernel by its mass gives exactly a subset sign. -/
theorem selbergPrime_mass_kernel {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {m : Finset ℕ} (hm : m ⊆ Q) (e : Finset ℕ) :
    selbergPrimeMass m*
      (∑ d ∈ m.powerset, (-1:ℚ)^d.card*(∏ p ∈ d, (p:ℚ)/2)*
        (∏ p ∈ d ∪ e, 2/(p:ℚ)))=
      (∏ p ∈ e, 2/(p:ℚ))*(if m ⊆ e then (-1:ℚ)^m.card else 0) := by
  rw [selbergKernel_signed_sum m e (fun p => (p:ℚ)/2) (fun p => 2/(p:ℚ))
    (fun p hp => (selbergPrime_local_cancellation (hQ p (hm hp))).1)]
  rw [mul_left_comm]
  congr 1
  exact selbergKernel_mass_cancel m e _ _
    (fun p hp => (selbergPrime_local_cancellation (hQ p (hm hp))).2)

/-- The optimal weights annihilate every nonempty supported divisor in the main kernel. -/
theorem selbergPrimeWeight_dual {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} {e : Finset ℕ} (he : e ∈ selbergDivisorFamily Q x) :
    (∑ d ∈ selbergDivisorFamily Q x,
      selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ)))=
      if e=∅ then 1/selbergG2 Q x else 0 := by
  let D := selbergDivisorFamily Q x
  have hD := selbergDivisorFamily_downward hQ x
  calc
    _ = (∑ d ∈ D,
      ((-1:ℚ)^d.card*(∏ p ∈ d, (p:ℚ)/2)*(∏ p ∈ d ∪ e, 2/(p:ℚ)))*
        selbergCofactorSum D selbergPrimeMass d)/selbergG2 Q x := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      change selbergCofactorWeight D selbergPrimeMass (fun p => (p:ℚ)) d * _ = _
      rw [selbergCofactorWeight, if_pos hd]
      change _ / selbergG2 Q x * _ = _
      ring_nf
    _ = (∑ m ∈ D, selbergPrimeMass m*
        (∑ d ∈ m.powerset, (-1:ℚ)^d.card*(∏ p ∈ d, (p:ℚ)/2)*
          (∏ p ∈ d ∪ e, 2/(p:ℚ))))/selbergG2 Q x := by
      rw [selbergCofactorSum_kernel_exchange D hD]
    _ = ((∏ p ∈ e, 2/(p:ℚ))*
        (∑ m ∈ D, if m ⊆ e then (-1:ℚ)^m.card else 0))/selbergG2 Q x := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      exact selbergPrime_mass_kernel hQ (mem_selbergDivisorFamily.mp hm).1 e
    _ = ((∏ p ∈ e, 2/(p:ℚ))*(if e=∅ then 1 else 0))/selbergG2 Q x := by
      rw [selbergDownward_sign_sum D hD he]
    _ = _ := by by_cases he0 : e=∅ <;> simp [he0]

/-- The dual cancellation extends to the full support because the weights vanish off the cutoff. -/
theorem selbergPrimeWeight_dual_powerset {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} {e : Finset ℕ} (he : e ∈ selbergDivisorFamily Q x) :
    (∑ d ∈ Q.powerset, selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ)))=
      if e=∅ then 1/selbergG2 Q x else 0 := by
  rw [← selbergPrimeWeight_dual hQ he]
  symm
  apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
  intro d _ hd
  rw [selbergPrimeWeight_zero hd, zero_mul]

/-- Exact Selberg main term for the explicit weights, including the strict divisor cutoff. -/
theorem selbergPrimeSquare_main {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) :
    sieveMain Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun p => 2/(p:ℚ))=
      1/selbergG2 Q x := by
  rw [selbergSquare_main_eq_double, Finset.sum_comm]
  calc
    _ = ∑ e ∈ Q.powerset, selbergPrimeWeight Q x e*
        (∑ d ∈ Q.powerset, selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ e ∈ selbergDivisorFamily Q x, selbergPrimeWeight Q x e*
        (∑ d ∈ Q.powerset, selbergPrimeWeight Q x d*(∏ p ∈ d ∪ e, 2/(p:ℚ))) := by
      symm
      apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
      intro e _ he
      rw [selbergPrimeWeight_zero he, zero_mul]
    _ = ∑ e ∈ selbergDivisorFamily Q x,
        if e=∅ then 1/selbergG2 Q x else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [selbergPrimeWeight_dual_powerset hQ he]
      by_cases he0 : e=∅
      · simp [he0, selbergPrimeWeight_empty hQ hx]
      · simp [he0]
    _ = _ := by simp [selbergDivisorFamily_empty hx]

/-- Two supported divisors have a union product strictly below the square of the cutoff. -/
theorem selbergDivisorFamily_union_lt_square {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} {d e : Finset ℕ} (hd : d ∈ selbergDivisorFamily Q x)
    (he : e ∈ selbergDivisorFamily Q x) :
    ((∏ p ∈ d ∪ e, p:ℕ):ℝ)<x^2 := by
  have hd' := mem_selbergDivisorFamily.mp hd
  have he' := mem_selbergDivisorFamily.mp he
  have hi : 0<∏ p ∈ d ∩ e, p := by
    apply Finset.prod_pos
    intro p hp
    have := hQ p (hd'.1 (Finset.mem_inter.mp hp).1)
    omega
  have hdu : (∏ p ∈ d ∪ e, p)≤(∏ p ∈ d, p)*(∏ p ∈ e, p) := by
    calc
      _ ≤ (∏ p ∈ d ∪ e, p)*(∏ p ∈ d ∩ e, p) := by
        simpa using Nat.mul_le_mul_left (∏ p ∈ d ∪ e, p) (Nat.succ_le_of_lt hi)
      _ = _ := Finset.prod_union_inter
  have hp : 0<(∏ p ∈ e, p:ℕ) := by
    apply Finset.prod_pos
    intro p hp
    have := hQ p (he'.1 hp)
    omega
  have hpr : (0:ℝ)<(∏ p ∈ e, p:ℕ) := by exact_mod_cast hp
  have hx0 : 0<x := hpr.trans he'.2
  calc
    _ ≤ ((∏ p ∈ d, p:ℕ):ℝ)*((∏ p ∈ e, p:ℕ):ℝ) := by exact_mod_cast hdu
    _ < x*x := mul_lt_mul hd'.2 he'.2.le hpr hx0.le
    _ = x^2 := (pow_two x).symm

/-- Collected square coefficients vanish outside the prescribed sieve level x^2. -/
theorem selbergPrimeSquare_zero_above_level {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} {W : Finset ℕ} (hW : x^2≤((∏ p ∈ W, p:ℕ):ℝ)) :
    selbergSquare Q (selbergPrimeWeight Q x) W=0 := by
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro e _
  by_cases hu : d ∪ e=W
  · rw [if_pos hu]
    by_cases hd : d ∈ selbergDivisorFamily Q x
    · by_cases he : e ∈ selbergDivisorFamily Q x
      · have h := selbergDivisorFamily_union_lt_square hQ hd he
        rw [hu] at h
        exact False.elim (not_lt_of_ge hW h)
      · rw [selbergPrimeWeight_zero he, mul_zero]
    · rw [selbergPrimeWeight_zero hd, zero_mul]
  · rw [if_neg hu]

end
end TwinJacobsthal
