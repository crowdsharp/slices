import TwinJacobsthal.SelbergDivisorBridge

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- Aggregating square coefficients cannot increase the absolute two-class error budget. -/
theorem selbergSquare_remainder_le_double (Q : Finset ι) (rho : Finset ι → ℚ) :
    sieveRemainder Q (selbergSquare Q rho) (fun _ => 2)≤
      ∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, |rho d*rho e| * (2:ℚ)^(d ∪ e).card := by
  unfold sieveRemainder selbergSquare
  simp only [Finset.prod_const]
  calc
    _ ≤ ∑ W ∈ Q.powerset, ∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset,
        |if d ∪ e=W then rho d*rho e else 0| * (2:ℚ)^W.card := by
      apply Finset.sum_le_sum
      intro W _
      have h : |∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, if d ∪ e=W then rho d*rho e else 0|≤
          ∑ d ∈ Q.powerset, ∑ e ∈ Q.powerset, |if d ∪ e=W then rho d*rho e else 0| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum (fun d _ => Finset.abs_sum_le_sum_abs _ _)
      have hm := mul_le_mul_of_nonneg_right h (show (0:ℚ)≤2^W.card by positivity)
      simpa only [Finset.sum_mul] using hm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      have hu : d ∪ e ∈ Q.powerset := Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp he))
      simp only [abs_ite, abs_zero, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hu]

theorem selbergSquare_remainder_le_norm_square (Q : Finset ι) (rho : Finset ι → ℚ) :
    sieveRemainder Q (selbergSquare Q rho) (fun _ => 2)≤
      (∑ d ∈ Q.powerset, |rho d| * (2:ℚ)^d.card)^2 :=
  (selbergSquare_remainder_le_double Q rho).trans (selbergDoubleRemainder_le_norm_square Q.powerset rho)

noncomputable section

theorem selbergPrimeWeight_norm_powerset {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) :
    (∑ d ∈ Q.powerset, |selbergPrimeWeight Q x d| * (2:ℚ)^d.card)=selbergQ6 Q x/selbergG2 Q x := by
  calc
    _ = ∑ d ∈ selbergDivisorFamily Q x, |selbergPrimeWeight Q x d| * (2:ℚ)^d.card := by
      symm
      apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
      intro d _ hd
      simp only [selbergPrimeWeight_zero hd, abs_zero, zero_mul]
    _ = _ := selbergPrimeWeight_norm hQ hx

theorem selbergPrimeSquare_remainder {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) :
    sieveRemainder Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun _ => 2)≤
      (selbergQ6 Q x/selbergG2 Q x)^2 := by
  have h := selbergSquare_remainder_le_norm_square Q (selbergPrimeWeight Q x)
  rwa [selbergPrimeWeight_norm_powerset hQ hx] at h

theorem selbergPrimeSquare_remainder_Q6_G2 {x : ℝ} (hx : 1<x) :
    (sieveRemainder (contourPrimeSupport x)
      (selbergSquare (contourPrimeSupport x) (selbergPrimeWeight (contourPrimeSupport x) x))
      (fun _ => 2):ℝ)≤(Q6 x/G2 x)^2 := by
  have h := selbergPrimeSquare_remainder (Q:=contourPrimeSupport x) (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hx
  have hr : (sieveRemainder (contourPrimeSupport x)
      (selbergSquare (contourPrimeSupport x) (selbergPrimeWeight (contourPrimeSupport x) x))
      (fun _ => 2):ℝ)≤
      ((selbergQ6 (contourPrimeSupport x) x:ℝ)/(selbergG2 (contourPrimeSupport x) x:ℝ))^2 := by
    exact_mod_cast h
  simpa only [selbergQ6_cast_contour, selbergG2_cast_contour] using hr

/-- Transfer to the existing finite sieve. The main term is kept explicit here;
its evaluation as 1/G2 is a separate optimization obligation. -/
theorem selbergPrimeSquare_survivor_bound {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p) {x : ℝ} (hx : 1<x)
    (bad : ℕ → Finset α) (L : ℚ) (g : ℕ → ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card:ℚ)-L*∏ p ∈ D, g p| ≤ ∏ _p ∈ D, (2:ℚ)) :
    ((sieveSurvivors Finset.univ Q bad).card:ℚ)≤
      L*sieveMain Q (selbergSquare Q (selbergPrimeWeight Q x)) g+
        (selbergQ6 Q x/selbergG2 Q x)^2 := by
  have h := sieve_count_upper_main Q bad (selbergSquare Q (selbergPrimeWeight Q x))
    (selbergPrimeWeight_upper hQ hx) L g (fun _ => 2) he
  exact h.trans (add_le_add_left (selbergPrimeSquare_remainder hQ hx) _)

end
end TwinJacobsthal
