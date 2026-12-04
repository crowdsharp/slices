import TwinJacobsthal.Pass182RankinMass

namespace TwinJacobsthal.Pass182
open scoped BigOperators
open Pass180 Pass181

/-- Cofactor estimate with independent bounds on the first and second
Euler products. The half step keeps the stronger odd-prime main term. -/
noncomputable def rankinCofactorEnvelope (U W : ℕ) (ξ H H₂ : ℝ) : ℝ :=
  ((U:ℝ)/2)/G2 ξ*(H*(1+Real.log (W:ℝ)/2))^2+
  ((U:ℝ)/4)/G2 ξ*(H*(1+Real.log (W:ℝ)))^2+
  (1/G2 ξ)*((W:ℝ)*H)^2+
  (Q6 ξ/G2 ξ)^2*((W:ℝ)*H₂)^2

private theorem deletion_factor_nonneg (a : ℕ) : 0 ≤ (rankinDeletionFactor a:ℝ) :=
  Rat.cast_nonneg.mpr (zero_le_one.trans (rankin_deletion_one_le a))

private theorem sum_sq_le_sq_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ c) :
    a^2+b^2 ≤ c^2 := by
  have h₀ := mul_nonneg ha hb
  exact (show a^2+b^2 ≤ (a+b)^2 by nlinarith only [h₀]).trans
    (pow_le_pow_left₀ (add_nonneg ha hb) h 2)

theorem rankin_cofactor_envelope_of_euler {U x : ℕ} (hx : 2 ≤ x)
    {ξ H H₂ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ))
    (hW : 0 < (U+2)/(x+1))
    (hH : rankinEulerMajorant ((U+2)/(x+1)) 1 ≤ H)
    (hH₂ : rankinEulerMajorant ((U+2)/(x+1)) 2 ≤ H₂) :
    ((rankinCofactorCandidates U x).card:ℝ) ≤ rankinCofactorEnvelope U ((U+2)/(x+1)) ξ H H₂ := by
  let W := (U+2)/(x+1)
  let A := rankinCofactorDomain W 1
  let B := rankinCofactorDomain W 2
  have hW₁ : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hlog : 0 ≤ Real.log (W:ℝ) := Real.log_nonneg hW₁
  have hG : 0 < G2 ξ := by
    rw [← selbergG2_cast_contour]
    exact_mod_cast selbergG2_pos (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hξ
  have hHarm (S : Finset ℕ) : 0 ≤ rankinDeletionHarmonic S := by
    exact Finset.sum_nonneg fun a _ => div_nonneg (deletion_factor_nonneg a) (by positivity)
  have hMass (S : Finset ℕ) : 0 ≤ rankinDeletionMass S :=
    Finset.sum_nonneg fun a _ => deletion_factor_nonneg a
  have hSqMass (S : Finset ℕ) : 0 ≤ rankinDeletionSquareMass S :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hh := rankin_deletion_domain_harmonics hW
  have h₁ : (rankinDeletionHarmonic A)^2 ≤ (H*(1+Real.log (W:ℝ)/2))^2 :=
    pow_le_pow_left₀ (hHarm A) (hh.1.trans (mul_le_mul_of_nonneg_right hH (by positivity))) 2
  have h₂ : (rankinDeletionHarmonic B)^2 ≤ (H*(1+Real.log (W:ℝ)))^2 :=
    pow_le_pow_left₀ (hHarm B) (hh.2.trans (mul_le_mul_of_nonneg_right hH (by positivity))) 2
  have h₃ : (rankinDeletionMass A)^2+(rankinDeletionMass B)^2 ≤ ((W:ℝ)*H)^2 :=
    sum_sq_le_sq_bound (hMass A) (hMass B)
      ((rankin_deletion_joint_mass W).trans (mul_le_mul_of_nonneg_left hH (by positivity)))
  have h₄ : (rankinDeletionSquareMass A)^2+(rankinDeletionSquareMass B)^2 ≤ ((W:ℝ)*H₂)^2 :=
    sum_sq_le_sq_bound (hSqMass A) (hSqMass B)
      ((rankin_deletion_joint_square_mass W).trans (mul_le_mul_of_nonneg_left hH₂ (by positivity)))
  calc
    _ ≤ rankinCofactorMajorant U 1 A ξ+rankinCofactorMajorant U 2 B ξ :=
      rankin_cofactor_count_majorized hx hξ hξx
    _ = ((U:ℝ)/2)/G2 ξ*(rankinDeletionHarmonic A)^2+
        ((U:ℝ)/4)/G2 ξ*(rankinDeletionHarmonic B)^2+
        (1/G2 ξ)*((rankinDeletionMass A)^2+(rankinDeletionMass B)^2)+
        (Q6 ξ/G2 ξ)^2*((rankinDeletionSquareMass A)^2+(rankinDeletionSquareMass B)^2) := by
      unfold rankinCofactorMajorant
      norm_num
      ring
    _ ≤ _ := add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left h₂ (by positivity)))
      (mul_le_mul_of_nonneg_left h₃ (by positivity))) (mul_le_mul_of_nonneg_left h₄ (by positivity))

/-- Apply the cofactor envelope and the smooth-number estimate to the actual
covering construction. The survivor gate is now entirely numerical. -/
theorem rankin_jacobsthal_of_cofactor_envelope {N x : ℕ} (hN : 3 ≤ N) (hNx : N ≤ x)
    (hx : 16 ≤ Real.log (x:ℝ)) (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ x < p)
    {ξ H H₂ sm : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ))
    (hW : 0 < (Pass179.rankinLength x+2)/(x+1))
    (hH : rankinEulerMajorant ((Pass179.rankinLength x+2)/(x+1)) 1 ≤ H)
    (hH₂ : rankinEulerMajorant ((Pass179.rankinLength x+2)/(x+1)) 2 ≤ H₂)
    (hsm : ((smoothTwinMembers (Pass179.rankinLength x) (N+1)).card:ℝ) ≤ sm)
    (hgate : (sm+rankinCofactorEnvelope (Pass179.rankinLength x)
      ((Pass179.rankinLength x+2)/(x+1)) ξ H H₂)*(sieveVInclusive (N:ℝ)/6) < (R.card:ℝ)+1) :
    Pass179.rankinLength x < twinJacobsthal (∏ p ∈ (x+1).primesBelow ∪ R,p) := by
  have hx₂ : 2 ≤ x := by
    have hh : (1:ℝ) < x := hξ.trans_le hξx
    exact (by exact_mod_cast hh : (1:ℕ) < x)
  apply rankin_jacobsthal_of_split_count hN hNx hx R hR
  have hcof := rankin_cofactor_envelope_of_euler hx₂ hξ hξx hW hH hH₂
  have hv : 0 ≤ sieveVInclusive (N:ℝ)/6 := by
    unfold sieveVInclusive sieveVPartialProduct
    exact div_nonneg (Finset.prod_nonneg fun p _ => (sieveVFactorNat_pos p).le) (by norm_num)
  exact (mul_le_mul_of_nonneg_right (add_le_add hsm hcof) hv).trans_lt hgate

end TwinJacobsthal.Pass182
