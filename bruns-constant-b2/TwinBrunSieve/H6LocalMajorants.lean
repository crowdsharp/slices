import TwinBrunSieve.H6PowerTails

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- The local expression used in the reviewed Gemini verifier. -/
noncomputable def h6RawLocalMajorant (x : ℝ) : ℝ :=
  (4/(x-2))*x^(-(3/5 : ℝ))+((3*x+2)/(x-2))*x^(-(6/5 : ℝ))+
    (2/(x-2))*x^(-(4/5 : ℝ))

noncomputable def h6LocalExcess (n : ℕ) : ℝ :=
  kernelAbsWeight (2/5) n+kernelAbsWeight (2/5) (n^2)+kernelAbsWeight (2/5) (n^3)

theorem h6LocalExcess_nonneg (n : ℕ) : 0 ≤ h6LocalExcess n := by
  exact add_nonneg (add_nonneg (kernelAbsWeight_nonneg _ _) (kernelAbsWeight_nonneg _ _))
    (kernelAbsWeight_nonneg _ _)

theorem h6LocalExcess_le_power {p : ℕ} (hp : p.Prime) :
    h6LocalExcess p ≤ h6PowerMajorant 6 p := by
  have h := kernelAbsWeight_local_bound (2/5) hp
  rw [(kernelAbsWeight_local_hasSum (2/5) hp).tsum_eq,
    kernelPrimeMajorant_two_fifths] at h
  unfold h6LocalExcess
  linarith

theorem h6RawLocalMajorant_nonneg {x : ℝ} (hx : 2 < x) :
    0 ≤ h6RawLocalMajorant x := by
  unfold h6RawLocalMajorant
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x-2 := by linarith
  positivity

/-- Exact identification, including the fractional powers, at every prime p >= 5. -/
theorem h6LocalExcess_eq_raw {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    h6LocalExcess p = h6RawLocalMajorant p := by
  have h5r : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ)-2 := by linarith
  rcases fiveRoughKernel_large_prime_coefficients hp h5 with ⟨h1,h2,h3⟩
  have he1 := congrArg (fun x : ℚ => (x : ℝ)) h1
  have he2 := congrArg (fun x : ℚ => (x : ℝ)) h2
  have he3 := congrArg (fun x : ℚ => (x : ℝ)) h3
  push_cast at he1 he2 he3
  unfold h6LocalExcess kernelAbsWeight
  rw [he1,he2,he3]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4/((p : ℝ)*((p : ℝ)-2))),
    abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity) :
      -(3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2)) < 0),
    abs_of_pos (by positivity : (0 : ℝ) < 2/((p : ℝ)^2*((p : ℝ)-2)))]
  rw [neg_div,neg_neg]
  push_cast
  have hd1 : 4/((p : ℝ)*((p : ℝ)-2)) = (4/((p : ℝ)-2))/(p : ℝ)^1 := by simp only [pow_one,div_div,mul_comm]
  have hd2 : (3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2)) =
      ((3*(p : ℝ)+2)/((p : ℝ)-2))/(p : ℝ)^2 := by simp only [pow_one,div_div,mul_comm]
  have hd3 : 2/((p : ℝ)^2*((p : ℝ)-2)) = (2/((p : ℝ)-2))/(p : ℝ)^2 := by simp only [pow_one,div_div,mul_comm]
  rw [hd1,hd2,hd3]
  have ht1 := div_pow_mul_rpow hp0 (4/((p : ℝ)-2)) (2/5) 1 1
  have ht2 := div_pow_mul_rpow hp0 ((3*(p : ℝ)+2)/((p : ℝ)-2)) (2/5) 2 2
  have ht3 := div_pow_mul_rpow hp0 (2/((p : ℝ)-2)) (2/5) 3 2
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,pow_one] at ht1 ht2 ht3 ⊢
  rw [ht1,ht2,ht3]
  norm_num [h6RawLocalMajorant]

end TwinBrunSieve
