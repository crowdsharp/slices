import TwinJacobsthal.ContourPrimeSupport
import TwinJacobsthal.ContourKernelUniqueness

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

theorem contourBelow_eq_empty {x : ℝ} (hx : x≤1) : contourBelow x=∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro n hn
  obtain ⟨hn,hlt⟩ := mem_contourBelow.mp hn
  have : (1:ℝ)≤n := by exact_mod_cast hn
  linarith

theorem contourSum_eq_zero_of_le_one (f : ArithmeticFunction ℝ) {x : ℝ} (hx : x≤1) :
    contourSum f x=0 := by simp [contourSum,contourBelow_eq_empty hx]

theorem contourPrimeSupport_eq_empty {x : ℝ} (hx : x≤5) : contourPrimeSupport x=∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro p hp
  obtain ⟨_,h5,hlt⟩ := mem_contourPrimeSupport.mp hp
  have : (5:ℝ)≤p := by exact_mod_cast h5
  linarith

theorem contourPrimorial_eq_one {x : ℝ} (hx : x≤5) : contourPrimorial x=1 := by
  simp [contourPrimorial,contourPrimeSupport_eq_empty hx]

/-- The strict cutoff excludes p=5 at x=5: both original sieve sums are one. -/
theorem contourSquarefreeSum_initial (A : ℕ→ℝ) {x : ℝ} (h1 : 1<x) (h5 : x≤5) :
    contourSum (restrictSix (contourSquarefreeWeight A)) x=1 := by
  rw [contourSquarefreeSum_eq_divisorSum,contourPrimorial_eq_one h5]
  have hset : (contourBelow x).filter (fun n => n∣1)={1} := by
    ext n
    simp only [Finset.mem_filter,mem_contourBelow,Nat.dvd_one,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h; subst n; exact ⟨⟨by decide,by simpa using h1⟩,rfl⟩
  rw [hset]
  simp

theorem contour_initial_values {x : ℝ} (h1 : 1<x) (h5 : x≤5) :
    Q6 x=1 ∧ G2 x=1 :=
  ⟨contourSquarefreeSum_initial _ h1 h5,contourSquarefreeSum_initial _ h1 h5⟩

theorem contour_cutoff_one : Q6 1=0 ∧ G2 1=0 ∧ D6 1=0 ∧ T6 1=0 := by
  simp [Q6,G2,D6,T6,contourSum_eq_zero_of_le_one _ (le_refl 1)]

/-- Tests the first nonzero prime and the signs and denominators of all cubic coefficients. -/
theorem contour_kernel_at_five :
    qContourCorrection 5=2 ∧ qContourCorrection (5^2)= -7 ∧
    qContourCorrection (5^3)=4 ∧ qContourCorrection (5^4)=0 ∧
    gContourCorrection 5=4/15 ∧ gContourCorrection (5^2)= -17/75 ∧
    gContourCorrection (5^3)=2/75 ∧ gContourCorrection (5^4)=0 := by
  rw [qContourCorrection_prime (by decide : Nat.Prime 5) (by decide),
    qContourCorrection_prime_square (by decide : Nat.Prime 5) (by decide),
    qContourCorrection_prime_cube (by decide : Nat.Prime 5) (by decide),
    qContourCorrection_prime_pow_ge_four (by decide : Nat.Prime 5) 0,
    gContourCorrection_prime (by decide : Nat.Prime 5) (by decide),
    gContourCorrection_prime_square (by decide : Nat.Prime 5) (by decide),
    gContourCorrection_prime_cube (by decide : Nat.Prime 5) (by decide),
    gContourCorrection_prime_pow_ge_four (by decide : Nat.Prime 5) 0]
  norm_num

/-- Wheel exclusion applies to every positive power, including the singular p=2 input. -/
theorem contour_kernel_wheel_zero (k : ℕ) :
    qContourCorrection (2^(k+1))=0 ∧ qContourCorrection (3^(k+1))=0 ∧
    gContourCorrection (2^(k+1))=0 ∧ gContourCorrection (3^(k+1))=0 := by
  have h2 : ¬(2^(k+1)).Coprime 6 := by rw [Nat.coprime_pow_left_iff (by omega)]; decide
  have h3 : ¬(3^(k+1)).Coprime 6 := by rw [Nat.coprime_pow_left_iff (by omega)]; decide
  exact ⟨qContourCorrection_eq_zero h2,qContourCorrection_eq_zero h3,
    gContourCorrection_eq_zero h2,gContourCorrection_eq_zero h3⟩

end
end TwinJacobsthal
