import Goldbach.HigherOrderJ0Layers
import Goldbach.PrimeReciprocalTail

/-! Finite first J-weight moments with inclusive lower endpoints. Odd-prime
spacing controls the shift from 2/p to 2/(p-2) without a distribution theorem. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

def jWeightShift (p : ℕ) : ℝ := LogDP.jWeight p - 2/(p : ℝ)

theorem jWeightShift_identity {p : ℕ} (hp : 3 ≤ p) :
    jWeightShift p = 4/((p : ℝ)*((p : ℝ)-2)) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold jWeightShift LogDP.jWeight
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ)-2 ≠ 0 by linarith]
  ring

theorem jWeightShift_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ jWeightShift p := by
  rw [jWeightShift_identity hp]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  apply div_nonneg (by norm_num)
  exact mul_nonneg (by positivity) (by linarith)

/-- Each successive odd integer supplies the exact telescoping remainder. -/
theorem odd_jWeightShift_tail (B : Finset ℕ) (z : ℕ) (hz : 3 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ p) (hodd : ∀ p ∈ B, p % 2 = 1) :
    (∑ p ∈ B, jWeightShift p) ≤ 2/((z : ℝ)-2) := by
  revert hodd z
  refine Finset.induction_on_min (p := fun B => ∀ z : ℕ, 3 ≤ z →
    (∀ p ∈ B, z ≤ p) → (∀ p ∈ B, p % 2 = 1) →
    (∑ p ∈ B, jWeightShift p) ≤ 2/((z : ℝ)-2)) B ?_ ?_
  · intro z hz _ _
    simp only [Finset.sum_empty]
    have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
    exact div_nonneg (by norm_num) (by linarith)
  · intro p B hmin ih z hz hBz hodd
    have hpz := hBz p (by simp)
    have hp3 : 3 ≤ p := hz.trans hpz
    have hpodd := hodd p (by simp)
    have hpB : p ∉ B := fun hp => (lt_irrefl p) (hmin p hp)
    have hr := ih (p+2) (by omega) (fun q hq => by
      have := hmin q hq
      have := hodd q (Finset.mem_insert_of_mem hq)
      omega) (fun q hq => hodd q (Finset.mem_insert_of_mem hq))
    have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hzr : (3 : ℝ) ≤ z := by exact_mod_cast hz
    have hden : (z : ℝ)-2 ≤ (p : ℝ)-2 := sub_le_sub_right (by exact_mod_cast hpz) 2
    have ht := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : (0 : ℝ) < z-2) hden
    simp only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] at hr
    rw [Finset.sum_insert hpB]
    unfold jWeightShift LogDP.jWeight at *
    linarith

theorem prime_jWeightShift_tail {B : Finset ℕ} {z : ℝ}
    (hz : 3 ≤ z) (hprime : ∀ p ∈ B, p.Prime) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    (∑ p ∈ B, jWeightShift p) ≤ 2/(z-2) := by
  have hceil : (3 : ℕ) ≤ ⌈z⌉₊ := by
    exact_mod_cast hz.trans (Nat.le_ceil z)
  have ht := odd_jWeightShift_tail B ⌈z⌉₊ hceil (fun p hp => Nat.ceil_le.mpr (hBz p hp))
    (fun p hp => Nat.odd_iff.mp ((hprime p hp).odd_of_ne_two (by
      have h : (3 : ℝ) ≤ p := hz.trans (hBz p hp)
      have : 3 ≤ p := by exact_mod_cast h
      omega)))
  exact ht.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith)
    (sub_le_sub_right (Nat.le_ceil z) 2))

theorem firstMass_eq_reciprocal_add_shift (B : Finset ℕ) :
    firstMass B LogDP.jWeight = 2*(∑ p ∈ B, 1/(p : ℝ)) + ∑ p ∈ B, jWeightShift p := by
  unfold firstMass jWeightShift
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_one_div]
  ring

theorem firstMass_le_reciprocal {B : Finset ℕ} {z : ℝ}
    (hz : 3 ≤ z) (hprime : ∀ p ∈ B, p.Prime) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    firstMass B LogDP.jWeight ≤ 2*(∑ p ∈ B, 1/(p : ℝ)) + 2/(z-2) := by
  rw [firstMass_eq_reciprocal_add_shift]
  exact add_le_add_left (prime_jWeightShift_tail hz hprime hBz) _

/-- A finite prime interval with its lower endpoint excluded. -/
def primeReciprocalWindow (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p : ℝ)

theorem primeReciprocalWindow_eq_difference {a b : ℝ} (hab : a ≤ b) :
    primeReciprocalWindow a b = PrimeReciprocalTail.harmonic b - PrimeReciprocalTail.harmonic a := by
  have habf := Nat.floor_mono hab
  have hlo : (Finset.Icc 0 ⌊b⌋₊).filter (fun p => p ≤ ⌊a⌋₊) = Finset.Icc 0 ⌊a⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hhi : (Finset.Icc 0 ⌊b⌋₊).filter (fun p => ¬ p ≤ ⌊a⌋₊) = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have he := Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 ⌊b⌋₊)
    (fun p => p ≤ ⌊a⌋₊) PrimeReciprocalTail.coefficient
  rw [hlo, hhi] at he
  unfold primeReciprocalWindow PrimeReciprocalTail.harmonic AbelTail.partialSum
  simp only [Finset.sum_filter, PrimeReciprocalTail.coefficient] at *
  linarith

theorem reciprocal_support_strict_le {B : Finset ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, a < (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ b) :
    (∑ p ∈ B, 1/(p : ℝ)) ≤ primeReciprocalWindow a b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt ha).mpr (hlow p hp), (Nat.le_floor_iff (ha.trans hab)).mpr (hhigh p hp)⟩,hprime p hp⟩
  · intro p _ _
    exact div_nonneg (by norm_num) (Nat.cast_nonneg p)

/-- At most one member of an integer support can equal the real lower endpoint. -/
theorem reciprocal_endpoint_le {B : Finset ℕ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ p ∈ B, a ≤ (p : ℝ)) :
    (∑ p ∈ B.filter (fun (p : ℕ) => (p : ℝ) ≤ a), 1/(p : ℝ)) ≤ 1/a := by
  have he : ∀ p ∈ B.filter (fun (p : ℕ) => (p : ℝ) ≤ a), (p : ℝ) = a := by
    intro p hp
    exact le_antisymm (Finset.mem_filter.mp hp).2 (hlow p (Finset.mem_filter.mp hp).1)
  have hc : (B.filter (fun (p : ℕ) => (p : ℝ) ≤ a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (he p hp).trans (he q hq).symm
  calc
    _ = ∑ _p ∈ B.filter (fun (p : ℕ) => (p : ℝ) ≤ a), 1/a :=
      Finset.sum_congr rfl (fun p hp => by rw [he p hp])
    _ = ((B.filter (fun (p : ℕ) => (p : ℝ) ≤ a)).card : ℝ) * (1/a) := by simp
    _ ≤ 1/a := mul_le_of_le_one_left (div_nonneg (by norm_num) ha.le) (by exact_mod_cast hc)

/-- The +1/a term is needed when a itself is a prime in the inclusive support. -/
theorem reciprocal_support_inclusive_le {B : Finset ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, a ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ b) :
    (∑ p ∈ B, 1/(p : ℝ)) ≤ PrimeReciprocalTail.harmonic b - PrimeReciprocalTail.harmonic a + 1/a := by
  have hs := reciprocal_support_strict_le (B := B.filter (fun (p : ℕ) => ¬ (p : ℝ) ≤ a)) ha.le hab
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => lt_of_not_ge (Finset.mem_filter.mp hp).2)
    (fun p hp => hhigh p (Finset.mem_filter.mp hp).1)
  rw [primeReciprocalWindow_eq_difference hab] at hs
  have he := reciprocal_endpoint_le ha hlow
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun p => (p : ℝ) ≤ a) (fun p => 1/(p : ℝ))
  linarith

/-- The endpoint term and the odd-prime shift fit inside the advertised rational error. -/
theorem endpoint_shift_le {z : ℝ} (hz : 3 < z) : 2/z + 2/(z-2) ≤ 4/(z-3) := by
  have hz0 : 0 < z := by linarith
  have h2 : 0 < z-2 := by linarith
  have h3 : 0 < z-3 := by linarith
  have he : 2/z + 2/(z-2) = (4*z-4)/(z*(z-2)) := by
    field_simp
    ring
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hz0 h2) h3).mpr
  nlinarith

/-- Only the actual cumulative prime sums appear here; no analytic hypothesis. -/
theorem firstMass_le_harmonic_difference {B : Finset ℕ} {z U : ℝ}
    (hz : 3 < z) (hzU : z ≤ U) (hprime : ∀ p ∈ B, p.Prime)
    (hlow : ∀ p ∈ B, z ≤ (p : ℝ)) (hhigh : ∀ p ∈ B, (p : ℝ) ≤ U) :
    firstMass B LogDP.jWeight ≤
      2*(PrimeReciprocalTail.harmonic U - PrimeReciprocalTail.harmonic z) + 4/(z-3) := by
  have h1 := firstMass_le_reciprocal (le_of_lt hz) hprime hlow
  have h2 := reciprocal_support_inclusive_le (by linarith : 0 < z) hzU hprime hlow hhigh
  have h3 := endpoint_shift_le hz
  have hm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  simp only [mul_add, mul_one_div] at hm
  linarith

end ArithmeticSupports
end Goldbach
