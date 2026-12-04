import Goldbach.OrderedProductDeletion
import Goldbach.CompactOverlap

/-! Elementary finite tails. These require no prime-distribution estimates. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem odd_reciprocal_square_step {x : ℝ} (hx : 1 < x) :
    1/x^2 + 1/(2*(x+1)) ≤ 1/(2*(x-1)) := by
  have hm : 0 < x-1 := by linarith
  have hp : 0 < x+1 := by linarith
  have hx0 : 0 < x := by linarith
  apply (le_sub_iff_add_le).mp
  rw [div_sub_div _ _ (ne_of_gt (mul_pos (by norm_num) hm))
    (ne_of_gt (mul_pos (by norm_num) hp))]
  apply (div_le_div_iff₀ (sq_pos_of_pos hx0)
    (mul_pos (mul_pos (by norm_num) hm) (mul_pos (by norm_num) hp))).2
  nlinarith

/-- Spacing by two halves the integer reciprocal-square tail. -/
theorem finite_odd_reciprocal_square_tail (Q : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hQz : ∀ q ∈ Q, z ≤ q) (hodd : ∀ q ∈ Q, q % 2 = 1) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ 1/(2*((z : ℝ)-1)) := by
  revert hodd
  revert z
  refine Finset.induction_on_min (p := fun Q => ∀ z : ℕ, 2 ≤ z →
    (∀ q ∈ Q, z ≤ q) → (∀ q ∈ Q, q % 2 = 1) →
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ 1/(2*((z : ℝ)-1))) Q ?_ ?_
  · intro z hz _ _
    simp only [Finset.sum_empty]
    have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have : 0 < (z : ℝ)-1 := by linarith
    positivity
  · intro p Q hmin ih z hz hQz hodd
    have hpz := hQz p (by simp)
    have hp2 : 2 ≤ p := hz.trans hpz
    have hpodd := hodd p (by simp)
    have hpQ : p ∉ Q := fun hp => (lt_irrefl p) (hmin p hp)
    have hr := ih (p+2) (by omega) (fun q hq => by
      have := hmin q hq
      have := hodd q (Finset.mem_insert_of_mem hq)
      omega) (fun q hq => hodd q (Finset.mem_insert_of_mem hq))
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hstep := odd_reciprocal_square_step (x := (p : ℝ)) (by linarith)
    have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hdenz : 0 < 2*((z : ℝ)-1) := by linarith
    have hden : 2*((z : ℝ)-1) ≤ 2*((p : ℝ)-1) := by
      have hpzr : (z : ℝ) ≤ p := by exact_mod_cast hpz
      linarith
    have hlast : 1/(2*((p : ℝ)-1)) ≤ 1/(2*((z : ℝ)-1)) :=
      div_le_div_of_nonneg_left (by norm_num) hdenz hden
    simp only [Nat.cast_add, Nat.cast_ofNat] at hr
    have he : (p : ℝ)+2-1 = (p : ℝ)+1 := by ring
    rw [he] at hr
    rw [Finset.sum_insert hpQ]
    linarith

theorem finite_prime_reciprocal_square_tail (Q : Finset ℕ) (z : ℕ) (hz : 3 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ 1/(2*((z : ℝ)-1)) := by
  apply finite_odd_reciprocal_square_tail Q z (by omega) hQz
  intro q hq
  have hq3 : 3 ≤ q := hz.trans (hQz q hq)
  exact Nat.odd_iff.mp ((hQ q hq).odd_of_ne_two (by omega))

theorem finite_reciprocal_sum_le_card_div (Q : Finset ℕ) (z : ℕ) (hz : 0 < z)
    (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 1/(q : ℝ)) ≤ (Q.card : ℝ)/z := by
  calc
    _ ≤ ∑ _q ∈ Q, 1/(z : ℝ) := Finset.sum_le_sum (fun q hq =>
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hz)
        (by exact_mod_cast hQz q hq))
    _ = _ := by simp [div_eq_mul_inv]

theorem finite_prime_square_cost_bound (Q : Finset ℕ) (z L : ℕ) (hz : 3 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) ≤
      (L : ℝ)/((z : ℝ)-1)+2*Q.card := by
  have ht := finite_prime_reciprocal_square_tail Q z hz hQ hQz
  have he : (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) =
      2*(L : ℝ)*(∑ q ∈ Q, 1/(q : ℝ)^2)+2*Q.card := by
    simp only [Nat.cast_pow, div_eq_mul_inv, one_mul]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  rw [he]
  have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(L : ℝ) by positivity)
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have he' : 2*(L : ℝ)*(1/(2*((z : ℝ)-1))) = (L : ℝ)/((z : ℝ)-1) := by
    field_simp [show (z : ℝ)-1 ≠ 0 by linarith]
    ring
  rw [he'] at hb
  linarith

end SelbergCounting
end Goldbach
