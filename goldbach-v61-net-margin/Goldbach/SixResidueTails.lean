import Goldbach.TailJointCertificates

/-! Elementary reciprocal-square tails on the two six-wheel residue classes. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem six_residue_square_step {x : ℝ} (hx : 3 < x) :
    1/x^2 + 1/(6*(x+3)) ≤ 1/(6*(x-3)) := by
  have hm : 0 < x-3 := by linarith
  have hp : 0 < x+3 := by linarith
  have hx0 : 0 < x := by linarith
  apply (le_sub_iff_add_le).mp
  rw [div_sub_div _ _ (ne_of_gt (mul_pos (by norm_num) hm))
    (ne_of_gt (mul_pos (by norm_num) hp))]
  apply (div_le_div_iff₀ (sq_pos_of_pos hx0)
    (mul_pos (mul_pos (by norm_num) hm) (mul_pos (by norm_num) hp))).2
  nlinarith

/-- A single residue class modulo six has spacing at least six. -/
theorem finite_six_residue_square_tail (Q : Finset ℕ) (z r : ℕ) (hz : 4 ≤ z)
    (hQz : ∀ q ∈ Q, z ≤ q) (hodd : ∀ q ∈ Q, q % 6 = r) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ 1/(6*((z : ℝ)-3)) := by
  revert hodd
  revert z
  refine Finset.induction_on_min (p := fun Q => ∀ z : ℕ, 4 ≤ z →
    (∀ q ∈ Q, z ≤ q) → (∀ q ∈ Q, q % 6 = r) →
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ 1/(6*((z : ℝ)-3))) Q ?_ ?_
  · intro z hz _ _
    simp only [Finset.sum_empty]
    have hz2 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have : 0 < (z : ℝ)-3 := by linarith
    positivity
  · intro p Q hmin ih z hz hQz hodd
    have hpz := hQz p (by simp)
    have hp2 : 4 ≤ p := hz.trans hpz
    have hpodd := hodd p (by simp)
    have hpQ : p ∉ Q := fun hp => (lt_irrefl p) (hmin p hp)
    have hr := ih (p+6) (by omega) (fun q hq => by
      have := hmin q hq
      have := hodd q (Finset.mem_insert_of_mem hq)
      omega) (fun q hq => hodd q (Finset.mem_insert_of_mem hq))
    have hp2r : (4 : ℝ) ≤ p := by exact_mod_cast hp2
    have hstep := six_residue_square_step (x := (p : ℝ)) (by linarith)
    have hz2 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have hdenz : 0 < 6*((z : ℝ)-3) := by linarith
    have hden : 6*((z : ℝ)-3) ≤ 6*((p : ℝ)-3) := by
      have hpzr : (z : ℝ) ≤ p := by exact_mod_cast hpz
      linarith
    have hlast : 1/(6*((p : ℝ)-3)) ≤ 1/(6*((z : ℝ)-3)) :=
      div_le_div_of_nonneg_left (by norm_num) hdenz hden
    simp only [Nat.cast_add, Nat.cast_ofNat] at hr
    have he : (p : ℝ)+6-3 = (p : ℝ)+3 := by ring
    rw [he] at hr
    rw [Finset.sum_insert hpQ]
    linarith

theorem prime_mod_six_one_or_five {q : ℕ} (hp : q.Prime) (h5 : 5 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have hcop := ProductCRT.six_coprime_prime hp h5
  have hmod := Nat.mod_lt q (by decide : 0 < 6)
  change Nat.gcd 6 q = 1 at hcop
  rw [Nat.gcd_rec] at hcop
  interval_cases h : q % 6 <;> norm_num [h] at hcop ⊢

def sixCutoffOne (z : ℕ) : ℕ := 6*((z+4)/6)+1
def sixCutoffFive (z : ℕ) : ℕ := 6*(z/6)+5

theorem sixCutoffOne_ge (z : ℕ) : z ≤ sixCutoffOne z := by unfold sixCutoffOne; omega
theorem sixCutoffFive_ge (z : ℕ) : z ≤ sixCutoffFive z := by unfold sixCutoffFive; omega

theorem sixCutoffOne_le_of_mod {z q : ℕ} (hzq : z ≤ q) (hq : q % 6 = 1) :
    sixCutoffOne z ≤ q := by unfold sixCutoffOne; omega

theorem sixCutoffFive_le_of_mod {z q : ℕ} (hzq : z ≤ q) (hq : q % 6 = 5) :
    sixCutoffFive z ≤ q := by unfold sixCutoffFive; omega

def wheelSquareTail (z : ℕ) : ℝ :=
  min (1/(2*((z : ℝ)-1)))
    (1/(6*((sixCutoffOne z : ℝ)-3))+1/(6*((sixCutoffFive z : ℝ)-3)))

theorem finite_prime_reciprocal_square_wheel_tail (Q : Finset ℕ) (z : ℕ) (hz : 5 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ wheelSquareTail z := by
  apply le_min
  · exact finite_prime_reciprocal_square_tail Q z (by omega) hQ hQz
  · have h1 := finite_six_residue_square_tail (Q.filter (fun q => q % 6 = 1))
      (sixCutoffOne z) 1 (by have := sixCutoffOne_ge z; omega)
      (fun q hq => sixCutoffOne_le_of_mod (hQz q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    have h5 := finite_six_residue_square_tail (Q.filter (fun q => ¬q % 6 = 1))
      (sixCutoffFive z) 5 (by have := sixCutoffFive_ge z; omega)
      (fun q hq => by
        have hp := prime_mod_six_one_or_five (hQ q (Finset.mem_filter.mp hq).1)
          (hz.trans (hQz q (Finset.mem_filter.mp hq).1))
        exact sixCutoffFive_le_of_mod (hQz q (Finset.mem_filter.mp hq).1)
          (hp.resolve_left (Finset.mem_filter.mp hq).2))
      (fun q hq => (prime_mod_six_one_or_five (hQ q (Finset.mem_filter.mp hq).1)
        (hz.trans (hQz q (Finset.mem_filter.mp hq).1))).resolve_left (Finset.mem_filter.mp hq).2)
    have hsum := add_le_add h1 h5
    rw [Finset.sum_filter_add_sum_filter_not] at hsum
    exact hsum

theorem wheelSquareTail_le_odd (z : ℕ) : wheelSquareTail z ≤ 1/(2*((z : ℝ)-1)) :=
  min_le_left _ _

theorem finite_prime_square_wheel_cost_bound (Q : Finset ℕ) (z L : ℕ) (hz : 5 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) ≤
      2*(L : ℝ)*wheelSquareTail z+2*Q.card := by
  have ht := finite_prime_reciprocal_square_wheel_tail Q z hz hQ hQz
  have he : (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) =
      2*(L : ℝ)*(∑ q ∈ Q, 1/(q : ℝ)^2)+2*Q.card := by
    simp only [Nat.cast_pow, div_eq_mul_inv, one_mul]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _

end SelbergCounting
end Goldbach
