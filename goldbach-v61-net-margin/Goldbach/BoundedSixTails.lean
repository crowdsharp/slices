import Goldbach.SixTailCertificates

/-! Finite upper-endpoint corrections for six-wheel reciprocal-square tails. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem finite_six_residue_square_tail_with_endpoint (Q : Finset ℕ) (z U r : ℕ)
    (hz : 4 ≤ z) (hzU : z ≤ U+6) (hQz : ∀ q ∈ Q, z ≤ q)
    (hQU : ∀ q ∈ Q, q ≤ U) (hres : ∀ q ∈ Q, q % 6 = r) :
    (∑ q ∈ Q, 1/(q : ℝ)^2)+1/(6*((U : ℝ)+3)) ≤ 1/(6*((z : ℝ)-3)) := by
  revert hQU hres
  revert z
  refine Finset.induction_on_min (p := fun Q => ∀ z : ℕ, 4 ≤ z → z ≤ U+6 →
    (∀ q ∈ Q, z ≤ q) → (∀ q ∈ Q, q ≤ U) → (∀ q ∈ Q, q % 6 = r) →
    (∑ q ∈ Q, 1/(q : ℝ)^2)+1/(6*((U : ℝ)+3)) ≤ 1/(6*((z : ℝ)-3))) Q ?_ ?_
  · intro z hz hzU _ _ _
    simp only [Finset.sum_empty, zero_add]
    have hzr : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have hzUr : (z : ℝ) ≤ (U : ℝ)+6 := by exact_mod_cast hzU
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  · intro p Q hmin ih z hz hzU hQz hQU hres
    have hpz := hQz p (by simp)
    have hpU := hQU p (by simp)
    have hpmod := hres p (by simp)
    have hpQ : p ∉ Q := fun hp => (lt_irrefl p) (hmin p hp)
    have hr := ih (p+6) (by omega) (by omega)
      (fun q hq => by
        have := hmin q hq
        have := hres q (Finset.mem_insert_of_mem hq)
        omega)
      (fun q hq => hQU q (Finset.mem_insert_of_mem hq))
      (fun q hq => hres q (Finset.mem_insert_of_mem hq))
    have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have hpzr : (z : ℝ) ≤ p := by exact_mod_cast hpz
    have hstep := six_residue_square_step (x := (p : ℝ)) (by linarith)
    have hlast : 1/(6*((p : ℝ)-3)) ≤ 1/(6*((z : ℝ)-3)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hr
    have he : (p : ℝ)+6-3 = (p : ℝ)+3 := by ring
    rw [he] at hr
    rw [Finset.sum_insert hpQ]
    linarith

def sixIntervalTail (z U : ℕ) : ℝ :=
  if z ≤ U then 1/(6*((z : ℝ)-3))-1/(6*((U : ℝ)+3)) else 0

theorem finite_six_interval_square_tail (Q : Finset ℕ) (z U r : ℕ) (hz : 4 ≤ z)
    (hQz : ∀ q ∈ Q, z ≤ q) (hQU : ∀ q ∈ Q, q ≤ U) (hres : ∀ q ∈ Q, q % 6 = r) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ sixIntervalTail z U := by
  unfold sixIntervalTail
  split_ifs with hzU
  · have h := finite_six_residue_square_tail_with_endpoint Q z U r hz (by omega) hQz hQU hres
    linarith
  · have he : Q = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq => by
      have := hQz q hq
      have := hQU q hq
      omega)
    simp [he]

def sixUpperOne (U : ℕ) : ℕ := 6*((U-1)/6)+1
def sixUpperFive (U : ℕ) : ℕ := 6*((U-5)/6)+5

theorem sixUpperOne_ge_of_mod {q U : ℕ} (hqU : q ≤ U) (hq : q % 6 = 1) :
    q ≤ sixUpperOne U := by unfold sixUpperOne; omega

theorem sixUpperFive_ge_of_mod {q U : ℕ} (hqU : q ≤ U) (hq : q % 6 = 5) :
    q ≤ sixUpperFive U := by unfold sixUpperFive; omega

theorem sixUpperOne_le {U : ℕ} (hU : 1 ≤ U) : sixUpperOne U ≤ U := by
  unfold sixUpperOne
  omega

theorem sixUpperFive_le {U : ℕ} (hU : 5 ≤ U) : sixUpperFive U ≤ U := by
  unfold sixUpperFive
  omega

def boundedWheelSquareTail (z U : ℕ) : ℝ :=
  min (wheelSquareTail z) (if z ≤ U then
    sixIntervalTail (sixCutoffOne z) (sixUpperOne U)+
      sixIntervalTail (sixCutoffFive z) (sixUpperFive U) else 0)

theorem finite_prime_reciprocal_square_bounded_tail (Q : Finset ℕ) (z U : ℕ) (hz : 5 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) (hQU : ∀ q ∈ Q, q ≤ U) :
    (∑ q ∈ Q, 1/(q : ℝ)^2) ≤ boundedWheelSquareTail z U := by
  apply le_min (finite_prime_reciprocal_square_wheel_tail Q z hz hQ hQz)
  split_ifs with hzU
  · have h1 := finite_six_interval_square_tail (Q.filter (fun q => q % 6 = 1))
      (sixCutoffOne z) (sixUpperOne U) 1 (by have := sixCutoffOne_ge z; omega)
      (fun q hq => sixCutoffOne_le_of_mod (hQz q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2)
      (fun q hq => sixUpperOne_ge_of_mod (hQU q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    have hm (q : ℕ) (hq : q ∈ Q.filter (fun q => ¬q % 6 = 1)) : q % 6 = 5 :=
      (prime_mod_six_one_or_five (hQ q (Finset.mem_filter.mp hq).1)
        (hz.trans (hQz q (Finset.mem_filter.mp hq).1))).resolve_left (Finset.mem_filter.mp hq).2
    have h5 := finite_six_interval_square_tail (Q.filter (fun q => ¬q % 6 = 1))
      (sixCutoffFive z) (sixUpperFive U) 5 (by have := sixCutoffFive_ge z; omega)
      (fun q hq => sixCutoffFive_le_of_mod (hQz q (Finset.mem_filter.mp hq).1) (hm q hq))
      (fun q hq => sixUpperFive_ge_of_mod (hQU q (Finset.mem_filter.mp hq).1) (hm q hq)) hm
    have hs := add_le_add h1 h5
    rw [Finset.sum_filter_add_sum_filter_not] at hs
    exact hs
  · have he : Q = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq => by
      have := hQz q hq
      have := hQU q hq
      omega)
    simp [he]

theorem boundedWheelSquareTail_le_previous (z U : ℕ) :
    boundedWheelSquareTail z U ≤ wheelSquareTail z := min_le_left _ _

theorem boundedWheelSquareTail_eq_zero {z U : ℕ} (hz : 5 ≤ z) (hUz : U < z) :
    boundedWheelSquareTail z U = 0 := by
  have hn : 0 ≤ wheelSquareTail z := by
    simpa only [Finset.sum_empty] using finite_prime_reciprocal_square_wheel_tail ∅ z hz (by simp) (by simp)
  unfold boundedWheelSquareTail
  rw [if_neg (by omega), min_eq_right hn]

theorem finite_prime_square_bounded_cost (Q : Finset ℕ) (z U L : ℕ) (hz : 5 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) (hQU : ∀ q ∈ Q, q ≤ U) :
    (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) ≤
      2*(L : ℝ)*boundedWheelSquareTail z U+2*Q.card := by
  have ht := finite_prime_reciprocal_square_bounded_tail Q z U hz hQ hQz hQU
  have he : (∑ q ∈ Q, 2*((L : ℝ)/(q^2 : ℕ)+1)) =
      2*(L : ℝ)*(∑ q ∈ Q, 1/(q : ℝ)^2)+2*Q.card := by
    simp only [Nat.cast_pow, div_eq_mul_inv, one_mul]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _

end SelbergCounting
end Goldbach
