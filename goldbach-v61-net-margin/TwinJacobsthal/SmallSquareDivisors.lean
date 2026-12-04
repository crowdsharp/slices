import TwinJacobsthal.SquareDivisorSpacing

namespace TwinJacobsthal
noncomputable section

theorem reciprocal_square_succ_le_difference {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : 1 / ((n : ℝ) * ((n : ℝ) + 1)) =
      1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
    field_simp
  rw [← he]
  exact one_div_le_one_div_of_le (mul_pos hp hp1) (by nlinarith)

theorem reciprocal_square_tail_finite {z Q : ℕ} (hz : 0 < z) (hzQ : z ≤ Q) :
    (∑ q ∈ Finset.Icc (z + 1) Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (z : ℝ) - 1 / (Q : ℝ) := by
  induction Q, hzQ using Nat.le_induction with
  | base => simp
  | succ Q hzQ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ht := reciprocal_square_succ_le_difference (show 0 < Q by omega)
    push_cast
    linarith

theorem reciprocal_square_tail_le {z : ℕ} (hz : 0 < z) (Q : ℕ) :
    (∑ q ∈ Finset.Icc (z + 1) Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  by_cases h : z ≤ Q
  · have ht := reciprocal_square_tail_finite hz h
    have hnon : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    linarith
  · have he : Finset.Icc (z + 1) Q = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [he, Finset.sum_empty]
    positivity

/-- All hits of squares with integer roots strictly above z and at most Q.
Primality is not required, so this is a valid overcount for prime squares. -/
def smallSquareHits (a L z Q : ℕ) : Finset ℕ :=
  (Finset.Icc (z + 1) Q).biUnion (fun q => intervalDivisorHits a L (q ^ 2))

theorem mem_smallSquareHits (a L z Q n : ℕ) :
    n ∈ smallSquareHits a L z Q ↔
      a ≤ n ∧ n ≤ a + L ∧ ∃ q, z < q ∧ q ≤ Q ∧ q ^ 2 ∣ n := by
  simp only [smallSquareHits, Finset.mem_biUnion, Finset.mem_Icc,
    intervalDivisorHits, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hzq, hqQ⟩, ⟨han, hnL⟩, hd⟩
    exact ⟨han, hnL, q, by omega, hqQ, hd⟩
  · rintro ⟨han, hnL, q, hzq, hqQ, hd⟩
    exact ⟨q, ⟨by omega, hqQ⟩, ⟨han, hnL⟩, hd⟩

theorem smallSquareHits_card_le_sum (a L Q : ℕ) {z : ℕ} (hz : 0 < z) :
    ((smallSquareHits a L z Q).card : ℝ) ≤
      ∑ q ∈ Finset.Icc (z + 1) Q, ((L : ℝ) / (q : ℝ) ^ 2 + 1) := by
  have hc : ((smallSquareHits a L z Q).card : ℝ) ≤
      ∑ q ∈ Finset.Icc (z + 1) Q, ((intervalDivisorHits a L (q ^ 2)).card : ℝ) := by
    unfold smallSquareHits
    exact_mod_cast Finset.card_biUnion_le
  apply hc.trans
  apply Finset.sum_le_sum
  intro q hq
  have hqpos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
  simpa only [Nat.cast_pow] using intervalDivisorHits_card_le_real a L (pow_pos hqpos 2)

/-- The small-square part has an explicit L/z+Q bound on every closed interval. -/
theorem smallSquareHits_card_le (a L Q : ℕ) {z : ℕ} (hz : 0 < z) :
    ((smallSquareHits a L z Q).card : ℝ) ≤ (L : ℝ) / z + Q := by
  have hs := smallSquareHits_card_le_sum a L Q hz
  have ht := reciprocal_square_tail_le hz Q
  have hc : ((Finset.Icc (z + 1) Q).card : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (show (Finset.Icc (z + 1) Q).card ≤ Q by rw [Nat.card_Icc]; omega)
  have he : (∑ q ∈ Finset.Icc (z + 1) Q, ((L : ℝ) / (q : ℝ) ^ 2 + 1)) =
      (L : ℝ) * (∑ q ∈ Finset.Icc (z + 1) Q, 1 / (q : ℝ) ^ 2) +
      (Finset.Icc (z + 1) Q).card := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_one_div, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  simpa only [mul_one_div] using hs.trans (add_le_add hm hc)

end
end TwinJacobsthal
