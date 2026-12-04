import TwinJacobsthal.SmallSquareDivisors
import Mathlib.NumberTheory.Harmonic.Bounds

namespace TwinJacobsthal
noncomputable section

def largeSquareHits (a L Q : ℕ) : Finset ℕ := smallSquareHits a L Q (a + L)

def squareQuotientCover (a L Q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((a + L) / Q ^ 2)).biUnion
    (fun m => (squareQuotientRoots a L Q m).image (fun q => m * q ^ 2))

/-- Every large square divisor is enumerated by a positive bounded quotient,
and every enumerated value is an actual hit in the original interval. -/
theorem largeSquareHits_eq_quotientCover {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (L : ℕ) :
    largeSquareHits a L Q = squareQuotientCover a L Q := by
  ext n
  rw [largeSquareHits, mem_smallSquareHits]
  simp only [squareQuotientCover, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨han, hnL, q, hQq, hqX, hd⟩
    obtain ⟨m, hm⟩ := hd
    have hmpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      simp only [hm0, mul_zero] at hm
      omega
    have hmle : m ≤ (a + L) / Q ^ 2 := by
      apply (Nat.le_div_iff_mul_le (pow_pos hQ 2)).mpr
      have hs : Q ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hQq.le 2
      have ht := Nat.mul_le_mul_left m hs
      nlinarith
    refine ⟨m, Finset.mem_Icc.mpr ⟨hmpos, hmle⟩, q, ?_, by simpa [mul_comm] using hm.symm⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, hqX⟩, ?_⟩
    simpa [hm, mul_comm] using And.intro han hnL
  · rintro ⟨m, hm, q, hq, rfl⟩
    have hqr := Finset.mem_filter.mp hq
    have hqI := Finset.mem_Icc.mp hqr.1
    exact ⟨hqr.2.1, hqr.2.2, q, by omega, hqI.2, ⟨m, by ring⟩⟩

def squareQuotientHarmonic (M : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ)

theorem squareQuotientHarmonic_eq (M : ℕ) : squareQuotientHarmonic M = (harmonic M : ℝ) := by
  simp [squareQuotientHarmonic, harmonic_eq_sum_Icc]

theorem squareQuotientHarmonic_nonneg (M : ℕ) : 0 ≤ squareQuotientHarmonic M := by
  unfold squareQuotientHarmonic
  exact Finset.sum_nonneg (fun m _ => by positivity)

theorem squareQuotientHarmonic_le_log (M : ℕ) :
    squareQuotientHarmonic M ≤ 1 + Real.log ((M : ℝ) + 1) := by
  rw [squareQuotientHarmonic_eq]
  by_cases hM : M = 0
  · simp [hM]
  · have hp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    exact (harmonic_le_one_add_log M).trans (add_le_add_left (Real.log_le_log hp (by linarith)) 1)

/-- Exact finite large-square bound, including the quotient-counting term. -/
theorem largeSquareHits_card_le {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (L : ℕ) :
    ((largeSquareHits a L Q).card : ℝ) ≤
      ((L : ℝ) / Q) * squareQuotientHarmonic ((a + L) / Q ^ 2) +
        ((a + L) / Q ^ 2 : ℕ) := by
  rw [largeSquareHits_eq_quotientCover ha hQ L]
  let M := (a + L) / Q ^ 2
  have hu : ((squareQuotientCover a L Q).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 M, (((squareQuotientRoots a L Q m).image (fun q => m * q ^ 2)).card : ℝ) := by
    unfold squareQuotientCover
    exact_mod_cast Finset.card_biUnion_le
  have hi : (∑ m ∈ Finset.Icc 1 M,
      (((squareQuotientRoots a L Q m).image (fun q => m * q ^ 2)).card : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, ((L : ℝ) / ((m : ℝ) * Q) + 1) := by
    apply Finset.sum_le_sum
    intro m hm
    have himage : (((squareQuotientRoots a L Q m).image (fun q => m * q ^ 2)).card : ℝ) ≤
        ((squareQuotientRoots a L Q m).card : ℝ) := by exact_mod_cast Finset.card_image_le
    exact himage.trans (squareQuotientRoots_card_le_real a L hQ (Finset.mem_Icc.mp hm).1)
  have he : (∑ m ∈ Finset.Icc 1 M, ((L : ℝ) / ((m : ℝ) * Q) + 1)) =
      ((L : ℝ) / Q) * squareQuotientHarmonic M + M := by
    rw [squareQuotientHarmonic, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    simp only [div_mul_eq_div_mul_one_div, mul_comm, div_mul_eq_div_div]
  exact (hu.trans hi).trans_eq he

theorem largeSquareHits_card_le_log {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (L : ℕ) :
    ((largeSquareHits a L Q).card : ℝ) ≤
      ((L : ℝ) / Q) * (1 + Real.log (((a + L) / Q ^ 2 : ℕ) + 1 : ℝ)) +
        ((a + L) / Q ^ 2 : ℕ) := by
  exact (largeSquareHits_card_le ha hQ L).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (squareQuotientHarmonic_le_log _) (by positivity)) _)

end
end TwinJacobsthal
