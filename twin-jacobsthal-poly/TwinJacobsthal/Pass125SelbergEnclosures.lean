import TwinJacobsthal.Pass125SweepEnclosures

/-! Certified Selberg initialization: an enclosure of G2 from below and Q6
from above gives enclosures of the upper main term and its full norm. -/
namespace TwinJacobsthal.Pass125
open Pass124
noncomputable section
set_option maxHeartbeats 2000000

theorem selbergQ6_nonneg {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p) (x : ℝ) :
    0 ≤ selbergQ6 Q x := by
  rw [selbergQ6_eq_prime_product_sum]
  apply Finset.sum_nonneg
  intro d hd
  apply Finset.prod_nonneg
  intro p hp
  have h5 : (5 : ℚ) ≤ p := by
    exact_mod_cast hQ p ((mem_selbergDivisorFamily.mp hd).1 hp)
  apply div_nonneg <;> nlinarith

def selbergRow (g q : ℚ) (hg : 0 < g) : Row where
  lo := 0
  hi := 1 / g
  loCost := 0
  hiCost := (q / g)^2
  lo_nonneg := le_rfl
  hi_nonneg := by positivity

theorem selbergRow_valid (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 5 ≤ p)
    (x : ℝ) (hx : 1 < x) (g q : ℚ) (hg : 0 < g)
    (hG : g ≤ selbergG2 Q x) (hQ6 : selbergQ6 Q x ≤ q) :
    Valid (selbergRow g q hg) ⟨.zero Q, selbergCandidate Q hQ x hx⟩ := by
  have hGp := selbergG2_pos hQ hx
  have hQp := selbergQ6_nonneg hQ x
  have hr : selbergQ6 Q x / selbergG2 Q x ≤ q / g :=
    div_le_div₀ (hQp.trans hQ6) hQ6 hg hG
  constructor
  · exact le_rfl
  · exact one_div_le_one_div_of_le hg hG
  · exact le_rfl
  · exact (sq_le_sq₀ (div_nonneg hQp hGp.le) (div_nonneg (hQp.trans hQ6) hg.le)).mpr hr

def emptyRow : Row := ⟨1, 1, 1, 1, by norm_num, by norm_num⟩
def trivialRow : Row := ⟨0, 1, 0, 1, by norm_num, by norm_num⟩

/-- A total initializer, with exact finite rational Selberg sums at sqrt(D).
Numerical certificates may replace it through TableValid. -/
noncomputable def exactSeedRows : RowTable
  | [], _ => emptyRow
  | p :: ps, D =>
      if 1 < Real.sqrt D then
        { lo := 0
          hi := max 0 (1 / selbergG2 (p :: ps).toFinset (Real.sqrt D))
          loCost := 0
          hiCost := (selbergQ6 (p :: ps).toFinset (Real.sqrt D) /
            selbergG2 (p :: ps).toFinset (Real.sqrt D))^2
          lo_nonneg := le_rfl
          hi_nonneg := le_max_left _ _ }
      else trivialRow

theorem exactSeedRows_valid : TableValid exactSeedRows seed := by
  intro ps hn h5 D
  cases ps with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons p ps =>
    by_cases hx : 1 < Real.sqrt D
    · simp only [exactSeedRows, seed.eq_2, if_pos hx, dif_pos hx]
      exact ⟨le_rfl, le_max_right _ _, le_rfl, le_rfl⟩
    · simp only [exactSeedRows, seed.eq_2, if_neg hx, dif_neg hx]
      exact ⟨le_rfl, (trivialUpper_fields _ hn).1.le,
        le_rfl, (trivialUpper_fields _ hn).2.le⟩

theorem exactIterateRows_valid (cap : BudgetCap) (n : ℕ) :
    TableValid (iterateRows exactSeedRows cap n) (iterate cap n) :=
  iterateRows_valid exactSeedRows cap exactSeedRows_valid n

end
end TwinJacobsthal.Pass125
