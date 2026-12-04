import Goldbach.NormalizedJ

/-! Exact rational certificates for normalized finite support sums. -/
set_option Elab.async false
open scoped BigOperators
namespace Goldbach
namespace LogDP

def rationalNormalizedJ (P : Finset ℕ) (W : ℕ) : ℚ :=
  (∏ p ∈ P, (1-2/(p : ℚ))) *
    ∑ d ∈ P.powerset, if (∏ p ∈ d, p)≤W then
      ∏ p ∈ d, (2/((p : ℚ)-2)) else 0

theorem rationalNormalizedJ_cast (P : Finset ℕ) (W : ℕ) :
    (rationalNormalizedJ P W : ℝ)=normalizedJ P W := by
  unfold rationalNormalizedJ normalizedJ sieveDensity supportSum jWeight
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hcast : (∏ p ∈ d, (p : ℝ))≤(W : ℝ) ↔ (∏ p ∈ d, p)≤W := by
    have he : ((∏ p ∈ d, p : ℕ) : ℝ) = ∏ p ∈ d, (p : ℝ) := by
      simp only [Nat.cast_prod]
    rw [← he,Nat.cast_le]
  by_cases h : (∏ p ∈ d, p)≤W
  · rw [if_pos h,if_pos (hcast.mpr h)]
    push_cast
    rfl
  · rw [if_neg h,if_neg (fun hh => h (hcast.mp hh))]
    norm_num

theorem normalizedJ_eq_of_rational {P : Finset ℕ} {W : ℕ} {q : ℚ}
    (h : rationalNormalizedJ P W=q) : normalizedJ P W=(q : ℝ) := by
  rw [← rationalNormalizedJ_cast,h]

end LogDP
end Goldbach
