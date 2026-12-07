import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimum Nonzero Distance min_{8≤n≤15, m∈ℕ} |n! + 1 − m²| ≥ C Past (7, 5040) (`min_{8 <= n <= 15, m in N} |(n! + 1) - m^2| >= C  (1 -> sharp 80 at 8! + 1 = 201^2 - 80)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 8 15, ∀ m : ℕ, C ≤ |(((Nat.factorial n + 1 : ℕ) : ℝ) - ((m ^ 2 : ℕ) : ℝ))|

end SharpBounds
namespace SharpBounds
private theorem gap_of_sides {a d q : ℕ} (hl : q^2+d ≤ a) (hu : a+d ≤ (q+1)^2) (m : ℕ) :
    (d : ℝ) ≤ |(a : ℝ) - ((m^2 : ℕ) : ℝ)| := by
  rcases le_or_gt m q with h|h
  · have hm := Nat.pow_le_pow_left h 2
    have hs : ((m^2:ℕ):ℝ)+(d:ℝ) ≤ (a:ℝ) := by exact_mod_cast (show m^2+d ≤ a by omega)
    exact le_trans (by linarith : (d:ℝ) ≤ (a:ℝ) - ((m^2:ℕ):ℝ)) (le_abs_self _)
  · have hm := Nat.pow_le_pow_left (show q+1 ≤ m by omega) 2
    have hs : (a:ℝ)+(d:ℝ) ≤ ((m^2:ℕ):ℝ) := by exact_mod_cast (show a+d ≤ m^2 by omega)
    exact le_trans (by linarith : (d:ℝ) ≤ -((a:ℝ) - ((m^2:ℕ):ℝ))) (neg_le_abs _)
theorem target_bound : target_pred 80 := by
  have cert : ∀ n ∈ Finset.Icc 8 15, let a := n.factorial + 1; let q := a.sqrt; q^2+80 ≤ a ∧ a+80 ≤ (q+1)^2 := by decide +kernel
  intro n hn m
  exact gap_of_sides (cert n hn).1 (cert n hn).2 m
end SharpBounds
#print axioms SharpBounds.target_bound
