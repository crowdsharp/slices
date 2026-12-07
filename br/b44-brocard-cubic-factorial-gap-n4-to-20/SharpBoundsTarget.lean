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

/-- Cubic Brocard Exclusion Margin min_{4≤n≤20, m≥1} |n! + 1 − m³| ≥ C (Attained at |4! + 1 − 3³| = 2) (`min_{4 <= n <= 20, m >= 1} |n! + 1 - m^3| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 4 20, ∀ m : ℕ, C ≤ |((Nat.factorial n + 1 : ℕ) : ℝ) - ((m ^ 3 : ℕ) : ℝ)|

end SharpBounds
namespace SharpBounds
private theorem gap_of_sides {a d q : ℕ} (hl : q^3+d ≤ a) (hu : a+d ≤ (q+1)^3) (m : ℕ) :
    (d : ℝ) ≤ |(a : ℝ) - ((m^3 : ℕ) : ℝ)| := by
  rcases le_or_gt m q with h|h
  · have hm := Nat.pow_le_pow_left h 3
    have hs : ((m^3:ℕ):ℝ)+(d:ℝ) ≤ (a:ℝ) := by exact_mod_cast (show m^3+d ≤ a by omega)
    exact le_trans (by linarith : (d:ℝ) ≤ (a:ℝ) - ((m^3:ℕ):ℝ)) (le_abs_self _)
  · have hm := Nat.pow_le_pow_left (show q+1 ≤ m by omega) 3
    have hs : (a:ℝ)+(d:ℝ) ≤ ((m^3:ℕ):ℝ) := by exact_mod_cast (show a+d ≤ m^3 by omega)
    exact le_trans (by linarith : (d:ℝ) ≤ -((a:ℝ) - ((m^3:ℕ):ℝ))) (neg_le_abs _)
theorem target_bound : target_pred 2 := by
  let root (n:ℕ) := ([2,4,8,17,34,71,153,341,782,1839,4434,10935,27555,70852,185686,495486,1344956] : List ℕ).getD (n-4) 0
  have cert : ∀ n ∈ Finset.Icc 4 20, (root n)^3+2 ≤ n.factorial+1 ∧ n.factorial+1+2 ≤ (root n+1)^3 := by decide +kernel
  intro n hn m
  exact gap_of_sides (cert n hn).1 (cert n hn).2 m
end SharpBounds
#print axioms SharpBounds.target_bound
