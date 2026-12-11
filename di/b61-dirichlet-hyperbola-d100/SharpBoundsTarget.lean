import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Exact Dirichlet divisor summatory `D(100) ≥ C` (exact `482`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ ∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ)

end SharpBounds

namespace SharpBounds

private def divisorCountSum (a b : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc a b, n.divisors.card

private theorem splitCount (a b : ℕ) (hab : a ≤ b) :
    divisorCountSum 1 b = divisorCountSum 1 a + divisorCountSum (a+1) b := by
  have he : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a+1) b := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  unfold divisorCountSum
  rw [he, Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro n hn hm
  simp only [Finset.mem_Icc] at hn hm
  omega
private theorem chunk1 : divisorCountSum 1 10 = 27 := by decide

private theorem chunk11 : divisorCountSum 11 20 = 39 := by decide

private theorem chunk21 : divisorCountSum 21 30 = 45 := by decide

private theorem chunk31 : divisorCountSum 31 40 = 47 := by decide

private theorem chunk41 : divisorCountSum 41 50 = 49 := by decide

private theorem chunk51 : divisorCountSum 51 60 = 54 := by decide

private theorem chunk61 : divisorCountSum 61 70 = 51 := by decide

private theorem chunk71 : divisorCountSum 71 80 = 56 := by decide

private theorem chunk81 : divisorCountSum 81 90 = 57 := by decide

private theorem chunk91 : divisorCountSum 91 100 = 57 := by decide

theorem target_bound : target_pred (482) := by
  have hc : divisorCountSum 1 100 = 482 := by rw [splitCount 90 100 (by decide), splitCount 80 90 (by decide), splitCount 70 80 (by decide), splitCount 60 70 (by decide), splitCount 50 60 (by decide), splitCount 40 50 (by decide), splitCount 30 40 (by decide), splitCount 20 30 (by decide), splitCount 10 20 (by decide), chunk1, chunk11, chunk21, chunk31, chunk41, chunk51, chunk61, chunk71, chunk81, chunk91]
  unfold target_pred
  dsimp only
  rw [← Nat.cast_sum]
  change (482:ℝ) ≤ (divisorCountSum 1 100:ℝ)
  rw [hc] <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
