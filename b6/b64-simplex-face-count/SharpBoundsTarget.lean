import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Exact nonempty face count of a `d`-simplex: `∑_{k=1}^{d+1} choose (d+1) k ≥ C * (2^(d+1) - 1)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, C * ((2 : ℝ) ^ (d + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 (d + 1), (Nat.choose (d + 1) k : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro d
  have h := Nat.sum_range_choose (d+1)
  have e : Finset.Icc 1 (d+1) = (Finset.range (d+2)).erase 0 := by ext k; simp; omega
  rw [e,one_mul]
  have h0 : 0 ∈ Finset.range (d+2) := by simp
  have he := Finset.sum_erase_add (s:=Finset.range (d+2)) (fun k => Nat.choose (d+1) k) h0
  rw [Nat.choose_zero_right,h] at he
  rw [←Nat.cast_sum]
  have hc := congrArg (fun k : ℕ => (k : ℝ)) he
  push_cast at hc
  push_cast
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
