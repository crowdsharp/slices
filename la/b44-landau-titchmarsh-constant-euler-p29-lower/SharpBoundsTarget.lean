import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Landau–Titchmarsh Constant Euler Prefix ∏_{p≤29 Prime} (1 + 1/(p(p − 1))) ≥ C (Approaching ζ(2)ζ(3)/ζ(6)) (`prod_{2 <= p <= 29 prime} (1 + 1 / (p * (p - 1))) >= C  (19/10 -> sharp 1.9293258...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 29).filter Nat.Prime).prod (fun p => (1 : ℝ) + 1 / (((p * (p - 1) : ℕ) : ℝ))))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (82402282638039/42710402662400) := by
  have he : ((Finset.Icc 2 29).filter Nat.Prime).prod (fun p => (1:ℚ)+1/((p*(p-1):ℕ):ℚ)) = (82402282638039/42710402662400:ℚ) := by decide +kernel
  have hr := congrArg (fun z : ℚ => (z:ℝ)) he
  push_cast at hr
  unfold target_pred
  push_cast
  exact hr.ge
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
