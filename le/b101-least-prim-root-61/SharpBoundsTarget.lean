import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Least Primitive Root g(61) ≤ C (Exact 2) (Smallest multiplicative generator of (Z/61Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ C ∧
    orderOf (g : ZMod 61) = 60

theorem target_bound : target_pred (2) := by
  unfold target_pred
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  change orderOf (2 : ZMod 61) = 60
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro q hq div
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := 60) (by norm_num) hq).2 div
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
