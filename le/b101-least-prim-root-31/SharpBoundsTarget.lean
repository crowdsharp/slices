import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Least Primitive Root g(31) ≤ C (Exact 3) (Smallest multiplicative generator of (Z/31Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ C ∧
    orderOf (g : ZMod 31) = 30

theorem target_bound : target_pred (3) := by
  unfold target_pred
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  change orderOf (3 : ZMod 31) = 30
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro q hq div
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := 30) (by norm_num) hq).2 div
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
