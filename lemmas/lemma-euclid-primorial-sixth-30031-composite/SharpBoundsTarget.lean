import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sixth Euclid Number Composite Certificate (2·3·5·7·11·13 + 1 = 30,031 = 59 × 509) (`lemma-euclid-primorial-sixth-30031-composite`): Certifies the famous first composite Euclid number 13# + 1 = 30,031 = 59 × 509, illustrating that every prime factor of p# + 1 strictly exceeds p without p# + 1 itself needing to be prime. -/
def lemma_euclid_primorial_sixth_30031_composite_spec : Prop :=
  (((Finset.Icc 2 13).filter Nat.Prime).prod id + 1 = 59 * 509) ∧
  Nat.Prime 59 ∧ Nat.Prime 509

theorem target_lemma : lemma_euclid_primorial_sixth_30031_composite_spec := by
  let S : Finset ℕ := {2,3,5,7,11,13}
  refine ⟨?_, by norm_num, by norm_num⟩
  have h : ((Finset.Icc 2 13).filter Nat.Prime) = S := by
    ext q
    simp only [S,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 13
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
