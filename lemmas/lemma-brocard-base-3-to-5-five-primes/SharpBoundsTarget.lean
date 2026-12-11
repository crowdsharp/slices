import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Brocard Base Interval Certificate (Exactly 5 Primes {11, 13, 17, 19, 23} Lie Strictly Between 3² = 9 and 5² = 25) (`lemma-brocard-base-3-to-5-five-primes`): Verifies the base interval (p₂², p₃²) = (9, 25) of Brocard's Conjecture, certifying that {11, 13, 17, 19, 23} gives 5 ≥ 4 primes. -/
def lemma_brocard_base_3_to_5_five_primes_spec : Prop :=
  ((Finset.Ioo (3 ^ 2) (5 ^ 2)).filter Nat.Prime).card = 5

theorem target_lemma : lemma_brocard_base_3_to_5_five_primes_spec := by
  unfold lemma_brocard_base_3_to_5_five_primes_spec
  have h : ((Finset.Ioo (3 ^ 2) (5 ^ 2)).filter Nat.Prime) = {11,13,17,19,23} := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Ioo]
    by_cases h : 3^2 < n ∧ n < 5^2
    · obtain ⟨lo,hi⟩ := h
      norm_num at lo hi
      interval_cases n <;> norm_num
    · simp [h]
      norm_num at h
      omega
  rw [h]
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
