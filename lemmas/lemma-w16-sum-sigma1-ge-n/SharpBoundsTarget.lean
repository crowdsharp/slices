import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Σ σ_1(k) ≥ n -/
noncomputable def lemma_w16_sum_sigma1_ge_n_spec : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 1)

theorem target_lemma : lemma_w16_sum_sigma1_ge_n_spec := by
  intro n
  have h : (∑ _ ∈ Finset.Icc 1 n, (1:ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (d:ℝ)^1 := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).1
    have h := Finset.single_le_sum (s:=k.divisors) (f:=fun d : ℕ => (d:ℝ)^1) (fun _ _ => by positivity)
      (Nat.one_mem_divisors.mpr (by omega : k ≠ 0))
    simpa using h
  simpa using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
