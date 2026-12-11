import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Σ σ_1(k) ≥ n^1 -/
noncomputable def lemma_w16_sum_sigma1_ge_npow_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 1 ≤ ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 1)

theorem target_lemma : lemma_w16_sum_sigma1_ge_npow_spec := by
  intro n hn
  have h₁ := Finset.single_le_sum (s:=n.divisors) (f:=fun d : ℕ => (d:ℝ)^1)
    (fun _ _ => by positivity) (Nat.mem_divisors_self n (by omega))
  have h₂ := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => ∑ d ∈ k.divisors, (d:ℝ)^1)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  exact h₁.trans h₂

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
