import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Σ σ_2(k) > 0 -/
noncomputable def lemma_w16_sum_sigma2_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 2)

theorem target_lemma : lemma_w16_sum_sigma2_pos_spec := by
  intro n hn
  have h₁ := Finset.single_le_sum (s:=n.divisors) (f:=fun d : ℕ => (d:ℝ)^2)
    (fun _ _ => by positivity) (Nat.mem_divisors_self n (by omega))
  have h₂ := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => ∑ d ∈ k.divisors, (d:ℝ)^2)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact (pow_pos hn' 2).trans_le (h₁.trans h₂)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
