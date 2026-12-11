import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Faulhaber 7th-Power Sums Last-Term Lower Bound -/
noncomputable def lemma_w13_faulhaber_k7_ge_last_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 7 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 7

theorem target_lemma : lemma_w13_faulhaber_k7_ge_last_spec := by
  have low (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^7 ≤ ∑ k ∈ Finset.Icc 1 n, (k:ℝ)^7 :=
    Finset.single_le_sum (f:=fun k : ℕ => (k:ℝ)^7) (fun k hk => by positivity) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  exact low

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
