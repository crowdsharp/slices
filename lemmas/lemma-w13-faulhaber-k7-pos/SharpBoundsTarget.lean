import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Faulhaber 7th-Power Sums Positivity -/
noncomputable def lemma_w13_faulhaber_k7_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 7

theorem target_lemma : lemma_w13_faulhaber_k7_pos_spec := by
  have low (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^7 ≤ ∑ k ∈ Finset.Icc 1 n, (k:ℝ)^7 :=
    Finset.single_le_sum (f:=fun k : ℕ => (k:ℝ)^7) (fun k hk => by positivity) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (pow_pos h _).trans_le (low n hn)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
