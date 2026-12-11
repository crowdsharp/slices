import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- H_n^(5) ≥ 1 -/
noncomputable def lemma_w16_harm_h5_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 5)

theorem target_lemma : lemma_w16_harm_h5_ge_1_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => (1:ℝ)/(k:ℝ)^5)
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  norm_num only [Nat.cast_one,one_pow,div_one] at h
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
