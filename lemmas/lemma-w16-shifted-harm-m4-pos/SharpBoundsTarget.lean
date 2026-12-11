import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Shifted H (m=4) > 0 -/
noncomputable def lemma_w16_shifted_harm_m4_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 4) : ℝ))

theorem target_lemma : lemma_w16_shifted_harm_m4_pos_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => (1:ℝ)/(((k+4):ℝ)))
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  exact (by norm_num : 0 < (fun k : ℕ => (1:ℝ)/(((k+4):ℝ))) 1).trans_le h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
