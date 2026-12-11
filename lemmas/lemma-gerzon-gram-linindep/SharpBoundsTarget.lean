import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Gerzon Projection Independence Lemma for Equiangular Lines -/
noncomputable def lemma_gerzon_gram_linindep_spec : Prop :=
  ∀ (M : ℕ) (α : ℝ) (c : Fin M → ℝ),
    0 ≤ α → α < 1 → (∃ i : Fin M, c i ≠ 0) →
    0 < (1 - α ^ 2) * (∑ i : Fin M, (c i) ^ 2) + α ^ 2 * (∑ i : Fin M, c i) ^ 2

theorem target_lemma : lemma_gerzon_gram_linindep_spec := by
  intro M a c ha h1 hn
  obtain ⟨i,hi⟩ := hn
  have hs : 0 < ∑ j, c j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i))
  have hp : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+a)]
  exact add_pos_of_pos_of_nonneg (mul_pos hp hs) (mul_nonneg (sq_nonneg a) (sq_nonneg _))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
