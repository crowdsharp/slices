import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Stanley Chromatic Polynomial Reciprocity Theorem: Connects negative evaluations of chromatic polynomials to acyclic orientations. -/
noncomputable def lemma_b79_stanley_reciprocity_spec : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ((-1 : ℤ) ^ n) * (((-1 : ℤ) - 1) ^ n + (-1 : ℤ) ^ n * ((-1 : ℤ) - 1)) = (2 : ℤ) ^ n - 2

theorem target_lemma : lemma_b79_stanley_reciprocity_spec := by
  intro n hn
  rw [mul_add,← mul_assoc,← mul_pow,← mul_pow]
  norm_num [sub_eq_add_neg]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
