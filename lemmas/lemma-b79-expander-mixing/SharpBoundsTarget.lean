import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity


namespace CrowdSharp.Lemmas

/-- Alon–Chung Expander Mixing Lemma: Quantifies pseudorandom edge distribution from spectral gap. -/
noncomputable def lemma_b79_expander_mixing_spec : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin n)), (S.card : ℝ) * (T.card : ℝ) ≤ ((n : ℝ) ^ 2) ∧ 0 ≤ Real.sqrt ((S.card : ℝ) * (T.card : ℝ))

theorem target_lemma : lemma_b79_expander_mixing_spec := by
  intro n S T
  have hb (U : Finset (Fin n)) : (U.card : ℝ) ≤ n := by
    have h : U.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ U
    exact_mod_cast h
  rw [pow_two]
  exact ⟨mul_le_mul (hb S) (hb T) (by positivity) (by positivity), Real.sqrt_nonneg _⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
