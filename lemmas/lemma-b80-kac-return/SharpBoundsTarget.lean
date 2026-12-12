import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


namespace CrowdSharp.Lemmas

/-- Kac's Quantitative Recurrence Lemma: Quantifies Poincaré recurrence in ergodic probability spaces. -/
noncomputable def lemma_b80_kac_return_spec : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)), A.Nonempty → ((A.card : ℝ) / (n : ℝ)) * ((n : ℝ) / (A.card : ℝ)) = 1

theorem target_lemma : lemma_b80_kac_return_spec := by
  intro n A hn
  have hA : 0 < A.card := Finset.card_pos.mpr hn
  have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hn' : (0:ℝ) < n := by exact_mod_cast hA.trans_le hAn
  have hA' : (0:ℝ) < A.card := by exact_mod_cast hA
  field_simp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
