/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_schweitzer_hyperbola_secant_chord_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_schweitzer_hyperbola_secant_chord_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-schweitzer-hyperbola-secant-chord`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-schweitzer-hyperbola-secant-chord/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hyperbola Secant Chord Inequality (0 < m ≤ a ≤ M ⟹ a + m M / a ≤ m + M) (`lemma-schweitzer-hyperbola-secant-chord`): Proves that the convex function f(a) = a + m M / a on [m, M] is bounded above by its endpoint value m + M. -/
def lemma_schweitzer_hyperbola_secant_chord_spec : Prop :=
  ∀ (m M a : ℝ), 0 < m → m ≤ a → a ≤ M → a + (m * M) / a ≤ m + M

private theorem hyperbola_secant (m M a : ℝ) (hm : 0<m) (hma : m≤a) (haM : a≤M) :
    a+(m*M)/a ≤ m+M := by
  have ha := hm.trans_le hma
  apply le_of_mul_le_mul_right _ ha
  have he : (a+(m*M)/a)*a = a^2+m*M := by field_simp [ha.ne'] <;> ring
  rw [he]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr haM)]

theorem target_lemma : lemma_schweitzer_hyperbola_secant_chord_spec := by
  exact hyperbola_secant

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
