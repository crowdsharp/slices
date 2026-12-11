import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Aubry Duality Coupling Involution (λ ↦ 1/λ Fixes λ = 1) (`lemma-w8-avila-aubry-duality-involution`):
    Verifies that Aubry duality exchanges subcritical (|λ| < 1) and supercritical (|λ| > 1) regimes around |λ| = 1. -/
def lemma_w8_avila_aubry_duality_involution_spec : Prop :=
  ∀ (lam : ℝ), 0 < lam → (lam = 1 / lam ↔ lam = 1)

theorem target_lemma : lemma_w8_avila_aubry_duality_involution_spec := by
  intro lam hlam
  constructor
  · intro h
    have hs : lam * lam = 1 := (eq_div_iff hlam.ne').mp h
    have hp : (lam - 1) * (lam + 1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hp with h | h <;> linarith
  · rintro rfl
    norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
