import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Real-part positivity of each nontrivial zero term Re(1/(s - ρ)) > 0 for Re(s) > 1. -/
def hadamard_zero_positivity_spec : Prop :=
  ∀ (s ρ : ℂ),
    1 < s.re → 0 < ρ.re → ρ.re < 1 →
    0 < (1 / (s - ρ)).re ∧
    (1 / (s - ρ) + 1 / (s - (1 - ρ))).re =
      (s.re - ρ.re) / ‖s - ρ‖ ^ 2 + (s.re - (1 - ρ.re)) / ‖s - (1 - ρ)‖ ^ 2

theorem target_lemma : hadamard_zero_positivity_spec := by
  intro s r hs hlo hhi
  have hpos : 0 < (s-r).re := by simp only [Complex.sub_re]; linarith
  have hne : s-r ≠ 0 := fun h => by simp [h] at hpos
  have hnorm := Complex.normSq_pos.mpr hne
  constructor
  · simpa [one_div,Complex.inv_re,div_eq_mul_inv] using mul_pos hpos (inv_pos.mpr hnorm)
  · simp only [one_div,Complex.add_re,Complex.inv_re,Complex.sub_re,Complex.one_re,Complex.normSq_eq_norm_sq,div_eq_mul_inv,one_mul]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
