import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Three-Term Titu's Lemma (a₁²/b₁ + a₂²/b₂ + a₃²/b₃ ≥ (a₁+a₂+a₃)²/(b₁+b₂+b₃)) (`lemma-w8-titu-three-term`):
    Certifies the 3-term specialization of Titu's lemma (which directly proves Nesbitt's inequality). -/
def lemma_w8_titu_three_term_spec : Prop :=
  ∀ (a1 a2 a3 b1 b2 b3 : ℝ), 0 < b1 → 0 < b2 → 0 < b3 →
    (a1 + a2 + a3) ^ 2 / (b1 + b2 + b3) ≤ a1 ^ 2 / b1 + a2 ^ 2 / b2 + a3 ^ 2 / b3

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w8_titu_three_term_spec := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ h₁ h₂ h₃
  let a : Fin 3 → ℝ := ![a₁, a₂, a₃]
  let b : Fin 3 → ℝ := ![b₁, b₂, b₃]
  have hb (i : Fin 3) (_ : i ∈ Finset.univ) : 0 < b i := by
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ a hb
  simpa [Fin.sum_univ_three, a, b] using h
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
