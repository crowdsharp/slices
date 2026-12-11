import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Cauchy–Schwarz density bridge: if ∑ r(n) ≥ A x and ∑ r(n)² ≤ B x, then |supp(r)| ≥ (A² / B) x. -/
def bridge_romanoff_cauchy_spec : Prop :=
  ∀ (A B x S1 S2 supp : ℝ), 0 < A → 0 < B → 0 < x → 0 < S2 →
    A * x ≤ S1 → S2 ≤ B * x → S1 ^ 2 ≤ supp * S2 →
    (A ^ 2 / B) * x ≤ supp

theorem target_lemma : bridge_romanoff_cauchy_spec := by
  intro A B x u v s hA hB hx hv hl hu he
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left ((sq_nonneg u).trans he) hv
  have h := (pow_le_pow_left₀ (mul_nonneg hA.le hx.le) hl 2).trans (he.trans (mul_le_mul_of_nonneg_left hu hs))
  have h1 : A^2*x ≤ s*B := (mul_le_mul_iff_left₀ hx).mp (by nlinarith only [h])
  rw [div_mul_eq_mul_div,div_le_iff₀ hB]
  exact h1

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
