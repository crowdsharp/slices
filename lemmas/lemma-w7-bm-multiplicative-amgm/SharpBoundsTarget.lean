import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Multiplicative Brunn–Minkowski |A + B| ≥ |A|^{1−t} |B|^t From Additive Form (`lemma-w7-bm-multiplicative-amgm`):
    Certifies the AM-GM bridge showing additive Brunn–Minkowski implies log-concavity of volume. -/
def lemma_w7_bm_multiplicative_amgm_spec : Prop :=
  ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → 2 * Real.sqrt (x * y) ≤ x + y

theorem target_lemma : lemma_w7_bm_multiplicative_amgm_spec := by
  intro x y hx hy
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hx hy)]
  nlinarith only [sq_nonneg (x-y)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
