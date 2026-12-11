import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum


/-!
# Apéry ζ(3) Sequence Initial Checkpoints: A₀ = 1, A₁ = 5, A₂ = 73 Satisfy 2³ A₂ − (34·2³ − 51·2² + 27·2 − 5) A₁ + 1³ A₀ = 0? Exact (n+1)³ A_{n+1} = (34n³+51n²+27n+5) A_n − n³ A_{n−1}
CrowdSharp Structural Lemma `lemma-dioph-apery-recurrence-first-steps` (Diophantine & Transcendence — `summit-irrationality-zeta`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-apery-recurrence-first-steps`. -/
def dioph_apery_recurrence_first_steps : Prop :=
  1 ^ 3 * 5 = 5 * 1 ∧ 2 ^ 3 * 73 + 1 ^ 3 * 1 = (34 + 51 + 27 + 5) * 5

theorem target_lemma : dioph_apery_recurrence_first_steps := by
  norm_num [dioph_apery_recurrence_first_steps]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
