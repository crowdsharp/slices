import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Explicit Rational Preperiodic Orbit for f(z) = z² − 2: 0 ↦ −2 ↦ 2 ↦ 2 (Fixed Point) (`lemma-morton-silverman-z2-minus-2-preperiodic`):
    Exhibits an explicit strictly preperiodic rational orbit of f(z) = z² − 2 over ℚ (which has 6 finite rational preperiodic points {0, ±1, ±2} plus ∞). -/
def lemma_morton_silverman_z2_minus_2_preperiodic_spec : Prop :=
  ((0 : ℚ) ^ 2 - 2 = -2) ∧ ((-2 : ℚ) ^ 2 - 2 = 2) ∧ ((2 : ℚ) ^ 2 - 2 = 2)

theorem target_lemma : lemma_morton_silverman_z2_minus_2_preperiodic_spec := by
  norm_num [lemma_morton_silverman_z2_minus_2_preperiodic_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
