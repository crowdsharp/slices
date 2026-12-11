import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Basic

/-!
# Rationalization Kills Finite-Order Torsion Classes (Atiyah–Hirzebruch Rescue)
CrowdSharp Structural Lemma `lemma-mill-hodge-rational-vs-integral-torsion` (Millennium Buildup — `summit-millennium-hodge-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-hodge-rational-vs-integral-torsion`. -/
def mill_hodge_rational_vs_integral_torsion : Prop :=
  ∀ (m : ℕ) (q : ℚ), m ≥ 1 → (m : ℚ) * q = 0 → q = 0

theorem target_lemma : mill_hodge_rational_vs_integral_torsion := by
  intro m q hm hmq
  have hmn : m ≠ 0 := by omega
  have hcast : (m : ℚ) ≠ 0 := by exact_mod_cast hmn
  exact (mul_eq_zero.mp hmq).resolve_left hcast

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
