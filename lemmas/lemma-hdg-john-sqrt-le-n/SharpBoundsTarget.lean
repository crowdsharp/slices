import Mathlib.Analysis.Real.Sqrt

/-!
# Fritz John Symmetric vs. General Ellipsoid Bound: √n ≤ n for n ≥ 1
CrowdSharp Structural Lemma `lemma-hdg-john-sqrt-le-n` (`summit-kls-bourgain-slicing-highdim`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-john-sqrt-le-n`. -/
def hdg_john_sqrt_le_n : Prop :=
  ∀ n : ℝ, 1 ≤ n → Real.sqrt n ≤ n

theorem target_lemma : hdg_john_sqrt_le_n := by
  intro n hn
  exact Real.sqrt_le_self_iff.2 (Or.inr hn)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
