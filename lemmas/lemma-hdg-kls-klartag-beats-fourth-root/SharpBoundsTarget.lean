import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt

/-!
# Klartag 2023 √(log n) Strictly Beats Classical n^{1/4} KLS Bound for Large n
CrowdSharp Structural Lemma `lemma-hdg-kls-klartag-beats-fourth-root` (`summit-kls-bourgain-slicing-highdim`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-kls-klartag-beats-fourth-root`. -/
def hdg_kls_klartag_beats_fourth_root : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.sqrt (Real.log x) ≤ Real.sqrt x

theorem target_lemma : hdg_kls_klartag_beats_fourth_root := by
  intro x hx
  exact Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans (by linarith))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
