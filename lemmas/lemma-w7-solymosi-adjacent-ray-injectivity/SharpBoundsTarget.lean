import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Vector Sum Along Two Distinct Rays Through the Origin Is Injective (`lemma-w7-solymosi-adjacent-ray-injectivity`):
    Certifies the 2×2 determinant nonvanishing (s₂ − s₁ ≠ 0) making sums of adjacent Solymosi rays disjoint. -/
def lemma_w7_solymosi_adjacent_ray_injectivity_spec : Prop :=
  ∀ (s1 s2 x1 y1 x2 y2 : ℝ), s1 ≠ s2 →
    x1 + y1 = x2 + y2 → s1 * x1 + s2 * y1 = s1 * x2 + s2 * y2 → x1 = x2 ∧ y1 = y2

theorem target_lemma : lemma_w7_solymosi_adjacent_ray_injectivity_spec := by
  intro s1 s2 x1 y1 x2 y2 hne hadd hproj
  have hdet : (s1 - s2) * (x1 - x2) = 0 := by
    linear_combination hproj - s2 * hadd
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨hx, by linarith only [hadd, hx]⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
