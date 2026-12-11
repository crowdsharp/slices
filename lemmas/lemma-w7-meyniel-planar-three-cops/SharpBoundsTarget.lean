import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Aigner–Fromme Planar Bound 3 ≤ √n Holds for All n ≥ 9 (`lemma-w7-meyniel-planar-three-cops`):
    Certifies that planar graphs (c(G) ≤ 3 by Aigner–Fromme) satisfy Meyniel's √n bound with constant 1 for n ≥ 9. -/
def lemma_w7_meyniel_planar_three_cops_spec : Prop :=
  ∀ (n : ℝ), 9 ≤ n → (3 : ℝ) ≤ Real.sqrt n

theorem target_lemma : lemma_w7_meyniel_planar_three_cops_spec := by
  intro n hn
  calc
    (3 : ℝ) = Real.sqrt ((3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hn)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
