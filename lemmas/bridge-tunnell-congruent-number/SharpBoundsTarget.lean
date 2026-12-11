/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-tunnell-congruent-number/ -/

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Rational right triangle area equivalence: a² + b² = c² and (1/2)ab = n gives an explicit point on y² = x³ - n²x. -/
def bridge_congruent_elliptic_map_spec : Prop :=
  ∀ (a b c n : ℚ), a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * n →
    let x := (c / 2) ^ 2
    let y := (a ^ 2 - b ^ 2) * c / 8
    y ^ 2 = x ^ 3 - n ^ 2 * x

theorem target_lemma : bridge_congruent_elliptic_map_spec := by
  intro a b c n _ _ _ hpy harea
  dsimp only
  have he : c^4 - 16*n^2 = (a^2 - b^2)^2 := calc
    _ = (a^2+b^2)^2 - 4*(a*b)^2 := by rw [harea, hpy]; ring
    _ = _ := by ring
  calc
    _ = (c^2 / 64) * (a^2-b^2)^2 := by ring
    _ = (c^2 / 64) * (c^4 - 16*n^2) := by rw [he]
    _ = _ := by ring

#print axioms target_lemma

end CrowdSharp.Lemmas
