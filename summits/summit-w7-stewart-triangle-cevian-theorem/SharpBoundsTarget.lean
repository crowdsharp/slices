/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-stewart-triangle-cevian-theorem`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-stewart-triangle-cevian-theorem/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Stewart's Cevian Identity (b² n + c² m = a (d² + m n) for Every Triangle Cevian) (`summit-w7-stewart-triangle-cevian-theorem`):
    Matthew Stewart (1746): for a cevian of length d dividing side a = m + n into segments m and n, b² n + c² m = a(d² + mn), unifying Apollonius's median theorem and the angle-bisector length formula. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-stewart-triangle-cevian-theorem/`. -/
def target_conjecture : Prop :=
  ∀ (m n d b c t : ℝ),
    b ^ 2 = d ^ 2 + m ^ 2 - 2 * d * m * t →
    c ^ 2 = d ^ 2 + n ^ 2 + 2 * d * n * t →
    b ^ 2 * n + c ^ 2 * m = (m + n) * (d ^ 2 + m * n)



theorem target_theorem : target_conjecture  := by
  intro m n d b c t hb hc
  rw [hb, hc]
  ring

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
