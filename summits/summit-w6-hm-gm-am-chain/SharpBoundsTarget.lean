/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-hm-gm-am-chain`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-hm-gm-am-chain/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Complete Two-Variable HM ≤ GM ≤ AM ≤ QM Mean Chain (∀ a, b > 0) (`summit-w6-hm-gm-am-chain`):
    The full classical four-mean hierarchy 2ab/(a+b) ≤ √(ab) ≤ (a+b)/2 ≤ √((a²+b²)/2) for all positive reals a, b > 0, with equality iff a = b. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-hm-gm-am-chain/`. -/
def target_conjecture : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b →
    2 * a * b / (a + b) ≤ Real.sqrt (a * b) ∧
    Real.sqrt (a * b) ≤ (a + b) / 2 ∧
    (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2)



theorem target_theorem : target_conjecture  := by
  intro a b ha hb
  have hsum : 0 < a+b := by positivity
  have hprod : 0 ≤ a*b := by positivity
  have hs := Real.sq_sqrt hprod
  have hg := Real.sqrt_nonneg (a*b)
  have hgm : Real.sqrt (a*b) ≤ (a+b)/2 := by
    nlinarith [sq_nonneg (a-b)]
  have hqm0 : 0 ≤ (a^2+b^2)/2 := by positivity
  have hq := Real.sq_sqrt hqm0
  have hq0 := Real.sqrt_nonneg ((a^2+b^2)/2)
  refine ⟨(div_le_iff₀ hsum).2 ?_, hgm, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hgm hg
    nlinarith
  · nlinarith [sq_nonneg (a-b)]

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
