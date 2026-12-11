import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_santos_hirsch_ratio_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_santos_hirsch_ratio_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-santos-2012-hirsch-polytope-diameter-ratio-44-43/ (exclude .lake/) -/


/-!
# Francisco Santos (Ann. of Math. 2012) Disproof of the Hirsch Conjecture Polytope Diameter-to-(n − d) Ratio (44/43)
CrowdSharp constant `opt-santos-2012-hirsch-polytope-diameter-ratio-44-43` (Polyhedral Combinatorics & Linear Programming).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-santos-2012-hirsch-polytope-diameter-ratio-44-43`: Warren Hirsch (1957, in a letter to George Dantzig about worst-case simplex-method pivot counts!) conjectured that the combinatorial edge-graph diameter of every d-polytope with n facets satisfies diam(P) ≤ n − d; Klee & Walkup (1967) disproved the unbounded case, and after 53 years Francisco Santos (Ann. of Math. 176:383–412, 2012, Fulkerson Prize 2015) constructed a 5-dimensional 'spindle' lifting to a 43-polytope with 86 facets and diameter ≥ 44 (and Matschke–Santos–Weibel 2015 cut it to d = 20, n = 40, diam = 21 → ratio 21/20)! -/
def opt_santos_hirsch_ratio_prop (C : ℝ) : Prop :=
  C ≥ (44 : ℝ) / 43

theorem target_bound : opt_santos_hirsch_ratio_prop (21/20) := by
  unfold opt_santos_hirsch_ratio_prop; norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
