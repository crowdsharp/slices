import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.erg_kaloshin_billiard_deg2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : erg_kaloshin_billiard_deg2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erg-kaloshin-sorrentino-2018-birkhoff-ellipse-deg-2/ (exclude .lake/) -/


/-!
# Avila–De Simoi–Kaloshin (Ann. Math. 2016) & Kaloshin–Sorrentino (Ann. Math. 2018) Birkhoff Billiard Algebraic Degree (2)
CrowdSharp constant `erg-kaloshin-sorrentino-2018-birkhoff-ellipse-deg-2` (Dynamical Systems & Symplectic Geometry).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `erg-kaloshin-sorrentino-2018-birkhoff-ellipse-deg-2`: George David Birkhoff (1927) observed that inside an ellipse (degree-2 conic), every ray tangent to a confocal ellipse/hyperbola stays tangent forever (Poncelet's porism!) and conjectured ellipses are the ONLY smooth integrable planar billiards; Avila, De Simoi & Kaloshin (Ann. of Math. 184, 2016, near circles) and Vadim Kaloshin & Alfonso Sorrentino (Ann. of Math. 188, 2018, near ANY ellipse!) proved local Birkhoff rigidity! -/
def erg_kaloshin_billiard_deg2_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : erg_kaloshin_billiard_deg2_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
