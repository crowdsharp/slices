import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.erg_poonen_quad_period3_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : erg_poonen_quad_period3_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erg-poonen-1998-quadratic-rational-period-cap-3/ (exclude .lake/) -/


/-!
# Morton–Silverman (1994) & Flynn–Poonen–Schaefer / Stoll Quadratic Polynomial Rational Cycle Conjecture (N_max = 3)
CrowdSharp constant `erg-poonen-1998-quadratic-rational-period-cap-3` (Arithmetic Dynamics).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `erg-poonen-1998-quadratic-rational-period-cap-3`: Patrick Morton & Joseph Silverman (IMRN 1994) conjectured uniform boundedness |PrePer(φ, ℙ^N(K))| ≤ C(d, N, [K:ℚ]) (generalizing Mazur's elliptic torsion theorem to arithmetic dynamics!); for f_c(z) = z² + c over ℚ, cycles of periods 1, 2, 3 occur infinitely often (e.g. c = −29/16 has 3-cycle −1/4 ↦ −7/4 ↦ 5/4 ↦ −1/4), while Morton (1992) proved N = 4 never occurs, Flynn–Poonen–Schaefer (Duke 1997) proved N = 5 never occurs, and Poonen (1998) proved N ≤ 3 implies |PrePer(f_c, ℚ)| ≤ 9! -/
def erg_poonen_quad_period3_prop (C : ℝ) : Prop :=
  C = 3

theorem target_bound : erg_poonen_quad_period3_prop (3) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
