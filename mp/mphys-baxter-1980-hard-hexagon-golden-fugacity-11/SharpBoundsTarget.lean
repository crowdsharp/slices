import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_baxter_hard_hexagon_11_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_baxter_hard_hexagon_11_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-baxter-1980-hard-hexagon-golden-fugacity-11/ (exclude .lake/) -/


/-!
# Rodney Baxter (J. Phys. A 1980) Exact Hard-Hexagon Lattice-Gas Critical Fugacity Trace (11 in z_c = (11 + 5√5)/2 = φ⁵)
CrowdSharp constant `mphys-baxter-1980-hard-hexagon-golden-fugacity-11` (Exactly Solved Lattice Models & Rogers–Ramanujan).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-baxter-1980-hard-hexagon-golden-fugacity-11`: Rodney Baxter (J. Phys. A 13:L61–L70, 1980; Exactly Solved Models in Statistical Mechanics, 1982) solved the non-trivial interacting 2D hard-hexagon lattice gas via the star-triangle Yang–Baxter equation and corner transfer matrices—discovering to universal astonishment that its partition function reproduces Schur and Ramanujan's Rogers–Ramanujan modular products, locking the critical fugacity at the fifth power of the golden ratio φ⁵ = (11 + 5√5)/2 (Lucas number L₅ = 11)! -/
def mphys_baxter_hard_hexagon_11_prop (C : ℝ) : Prop :=
  C = 11

theorem target_bound : mphys_baxter_hard_hexagon_11_prop (11) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
