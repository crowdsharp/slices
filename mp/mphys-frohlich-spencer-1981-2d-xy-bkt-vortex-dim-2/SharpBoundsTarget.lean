import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_frohlich_spencer_bkt_dim2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_frohlich_spencer_bkt_dim2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-frohlich-spencer-1981-2d-xy-bkt-vortex-dim-2/ (exclude .lake/) -/


/-!
# Fröhlich–Spencer (CMP 1981) Rigorous Berezinskii–Kosterlitz–Thouless Algebraic Spin-Wave Critical Spatial Dimension (2)
CrowdSharp constant `mphys-frohlich-spencer-1981-2d-xy-bkt-vortex-dim-2` (Statistical Mechanics & Topological Phase Transitions).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-frohlich-spencer-1981-2d-xy-bkt-vortex-dim-2`: Mermin & Wagner (1966) and Hohenberg (1967) proved continuous O(N) symmetries cannot break spontaneously in d ≤ 2 at any T > 0, leading physicists to believe no phase transition could exist in 2D XY magnets until Berezinskii (1971) & Kosterlitz–Thouless (1973, Nobel Prize 2016) predicted a topological vortex-binding transition, proved rigorously via multiscale Coulomb-gas sine-Gordon expansions by Jürg Fröhlich & Thomas Spencer (Comm. Math. Phys. 81:527–602, 1981; new short proofs by van Engelenburg–Lis 2023 & Aizenman et al.)! -/
def mphys_frohlich_spencer_bkt_dim2_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : mphys_frohlich_spencer_bkt_dim2_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
