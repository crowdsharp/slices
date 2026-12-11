import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_osterwalder_seiler_area_1_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_osterwalder_seiler_area_1_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-osterwalder-seiler-1978-lattice-ym-strong-gap-1/ (exclude .lake/) -/


/-!
# Osterwalder–Seiler (Ann. Phys. 1978) 4D Lattice Yang–Mills Strong-Coupling Mass-Gap & Area-Law Regime Indicator (1 → Continuum 0/Open)
CrowdSharp constant `mphys-osterwalder-seiler-1978-lattice-ym-strong-gap-1` (Constructive Gauge Theory & Lattice QCD).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-osterwalder-seiler-1978-lattice-ym-strong-gap-1`: Konrad Osterwalder & Erhard Seiler (Ann. Physics 110:440–471, 1978; Sourlas/Chatterjee 2019 dynamical/probabilistic bounds) proved rigorously via cluster expansions on Wilson's 4D lattice gauge action that at strong bare coupling g ≫ 1, 4D SU(N) lattice Yang–Mills satisfies Osterwalder–Schrader reflection positivity, an exact exponential mass gap m(g) > 0, and a strict Wilson area law Area(C)¹ (vs. perimeter law Perim(C) = Area^{1/2} in deconfined QED!)—leaving survival of the gap across weak coupling g → 0 as the Clay Millennium Prize! -/
def mphys_osterwalder_seiler_area_1_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : mphys_osterwalder_seiler_area_1_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
