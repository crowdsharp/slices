import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_nordstrom_robinson_gain_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_nordstrom_robinson_gain_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-nordstrom-robinson-1967-nonlinear-gain-2/ (exclude .lake/) -/


/-!
# Nordstrom–Robinson (1967) Nonlinear (16, 256, 6)₂ Code Size Advantage Over All Linear Codes (256 / 128 = 2)
CrowdSharp constant `code-nordstrom-robinson-1967-nonlinear-gain-2` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-nordstrom-robinson-1967-nonlinear-gain-2`: Alan Nordstrom (a 15-year-old high-school student!) & John Robinson (Inf. Control 1967) discovered a 256-word nonlinear binary code of length 16 and distance 6—TWICE as large as the optimal binary linear [16, 7, 6]₂ code (128 words, Griesmer/LP proven!), later explained by Hammons–Kumar–Calderbank–Sloane–Solé (IEEE TIT 1994) as the Gray image of the linear [8, 4] octacode over ℤ₄! -/
def code_nordstrom_robinson_gain_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : code_nordstrom_robinson_gain_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
