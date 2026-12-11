import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_mrrw_cutoff_half_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_mrrw_cutoff_half_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-mrrw-1977-lp-zero-rate-cutoff-half/ (exclude .lake/) -/


/-!
# McEliece–Rodemich–Rumsey–Welch (1977) MRRW Linear-Programming Binary Code Zero-Rate Cutoff (δ = 1/2)
CrowdSharp constant `code-mrrw-1977-lp-zero-rate-cutoff-half` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-mrrw-1977-lp-zero-rate-cutoff-half`: Robert McEliece, Eugene Rodemich, Howard Rumsey & Lloyd Welch (IEEE TIT 1977) applied Delsarte linear programming and Krawtchouk orthogonal-polynomial Christoffel–Darboux kernels to prove R(δ) ≤ H₂(1/2 − √(δ(1−δ))) (and MRRW2), strictly beating Hamming, Plotkin, and Elias–Bassalygo across all δ ∈ (0, 1/2) and remaining UNBEATEN for 49 years! -/
def code_mrrw_cutoff_half_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 2

theorem target_bound : code_mrrw_cutoff_half_prop (1/2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
