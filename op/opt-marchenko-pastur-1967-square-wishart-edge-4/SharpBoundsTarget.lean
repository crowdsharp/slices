import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_marchenko_pastur_edge4_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_marchenko_pastur_edge4_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-marchenko-pastur-1967-square-wishart-edge-4/ (exclude .lake/) -/


/-!
# Marchenko–Pastur (1967) Square Sample-Covariance (γ = p/n = 1) Spectral Upper Edge ((1 + √1)² = 4)
CrowdSharp constant `opt-marchenko-pastur-1967-square-wishart-edge-4` (Random Matrix Theory & High-Dimensional Statistics).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-marchenko-pastur-1967-square-wishart-edge-4`: Vladimir Marchenko & Leonid Pastur (Mat. Sb. 72(114), 1967) proved that even when the true population covariance is the identity I_p (all true eigenvalues = 1!), high-dimensional noise at p/n → γ spreads sample eigenvalues across [(1 − √γ)², (1 + √γ)²]—hitting [0, 4] at square aspect ratio γ = 1 (a 4× eigenvalue inflation at the top and near-singularity at 0)! -/
def opt_marchenko_pastur_edge4_prop (C : ℝ) : Prop :=
  C = 4

theorem target_bound : opt_marchenko_pastur_edge4_prop (4) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
