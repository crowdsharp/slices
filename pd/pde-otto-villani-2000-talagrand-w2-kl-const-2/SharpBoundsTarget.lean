import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_otto_villani_t2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_otto_villani_t2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-otto-villani-2000-talagrand-w2-kl-const-2/ (exclude .lake/) -/


/-!
# Talagrand (1996) & Otto–Villani (JFA 2000) Quadratic Wasserstein Transport-Entropy Constant (2 in W₂² ≤ (2/ρ) KL)
CrowdSharp constant `pde-otto-villani-2000-talagrand-w2-kl-const-2` (Optimal Transport & PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-otto-villani-2000-talagrand-w2-kl-const-2`: Michel Talagrand (GAFA 1996, for standard Gaussian ρ = 1) and Felix Otto & Cédric Villani (J. Funct. Anal. 173, 2000, Fields Medal 2010, via Otto's Riemannian Wasserstein calculus & HWI interpolation!) proved that Log-Sobolev with constant 2/ρ implies quadratic transport-entropy W₂(μ, ν)² ≤ (2/ρ) D_KL(μ ‖ ν)—generalizing classical Pinsker TV² ≤ (1/2) KL to unbounded Euclidean/Riemannian spaces! -/
def pde_otto_villani_t2_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : pde_otto_villani_t2_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
