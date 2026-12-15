import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-finite-circle-point-count-p17/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-finite-circle-point-count-p17` — Arithmetic Geometry · Finite-Field Conic Point Counts):
    Finite-Field Unit-Circle Point Count #{x² + y² ≡ 1 (mod 17)} = 16.
    Exact point count p − (−1)^{(p−1)/2} = 16 of the affine conic x² + y² = 1 over 𝔽_17 (split torus p−1), improving degree-2 Bezout projection bound 2p = 34. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((Finset.univ.filter (fun xy : Fin 17 × Fin 17 => ((xy.1 : ℕ) ^ 2 + (xy.2 : ℕ) ^ 2) % 17 = 1)).card : ℕ) : ℝ) ≤ C

set_option maxRecDepth 20000

theorem target_bound : target_pred (16) := by
  unfold target_pred
  have hCount : (Finset.univ.filter (fun xy : Fin 17 × Fin 17 =>
      ((xy.1 : ℕ)^2 + (xy.2 : ℕ)^2) % 17 = 1)).card = 16 := by decide +kernel
  rw [hCount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
