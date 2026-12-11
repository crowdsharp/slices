/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-parallelogram-law-polarization`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-parallelogram-law-polarization/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Parallelogram Law & Polarization Identity (‖u + v‖² + ‖u − v‖² = 2 ‖u‖² + 2 ‖v‖²) (`summit-w6-parallelogram-law-polarization`):
    Jordan–von Neumann's characterization of inner-product norms: ‖u + v‖² + ‖u − v‖² = 2 ‖u‖² + 2 ‖v‖² in every Euclidean space ℝ^n, uniquely recovering the inner product via polarization 4⟨u, v⟩ = ‖u + v‖² − ‖u − v‖². 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-parallelogram-law-polarization/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2) =
      2 * (∑ i : Fin n, (u i) ^ 2) + 2 * (∑ i : Fin n, (v i) ^ 2)

private theorem parallelogram (n : ℕ) (u v : Fin n → ℝ) :
    (∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2) =
      2 * (∑ i : Fin n, (u i) ^ 2) + 2 * (∑ i : Fin n, (v i) ^ 2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem target_theorem : target_conjecture := parallelogram

#print axioms target_theorem

end SharpBounds.Summits
