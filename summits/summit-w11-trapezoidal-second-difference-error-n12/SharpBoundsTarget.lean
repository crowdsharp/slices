import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-trapezoidal-second-difference-error-n12`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-trapezoidal-second-difference-error-n12/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-trapezoidal-second-difference-error-n12`, `S-2100`):
    Discrete Trapezoidal Second-Difference Peano Remainder Theorem on 12 Panels.
    Proves the exact discrete Peano kernel quadrature constant N(N²−1)/12 = 143 for unit-curvature sequences vanishing at endpoints 0 and 12.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-trapezoidal-second-difference-error-n12/`. -/
def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 12 = 0 →
    (∀ j ∈ Finset.range 11, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 13, f j| ≤ (143 : ℝ)

theorem target_theorem : target_conjecture := by
  unfold target_conjecture
  intro f h0 h12 h
  rw [abs_le]
  norm_num [Finset.sum_range_succ]
  have h20 := abs_le.mp (h 0 (by decide))
  norm_num at h20
  have h21 := abs_le.mp (h 1 (by decide))
  norm_num at h21
  have h22 := abs_le.mp (h 2 (by decide))
  norm_num at h22
  have h23 := abs_le.mp (h 3 (by decide))
  norm_num at h23
  have h24 := abs_le.mp (h 4 (by decide))
  norm_num at h24
  have h25 := abs_le.mp (h 5 (by decide))
  norm_num at h25
  have h26 := abs_le.mp (h 6 (by decide))
  norm_num at h26
  have h27 := abs_le.mp (h 7 (by decide))
  norm_num at h27
  have h28 := abs_le.mp (h 8 (by decide))
  norm_num at h28
  have h29 := abs_le.mp (h 9 (by decide))
  norm_num at h29
  have h30 := abs_le.mp (h 10 (by decide))
  norm_num at h30
  constructor <;> linarith only [h0, h12, h20.1, h20.2, h21.1, h21.2, h22.1, h22.2, h23.1, h23.2, h24.1, h24.2, h25.1, h25.2, h26.1, h26.2, h27.1, h27.2, h28.1, h28.2, h29.1, h29.2, h30.1, h30.2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
