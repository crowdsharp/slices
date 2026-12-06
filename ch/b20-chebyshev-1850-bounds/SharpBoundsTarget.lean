/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b20-chebyshev-1850-bounds/ (or sharded slices/ch/b20-chebyshev-1850-bounds/; exclude .lake/) -/

import Mathlib.NumberTheory.LSeries.WeakPNT

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Chebyshev's (1850) explicit elementary upper constant
    `π(x) ≤ C * x / log x` for all sufficiently large `x` (Chebyshev: `C = 1.10555`). -/
def B20Chebyshev1850BoundsBound (C : ℝ) : Prop :=
  ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → (Nat.primeCounting (Nat.floor x) : ℝ) ≤ C * x / Real.log x

end SharpBounds

namespace SharpBounds

open Filter Topology Asymptotics

/-- The locked eventual inequality follows for every coefficient greater than one. -/
theorem b20_eventually_of_one_lt {C : ℝ} (hC : 1 < C) :
    B20Chebyshev1850BoundsBound C := by
  have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting
  have hh := (h.eventually (gt_mem_nhds hC)).and (eventually_gt_atTop (1 : ℝ))
  rcases eventually_atTop.mp hh with ⟨X, hX⟩
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h', hx1⟩ := hX x hx
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < C at h'
  have hp : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx1)
  have hb := (div_lt_iff₀ hp).mp h'
  exact hb.le.trans_eq (by ring)

theorem target_bound : B20Chebyshev1850BoundsBound (1000001 / 1000000 : ℝ) :=
  b20_eventually_of_one_lt (by norm_num)

end SharpBounds

#print axioms SharpBounds.target_bound
