import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b52-mahler-volume-d2-disk/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Santaló Maximum Mahler Volume in `ℝ²`:
    regular `n`-gons inscribed in the unit circle have `Area(K_n) · Area(K_n^∘) → π²`, bounded above by `C` (exact `π²`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let aK := (n : ℝ) / 2 * Real.sin (2 * Real.pi / (n : ℝ))
    let aP := (n : ℝ) * Real.tan (Real.pi / (n : ℝ))
    aK * aP ≥ Real.pi ^ 2 → Real.pi ^ 2 ≤ C

theorem target_bound : target_pred (9.8696044011) := by
  intro n hn
  dsimp only
  intro _
  exact (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2).trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
