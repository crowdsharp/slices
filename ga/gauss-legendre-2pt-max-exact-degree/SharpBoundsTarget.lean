import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GaussLegendre2PtMaxExactDegree (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GaussLegendre2PtMaxExactDegree (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/gauss-legendre-2pt-max-exact-degree/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Maximum Polynomial Degree Integrated Exactly by a 2-Node Rule on [−1, 1] (d_max = 3) (`gauss-legendre-2pt-max-exact-degree`):
    Largest degree C ≤ 3 for which a 2-node quadrature rule matches all monomial moments ∫_{−1}¹ t^k dt = (1 + (−1)^k)/(k + 1) for 0 ≤ k ≤ C. -/
def GaussLegendre2PtMaxExactDegree (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 3 ∧
  ∃ x1 x2 w1 w2 : ℝ,
    ∀ k : ℕ, (k : ℝ) ≤ C →
      w1 * (x1 ^ k) + w2 * (x2 ^ k) = (1 + (-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ)

theorem target_bound : GaussLegendre2PtMaxExactDegree (3) := by
  let s : ℝ := 1 / Real.sqrt 3
  have hsq : s ^ 2 = (1 / 3 : ℝ) := by
    dsimp only [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨by norm_num, le_rfl, -s, s, 1, 1, ?_⟩
  intro k hk
  have hkn : k ≤ 3 := by exact_mod_cast hk
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · rw [neg_sq, hsq]
    norm_num
  · norm_num
    ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
