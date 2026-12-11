/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-vandermonde-chu-binomial-convolution-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-vandermonde-chu-binomial-convolution-all-n/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Chu–Vandermonde Binomial Convolution & Squared Binomial Sum ∑_{k=0}^n C(n, k)² = C(2n, n) (`summit-vandermonde-chu-binomial-convolution-all-n`):
    For all m, n, r ∈ ℕ, ∑_{k=0}^r C(m, k) C(n, r − k) = C(m + n, r), specializing at m = n = r via C(n, n − k) = C(n, k) to Lagrange's central binomial sum-of-squares ∑_{k=0}^n C(n, k)² = C(2n, n) ≥ 4^n / (n + 1)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-vandermonde-chu-binomial-convolution-all-n/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 = Nat.choose (2 * n) n) ∧
    4 ^ n ≤ (n + 1) * Nat.choose (2 * n) n

theorem target_theorem : target_conjecture := by
  intro n
  refine ⟨Nat.sum_range_choose_sq n, ?_⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1))
    (fun k => n.choose k) (fun _ => (1:ℕ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    Nat.sum_range_choose, Nat.sum_range_choose_sq] at h
  have he : ((2:ℕ)^n)^2 = 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  rw [he] at h
  simpa only [Nat.cast_id, Nat.mul_comm] using h

#print axioms target_theorem

end SharpBounds
