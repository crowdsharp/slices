/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-chebyshev-korkine-monotone-sum-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-chebyshev-korkine-monotone-sum-all-n/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Chebyshev's Monotone Sum Inequality & Korkine's Double-Difference Identity (∀ n ∈ ℕ) (`summit-chebyshev-korkine-monotone-sum-all-n`):
    Korkine's algebraic identity n ∑_{i=1}^n a_i b_i − (∑ a_i)(∑ b_i) = (1/2) ∑_{i,j} (a_i − a_j)(b_i − b_j) immediately proves Chebyshev's Monotone Sum Inequality for all n ∈ ℕ whenever (a_i − a_j)(b_i − b_j) ≥ 0 (synchronous sequences) and reverses it for anti-synchronous sequences!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-chebyshev-korkine-monotone-sum-all-n/`. -/
def target_conjecture : Prop :=
  ∀ {n : ℕ} (a b : Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    (∑ i : Fin n, a i) * (∑ j : Fin n, b j) ≤ (n : ℝ) * (∑ i : Fin n, a i * b i)

private theorem korkine {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j)) =
      2 * (n : ℝ) * (∑ i : Fin n, a i * b i) - 2 * (∑ i : Fin n,a i) * (∑ j : Fin n,b j) := by
  have hrow (i : Fin n) :
      (∑ j, (a i - a j) * (b i - b j)) =
        (n : ℝ) * (a i * b i) - a i * (∑ j, b j) -
          (∑ j, a j) * b i + ∑ j, a j * b j := by
    calc
      _ = ∑ j : Fin n, (a i * b i - a i * b j - a j * b i + a j * b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem synchronous_bound {n : ℕ} (a b : Fin n → ℝ)
    (hs : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i, a i) * (∑ i, b i) ≤ (n : ℝ) * (∑ i, a i * b i) := by
  have h : 0 ≤ ∑ i, ∑ j, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hs i j))
  rw [korkine] at h
  linarith

theorem target_theorem : target_conjecture := by
  intro n a b h
  exact synchronous_bound a b h

#print axioms target_theorem

end SharpBounds
