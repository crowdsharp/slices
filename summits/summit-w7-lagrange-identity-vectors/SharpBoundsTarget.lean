/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-lagrange-identity-vectors`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-lagrange-identity-vectors/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Lagrange's Vector Identity ((∑ aᵢ²)(∑ bᵢ²) − (∑ aᵢ bᵢ)² = ½ ∑_{i,j} (aᵢ bⱼ − aⱼ bᵢ)²) (`summit-w7-lagrange-identity-vectors`):
    Exact sum-of-squares algebraic deficit in the n-dimensional Cauchy–Schwarz inequality for all n ∈ ℕ and all vectors a, b : Fin n → ℝ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-lagrange-identity-vectors/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    2 * ((Finset.univ.sum (fun i => (a i) ^ 2)) * (Finset.univ.sum (fun i => (b i) ^ 2)) -
         (Finset.univ.sum (fun i => a i * b i)) ^ 2) =
    Finset.univ.sum (fun i => Finset.univ.sum (fun j => (a i * b j - a j * b i) ^ 2))

private theorem lagrange_identity (n : ℕ) (a b : Fin n → ℝ) :
    2 * ((∑ i, (a i)^2) * (∑ i, (b i)^2) - (∑ i, a i*b i)^2) =
      ∑ i, ∑ j, (a i*b j-a j*b i)^2 := by
  have h (i : Fin n) :
      (∑ j, (a i*b j-a j*b i)^2) =
        (a i)^2 * (∑ j, (b j)^2) - (2 * (a i*b i)) * (∑ j, a j*b j) +
         (b i)^2 * (∑ j, (a j)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem target_theorem : target_conjecture  := by
  exact lagrange_identity

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
