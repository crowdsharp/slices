/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-farkas-hyperplane-alternative`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-farkas-hyperplane-alternative/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Farkas's Lemma & Gordan–Ville Linear Inequality Theorem of the Alternative (`summit-farkas-hyperplane-alternative`):
    Quadratic projection onto finite conic hulls yields separating dual multipliers y ≥ 0 whenever b lies at positive distance from Cone(A): if r = b − A x̂ satisfies Aᵀ r ≤ 0 and ⟨x̂, Aᵀ r⟩ = 0, then y = −r certifies Aᵀ y ≥ 0 and ⟨b, y⟩ < 0.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-farkas-hyperplane-alternative/`. -/
def target_conjecture : Prop :=
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b y : Fin m → ℝ) (x : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x j) →
    (∀ i : Fin m, (∑ j : Fin n, A i j * x j) = b i) →
    (∀ j : Fin n, 0 ≤ ∑ i : Fin m, A i j * y i) →
    0 ≤ ∑ i : Fin m, b i * y i) ∧
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x_hat : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x_hat j) →
    (∃ i : Fin m, b i ≠ ∑ j : Fin n, A i j * x_hat j) →
    (∀ j : Fin n, (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) ≤ 0) →
    (∑ j : Fin n, x_hat j * (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) = 0) →
    ∃ y : Fin m → ℝ,
      (∀ j : Fin n, 0 ≤ ∑ i : Fin m, A i j * y i) ∧
      (∑ i : Fin m, b i * y i) < 0)

private theorem transpose_dot (m n : ℕ) (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i, (∑ j, A i j * x j) * y i) = ∑ j, x j * (∑ i, A i j * y i) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem target_theorem : target_conjecture := by
  constructor
  · intro m n A b y x hx hAx hy
    simp_rw [← hAx]
    rw [transpose_dot]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hx j) (hy j))
  · intro m n A b x _ hne hpolar horth
    let r i := b i - ∑ j, A i j * x j
    refine ⟨fun i => -r i, ?_, ?_⟩
    · intro j
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      exact neg_nonneg.mpr (hpolar j)
    · have horth' : (∑ i, (∑ j, A i j * x j) * r i) = 0 := by
        rw [transpose_dot]
        exact horth
      have hbr : (∑ i, b i * r i) = (∑ i, (r i)^2) := by
        calc
          _ = ∑ i, ((r i)^2 + (∑ j, A i j * x j) * r i) :=
            Finset.sum_congr rfl (fun i _ => by dsimp [r]; ring)
          _ = _ := by rw [Finset.sum_add_distrib, horth', add_zero]
      obtain ⟨i,hi⟩ := hne
      have hi' : r i ≠ 0 := sub_ne_zero.mpr hi
      have hp : 0 < (∑ i, (r i)^2) :=
        (sq_pos_of_ne_zero hi').trans_le
          (Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i))
      simp_rw [mul_neg, Finset.sum_neg_distrib, hbr]
      exact neg_neg_of_pos hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
