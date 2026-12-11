/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-yao-minimax-randomized-lower`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-yao-minimax-randomized-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Yao's Minimax Principle for Randomized vs. Distributional Algorithm Complexity (`summit-yao-minimax-randomized-lower`):
    For every non-negative cost matrix C(a, x) over deterministic algorithms a and inputs x, every input distribution μ and algorithm distribution p satisfy min_a E_{x~μ}[C(a,x)] ≤ max_x E_{a~p}[C(a,x)].
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-yao-minimax-randomized-lower/`. -/
def target_conjecture : Prop :=
  ∀ (A X : ℕ) (cost : Fin A → Fin X → ℝ) (p : Fin A → ℝ) (μ : Fin X → ℝ),
    1 ≤ A → 1 ≤ X →
    (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
    (∀ x : Fin X, 0 ≤ μ x) → (∑ x : Fin X, μ x = 1) →
    ∃ (a_best : Fin A) (x_worst : Fin X),
      (∑ x : Fin X, μ x * cost a_best x) ≤ (∑ a : Fin A, p a * cost a x_worst)

theorem target_theorem : target_conjecture := by
  intro A X cost p μ hA hX hp hpS hμ hμS
  let E := fun a : Fin A => ∑ x, μ x*cost a x
  let F := fun x : Fin X => ∑ a, p a*cost a x
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ E ⟨⟨0,hA⟩,Finset.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ F ⟨⟨0,hX⟩,Finset.mem_univ _⟩
  refine ⟨a,x,?_⟩
  calc
    E a = ∑ b, p b*E a := by rw [← Finset.sum_mul,hpS,one_mul]
    _ ≤ ∑ b, p b*E b := Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (ha b hb) (hp b)
    _ = ∑ y, μ y*F y := by
      simp only [E,F,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ y, μ y*F x := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (hμ y)
    _ = F x := by rw [← Finset.sum_mul,hμS,one_mul]

#print axioms target_theorem

end SharpBounds
