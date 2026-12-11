import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Vdw2x2DoublyStochasticPermFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Vdw2x2DoublyStochasticPermFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/vdw-2x2-doubly-stochastic-perm-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2×2 Doubly Stochastic Matrix Exact Permanent Floor (perm(M) ≥ C = 1/2) (`vdw-2x2-doubly-stochastic-perm-floor`):
    Exact sharp minimum permanent C = 1/2 over all 2x2 doubly stochastic matrices. -/
def Vdw2x2DoublyStochasticPermFloorBound (C : ℝ) : Prop :=
  ∀ M : Fin 2 → Fin 2 → ℝ,
    (∀ i j : Fin 2, 0 ≤ M i j) →
    (∀ i : Fin 2, ∑ j : Fin 2, M i j = 1) →
    (∀ j : Fin 2, ∑ i : Fin 2, M i j = 1) →
    C ≤ ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M i (σ i)

private theorem permTwo (M : Fin 2 → Fin 2 → ℝ)
    (hr : ∀ i, ∑ j : Fin 2, M i j = 1) (hc : ∀ j, ∑ i : Fin 2, M i j = 1) :
    (∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M i (σ i)) =
      (1 / 2 : ℝ) + 2 * ((M 0 0 - (1 / 2 : ℝ)) ^ 2) := by
  let e : Equiv.Perm (Fin 2) := Equiv.refl _
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {e,s} := by decide +revert
  have hn : e ≠ s := by decide +revert
  rw [hu, Finset.sum_pair hn, Fin.prod_univ_two, Fin.prod_univ_two]
  have hr₀ := hr 0
  have hc₀ := hc 0
  have hr₁ := hr 1
  simp only [Fin.sum_univ_two] at hr₀ hc₀ hr₁
  have h₁ : M 0 1 = 1-M 0 0 := by linarith
  have h₂ : M 1 0 = 1-M 0 0 := by linarith
  have h₃ : M 1 1 = M 0 0 := by linarith
  change M 0 0 * M 1 1 + M 0 1 * M 1 0 = _
  rw [h₁,h₂,h₃]
  ring

theorem target_bound : Vdw2x2DoublyStochasticPermFloorBound (1/2) := by
  intro M _ hr hc
  rw [permTwo M hr hc]
  linarith [sq_nonneg (M 0 0 - 1/2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
