/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BulowKlempererCompetitionDominanceRatio (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BulowKlempererCompetitionDominanceRatio (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/bulow-klemperer-competition-dominance-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bulow–Klemperer Universal (N + 1)-Vickrey to N-Myerson Revenue Ratio Floor (Rev_{N+1}^0 / Rev_N^★ ≥ 1) (`bulow-klemperer-competition-dominance-ratio`):
    Largest universal constant C ≤ 1 such that (N + 1)-bidder max virtual surplus is at least C times N-bidder truncated optimal virtual surplus whenever E[φ(V)] ≥ 0. -/
def BulowKlempererCompetitionDominanceRatio (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (φ p : Fin m → ℝ),
      (∀ t : Fin m, 0 ≤ p t) →
      (∑ t : Fin m, p t = 1) →
      0 ≤ (∑ t : Fin m, p t * φ t) →
      C * (Finset.univ.sum (fun t : Fin m => p t * max 0 (φ t))) ≤
        (Finset.univ.sum (fun q : Fin m × Fin m => p q.1 * p q.2 * max (φ q.1) (φ q.2)))

theorem target_bound : BulowKlempererCompetitionDominanceRatio 1 := by
  refine ⟨by norm_num,?_⟩
  intro m hm φ p hp hsum hMean
  rw [one_mul,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i hi
  simp_rw [mul_assoc,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  by_cases hi' : φ i < 0
  · rw [max_eq_left hi'.le]
    exact hMean.trans (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hp j)))
  · rw [max_eq_right (le_of_not_gt hi')]
    calc
      _ = (∑ j : Fin m, p j) * φ i := by rw [hsum,one_mul]
      _ = ∑ j : Fin m, p j*φ i := by rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hp j))

theorem coefficient_ceiling (C : ℝ) (h : BulowKlempererCompetitionDominanceRatio C) : C ≤ 1 := by
  have hh := h.2 1 (by decide) (fun _ => 1) (fun _ => 1) (by simp) (by simp) (by simp)
  simpa [Fintype.sum_prod_type] using hh

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
