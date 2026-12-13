import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-motzkin-straus-hub-turan-r3-g11-10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-motzkin-straus-hub-turan-r3-g11-10` — Extremal Graph Theory · Weighted Motzkin–Straus Lagrangians):
    Hub-Boosted Motzkin–Straus 3-Partite Turán Lagrangian Maximum at Hub Weight γ = 11/10.
    Exact maximum γ²(r−1)/(2(2γ(r−1) − (r−2))) = 121/340 of the hub-boosted 3-partite Motzkin–Straus quadratic form at γ = 11/10, sharpening the uniform-majorant Turán ceiling γ(r−1)/(2r) = 11/30. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (w : Fin 3 → Fin m → ℝ),
    (∀ s : Fin 3, ∀ i : Fin m, 0 ≤ w s i) →
    (∑ s : Fin 3, ∑ i : Fin m, w s i) = 1 →
    ((11 : ℝ) / (10 : ℝ)) * (∑ i : Fin m, w 0 i) * (1 - (∑ i : Fin m, w 0 i)) +
      ((1 : ℝ) / (2 : ℝ)) * (∑ s : Fin 3, ∑ t : Fin 3, if (s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t) then (∑ i : Fin m, w s i) * (∑ j : Fin m, w t j) else 0) ≤ C

theorem target_bound : target_pred (121/340) := by
  refine ⟨by norm_num, ?_⟩
  intro m w _ hmass
  let mass (i : Fin 3) : ℝ := ∑ j : Fin m, w i j
  change (∑ i, mass i) = 1 at hmass
  change ( 11/10 : ℝ) * mass 0 * (1 - mass 0) +
    (1 / (2 : ℝ)) * (∑ i : Fin 3, ∑ j : Fin 3,
      if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then mass i * mass j else 0) ≤ (121/340 : ℝ)
  have htotal : mass 0 + mass 1 + mass 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hmass
  have hlast : mass 2 = 1 - (mass 0 + mass 1) := by linarith only [htotal]
  norm_num [Fin.sum_univ_succ]
  have hv := sq_nonneg (1 - mass 0 - (11/17 : ℝ))
  have hs12 := sq_nonneg (mass 1 - mass 2)
  simp only [hlast] at hs12 ⊢
  nlinarith only [hv, hs12]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
