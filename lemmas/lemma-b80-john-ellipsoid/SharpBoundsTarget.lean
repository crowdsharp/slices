import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b80_john_ellipsoid_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b80_john_ellipsoid_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b80-john-ellipsoid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b80-john-ellipsoid/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Fritz John Maximal Volume Ellipsoid Theorem: Bounds Banach–Mazur distance to Euclidean space by √d. -/
noncomputable def lemma_b80_john_ellipsoid_spec : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℝ), (∀ i, |x i| ≤ 1) → (∑ i, (x i) ^ 2) ≤ (d : ℝ)

theorem target_lemma : lemma_b80_john_ellipsoid_spec := by
  intro d x h
  calc
    (∑ i : Fin d, (x i)^2) ≤ ∑ _i : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (x i)) (h i) 2
    _ = d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
