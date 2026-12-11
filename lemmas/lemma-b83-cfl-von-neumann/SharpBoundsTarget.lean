import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_cfl_von_neumann_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_cfl_von_neumann_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-cfl-von-neumann`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-cfl-von-neumann/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Courant–Friedrichs–Lewy (CFL) Stability Condition: Necessary stability threshold for explicit finite-difference PDE solvers. -/
noncomputable def lemma_b83_cfl_von_neumann_spec : Prop :=
  ∀ (r θ : ℝ), 0 ≤ r → r ≤ (1 : ℝ) / 2 → |1 - 4 * r * (Real.sin (θ / 2)) ^ 2| ≤ 1

theorem target_lemma : lemma_b83_cfl_von_neumann_spec := by
  intro r θ hr hr'
  have hsin : Real.sin (θ/2)^2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one _)
  exact abs_le.mpr ⟨by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hsin),hr'],
    by nlinarith only [mul_nonneg hr (sq_nonneg (Real.sin (θ/2)))]⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
