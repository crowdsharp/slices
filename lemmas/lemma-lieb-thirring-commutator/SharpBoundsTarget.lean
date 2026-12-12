import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_lieb_thirring_commutator_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_lieb_thirring_commutator_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-lieb-thirring-commutator`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-lieb-thirring-commutator/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 2×2 Symmetric Trace-Commutator Identity: tr(A²B² - (AB)²) = (1/2) ‖[A, B]‖_F² -/
noncomputable def lemma_lieb_thirring_commutator_spec : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 1 = A 1 0 → B 0 1 = B 1 0 →
    (∑ i : Fin 2, ((A * A) * (B * B)) i i) - (∑ i : Fin 2, ((A * B) * (A * B)) i i) =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ((A * B - B * A) i j) ^ 2

theorem target_lemma : lemma_lieb_thirring_commutator_spec := by
  intro A B hA hB
  simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, hA, hB]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
