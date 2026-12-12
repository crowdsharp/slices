import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_bhatia_davis_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_bhatia_davis_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-bhatia-davis-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bhatia-davis-identity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bhatia–Davis Variance Identity: E[(b - X)(X - a)] = (b - μ)(μ - a) - Var(X) -/
noncomputable def lemma_bhatia_davis_identity_spec : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (a b : ℝ),
    (∑ i : Fin n, p i) = 1 →
    let μ := ∑ i : Fin n, p i * x i
    (∑ i : Fin n, p i * (b - x i) * (x i - a)) =
      (b - μ) * (μ - a) - ∑ i : Fin n, p i * (x i - μ) ^ 2

theorem target_lemma : lemma_bhatia_davis_identity_spec := by
  intro n x w a b hw
  let m := ∑ i : Fin n, w i * x i
  change (∑ i : Fin n, w i * (b - x i) * (x i - a)) =
    (b-m)*(m-a) - (∑ i : Fin n, w i * (x i - m)^2)
  have hexpand (z : ℝ) : (∑ i : Fin n, w i * (x i - z)^2) =
      (∑ i : Fin n, w i * (x i)^2) - 2*z*m + z^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 - (2*z)*(w i*x i) + z^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  have hcov : (∑ i : Fin n, w i * (b-x i) * (x i-a)) =
      (b+a)*m - (∑ i : Fin n, w i * (x i)^2) - b*a := by
    calc
      _ = ∑ i : Fin n, ((b+a)*(w i*x i) - w i*(x i)^2 - (b*a)*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  rw [hcov, hexpand m]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
