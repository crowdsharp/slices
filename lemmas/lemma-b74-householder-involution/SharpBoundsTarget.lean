import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b74_householder_involution/ -/



namespace CrowdSharp.Lemmas

/-- Householder Reflector Involution & Symmetry: Key algebraic identity for Householder QR and Hessenberg reduction. -/
noncomputable def lemma_b74_householder_involution_spec : Prop :=
  ∀ (n : ℕ) (u x : Fin n → ℝ), (∑ i, (u i) ^ 2) = 1 → let H := fun v : Fin n → ℝ => (fun i => v i - 2 * (∑ j, u j * v j) * u i); H (H x) = x

theorem target_lemma : lemma_b74_householder_involution_spec := by
  intro n u x hu
  dsimp only
  let d : ℝ := ∑ i, u i*x i
  have hDot : (∑ i, u i*(x i-2*d*u i)) = -d := by
    calc
      _ = ∑ i, (u i*x i-2*d*(u i)^2) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,←Finset.mul_sum,hu]
        change d-2*d*1 = -d
        ring
  funext i
  change (x i-2*d*u i)-2*(∑ j,u j*(x j-2*d*u j))*u i = x i
  rw [hDot]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
