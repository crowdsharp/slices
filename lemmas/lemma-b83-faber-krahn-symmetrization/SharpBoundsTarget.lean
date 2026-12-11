import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b83_faber_krahn_symmetrization/ -/



namespace CrowdSharp.Lemmas

/-- Faber–Krahn Schwarz Symmetrization Principle: Proves the ball uniquely minimizes the principal Dirichlet eigenvalue. -/
noncomputable def lemma_b83_faber_krahn_symmetrization_spec : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → 2 * Real.pi ^ 2 / (a * b) ≤ Real.pi ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)

theorem target_lemma : lemma_b83_faber_krahn_symmetrization_spec := by
  intro a b ha hb
  have hp : 0 ≤ Real.pi^2 := sq_nonneg _
  have hh : 2/(a*b) ≤ (1/a^2+1/b^2 : ℝ) := by
    have he : (1/a^2+1/b^2 : ℝ)-2/(a*b) = (a-b)^2/(a*b)^2 := by
      field_simp [ha.ne',hb.ne']
      ring
    exact sub_nonneg.mp (he ▸ div_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ = Real.pi^2*(2/(a*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
