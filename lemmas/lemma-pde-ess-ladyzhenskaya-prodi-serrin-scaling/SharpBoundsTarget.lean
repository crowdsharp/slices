import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-ess-ladyzhenskaya-prodi-serrin-scaling/ -/



/-!
# 3D Ladyzhenskaya–Prodi–Serrin Scale-Invariant Line 2/q + 3/p = 1 Endpoints ((2, ∞) and (∞, 3))
CrowdSharp Stage 0 structural lemma `lemma-pde-ess-ladyzhenskaya-prodi-serrin-scaling` feeding `summit-nonlinear-pdes-dispersive-optimal-transport-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-ess-ladyzhenskaya-prodi-serrin-scaling`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) / 2 + 0 = 1) ∧ ((0 : ℝ) + (3 : ℝ) / 3 = 1) ∧ (∀ p : ℝ, 3 < p → (2 : ℝ) / (2 * p / (p - 3)) + 3 / p = 1)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro p hp
  have hp0 : p ≠ 0 := by linarith
  have hp3 : p - 3 ≠ 0 := by linarith
  field_simp [hp0, hp3] <;> ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
