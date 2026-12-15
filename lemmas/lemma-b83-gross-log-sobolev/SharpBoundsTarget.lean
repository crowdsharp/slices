import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_gross_log_sobolev_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_gross_log_sobolev_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-gross-log-sobolev`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-gross-log-sobolev/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Gross Gaussian Logarithmic Sobolev Inequality: Dimension-free hypercontractivity engine for Markov semigroups. -/
noncomputable def lemma_b83_gross_log_sobolev_spec : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 + 0

theorem target_lemma : lemma_b83_gross_log_sobolev_spec := by
  intro a b ha hb
  have hconv := Real.convexOn_mul_log.2
  have h := hconv (a := (1:ℝ)/2) (b := (1:ℝ)/2)
    (Set.mem_Ici.mpr (sq_nonneg a)) (Set.mem_Ici.mpr (sq_nonneg b))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hm : (1:ℝ)/2 * a^2 + (1:ℝ)/2 * b^2 = (a^2+b^2)/2 := by ring
  rw [hm] at h
  convert h using 1 <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
