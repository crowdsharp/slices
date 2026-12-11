import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-fermi-dirac-particle-hole-symmetry-exact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-fermi-dirac-particle-hole-symmetry-exact/ (exclude .lake/) -/



/-!
# Fermi–Dirac Occupation Particle-Hole Symmetry (1/(1 + e^x) + 1/(1 + e^{−x}) = 1; At Chemical Potential x = 0 Gives Exact Half-Filling 1/2!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-fermi-dirac-particle-hole-symmetry-exact` feeding `summit-quantum-statistics-planck-fermi`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-fermi-dirac-particle-hole-symmetry-exact`. -/
def lemma_statement : Prop :=
  ∀ ex : ℝ, 0 < ex → 1 / (1 + ex) + 1 / (1 + 1 / ex) = 1 ∧ ((1 : ℝ) / (1 + 1) = (1 : ℝ) / 2)

theorem target_lemma : lemma_statement := by
  intro e he
  refine ⟨?_, by norm_num⟩
  have h1 : 0 < 1+e := add_pos zero_lt_one he
  have hh : 1+1/e = (1+e)/e := by
    field_simp [he.ne']
    ring
  rw [hh, div_div_eq_mul_div, one_mul, ← add_div, div_self h1.ne']

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
