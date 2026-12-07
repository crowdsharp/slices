/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-dirichlet-diophantine-pigeonhole/ -/

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Dirichlet's approximation theorem: for any real α and integer Q ≥ 1, there exist 1 ≤ q ≤ Q and p ∈ ℤ with |qα - p| < 1/Q. -/
def dirichlet_approximation_spec : Prop :=
  ∀ (α : ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ Q ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ)

theorem target_lemma : dirichlet_approximation_spec := by
  intro α Q hQ
  obtain ⟨q, hq, hqQ, h⟩ := Real.exists_nat_abs_mul_sub_round_le α (n := Q) hQ
  refine ⟨q, round ((q : ℝ) * α), hq, hqQ, h.trans_lt ?_⟩
  have hpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  exact one_div_lt_one_div_of_lt hpos (by linarith)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
