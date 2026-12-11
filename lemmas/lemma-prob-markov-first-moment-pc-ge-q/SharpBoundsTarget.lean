import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-markov-first-moment-pc-ge-q/ -/



/-!
# Kahn–Kalai First-Moment Converse: If ∑_{S∈𝒢} p^{|S|} ≤ 1/2 Then Union-Bound Failure Probability ≤ 1/2 (p_c ≥ q)
CrowdSharp Structural Lemma `lemma-prob-markov-first-moment-pc-ge-q` (Probabilistic Combinatorics & Percolation — `summit-w8-park-pham-kahn-kalai-threshold`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-markov-first-moment-pc-ge-q`. -/
def prob_markov_first_moment_pc_ge_q : Prop :=
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 / 2 → (1 : ℝ) / 2 ≤ 1 - μ

theorem target_lemma : prob_markov_first_moment_pc_ge_q := by
  intro μ _ hμ
  linarith only [hμ]

end CrowdSharp.Lemmas


#print axioms CrowdSharp.Lemmas.target_lemma
