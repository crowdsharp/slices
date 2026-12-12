import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_kramers_wannier_sinh_squared_identity : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_kramers_wannier_sinh_squared_identity := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-kramers-wannier-sinh-squared-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-kramers-wannier-sinh-squared-identity/ (exclude .lake/) -/



/-!
# Kramers–Wannier Self-Dual Algebraic Root: x = √2 + 1 ⟹ (x − 1/x)/2 = 1 (Exact e^{2 β_c J} = √2 + 1 for 2D Ising!)
CrowdSharp Structural Lemma `lemma-prob-kramers-wannier-sinh-squared-identity` (Probabilistic Combinatorics & Percolation — `summit-statistical-mechanics-ising-gibbs`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-kramers-wannier-sinh-squared-identity`. -/
def prob_kramers_wannier_sinh_squared_identity : Prop :=
  ∀ x : ℝ, x ≠ 0 → x ^ 2 - 2 * x - 1 = 0 → (x - 1 / x) / 2 = 1

theorem target_lemma : prob_kramers_wannier_sinh_squared_identity := by
  intro x hx h
  field_simp [hx]
  linear_combination h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
