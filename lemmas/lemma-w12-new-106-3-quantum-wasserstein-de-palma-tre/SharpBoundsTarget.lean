import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_106_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_106_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-106-3-quantum-wasserstein-de-palma-tre`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-106-3-quantum-wasserstein-de-palma-tre/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-106-3-quantum-wasserstein-de-palma-tre`) feeding `summit-w12-quantum-wasserstein-de-palma-trevisan-entropy-frontier` (Quantum Ornstein–Uhlenbeck & W₁ Wasserstein Continuity of Entropy Constant Frontier):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (20, 10)) -/
def w12_new_106_3_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((20 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (10 : ℝ) * (f (j + 1) - f j))) =
      (20 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (10 : ℝ) * (f N - f 0)

theorem target_lemma : w12_new_106_3_spec := by
  intro N f
  let F (j : ℕ) : ℝ := (20 : ℝ) * (f (j + 1) - f j) + 10 * f j
  calc
    _ = ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      dsimp only [F]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
