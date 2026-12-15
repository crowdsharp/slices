import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_108_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_108_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-108-3-coding-maceliece-welch-berlekamp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-108-3-coding-maceliece-welch-berlekamp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-108-3-coding-maceliece-welch-berlekamp`) feeding `summit-w12-coding-maceliece-welch-berlekamp-list-decoding-frontier` (Shangguan–Tamo–Guruswami Optimal List-Decoding Singleton Capacity Constant Frontier):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (26/36, 10/36)) -/
def w12_new_108_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((26 : ℝ) / (36 : ℝ)) * (u i) ^ 2 + ((10 : ℝ) / (36 : ℝ)) * (v i) ^ 2 -
      (((26 : ℝ) / (36 : ℝ)) * u i + ((10 : ℝ) / (36 : ℝ)) * v i) ^ 2)) =
      ((260 : ℝ) / (1296 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_new_108_3_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
