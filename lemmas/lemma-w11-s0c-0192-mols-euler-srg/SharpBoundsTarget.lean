/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0192_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0192_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0192-mols-euler-srg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0192-mols-euler-srg/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0192-mols-euler-srg`) feeding `summit-mols-euler-srg` (Mutually Orthogonal Latin Squares (Euler Disproof) & SRGs):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 21, Offset 6) -/
def w11_s0c_0192_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((21 : ℝ) * M i j + (6 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((21 : ℝ) * M i j + (6 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0192_spec := by
  intro r c M
  let x (p : Fin r × Fin c) := (21 : ℝ) * M p.1 p.2 + 6
  simpa [x, Fintype.sum_prod_type, Fintype.card_prod, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r × Fin c => (1 : ℝ)) x)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
