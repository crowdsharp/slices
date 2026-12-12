/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_wiener_star_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_wiener_star_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-wiener-star-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-wiener-star-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Star Wiener Formula Decomposition (n-1) + 2·C(n-1, 2) = (n-1)². -/
noncomputable def lemma_w4_graph_wiener_star_identity_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n - 1) + 2 * Nat.choose (n - 1) 2 = (n - 1) ^ 2

theorem target_lemma : lemma_w4_graph_wiener_star_identity_spec := by
  have h (k : ℕ) : k + 2 * k.choose 2 = k^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith only [ih]
  intro n _
  exact h (n-1)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
