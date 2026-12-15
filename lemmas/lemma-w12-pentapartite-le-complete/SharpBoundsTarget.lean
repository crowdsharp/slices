import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_pentapartite_le_complete_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_pentapartite_le_complete_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-pentapartite-le-complete`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-pentapartite-le-complete/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 5-Partite Edges Bounded by K_{5n}. -/
noncomputable def lemma_w12_pentapartite_le_complete_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 10 * n ^ 2 ≤ (5 * n) * (5 * n - 1) / 2

theorem target_lemma : lemma_w12_pentapartite_le_complete_spec := by
  intro n hn
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  have h : 4*n ≤ 5*n-1 := by omega
  have hm := Nat.mul_le_mul_left (5*n) h
  nlinarith only [hm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
