import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_zagreb_m2_ge_m1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_zagreb_m2_ge_m1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-zagreb-m2-ge-m1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-zagreb-m2-ge-m1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube Second Zagreb Dominates First Zagreb for n ≥ 2. -/
noncomputable def lemma_w5_graph_zagreb_m2_ge_m1_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ^ 2 * 2 ^ n ≤ n ^ 3 * 2 ^ (n - 1)

theorem target_lemma : lemma_w5_graph_zagreb_m2_ge_m1_spec := by
  intro n hn
  have hs : (2 : ℕ)^n = 2^(n-1)*2 := calc
    _ = 2^((n-1)+1) := congrArg (fun k : ℕ => 2^k) (Nat.sub_add_cancel (show 1 ≤ n by omega)).symm
    _ = _ := pow_succ _ _
  rw [hs]

  calc
    _ = 2 * (n^2 * 2^(n-1)) := by ring
    _ ≤ n * (n^2 * 2^(n-1)) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
