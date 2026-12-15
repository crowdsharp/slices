import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_second_zagreb_kn_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_second_zagreb_kn_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-second-zagreb-kn-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-second-zagreb-kn-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complete-Graph Second Zagreb Positivity M₂(K_n) ≥ 1. -/
noncomputable def lemma_w9_second_zagreb_kn_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 1 ≤ (n * (n - 1) ^ 3) / 2

theorem target_lemma : lemma_w9_second_zagreb_kn_pos_spec := by
  intro n hn
  have hpow : 1 ≤ (n-1)^3 := by
    calc
      1 = 1^3 := rfl
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  change 2 ≤ n * (n-1)^3
  exact Nat.mul_le_mul hn hpow

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
