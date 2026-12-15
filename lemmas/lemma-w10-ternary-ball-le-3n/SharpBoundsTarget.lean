import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_ternary_ball_le_3n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_ternary_ball_le_3n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-ternary-ball-le-3n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-ternary-ball-le-3n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ternary Hamming Ball Upper Bound V₃(n, t) ≤ 3^n. -/
noncomputable def lemma_w10_ternary_ball_le_3n_spec : Prop :=
  ∀ n t : ℕ, t ≤ n → ∑ j ∈ Finset.range (t + 1), Nat.choose n j * 2 ^ j ≤ 3 ^ n

theorem target_lemma : lemma_w10_ternary_ball_le_3n_spec := by
  intro n t ht
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), Nat.choose n j * 2^j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ht))
    _ = (2+1 : ℕ)^n := by
      rw [add_pow]
      simp only [one_pow, mul_one, one_mul, Nat.cast_id, Nat.mul_comm]
    _ = _ := rfl

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
