import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_quaternary_ball_le_4n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_quaternary_ball_le_4n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-quaternary-ball-le-4n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-quaternary-ball-le-4n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Quaternary Hamming Ball Upper Bound V₄(n, t) ≤ 4^n. -/
noncomputable def lemma_w11_quaternary_ball_le_4n_spec : Prop :=
  ∀ n t : ℕ, t ≤ n → ∑ j ∈ Finset.range (t + 1), Nat.choose n j * 3 ^ j ≤ 4 ^ n

theorem target_lemma : lemma_w11_quaternary_ball_le_4n_spec := by
  intro n t ht
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), Nat.choose n j * 3^j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ht))
    _ = (3+1 : ℕ)^n := by
      rw [add_pow]
      simp only [one_pow, mul_one, one_mul, Nat.cast_id, Nat.mul_comm]
    _ = _ := rfl

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
