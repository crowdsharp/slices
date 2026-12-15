import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_hamming_ball_ge1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_hamming_ball_ge1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-hamming-ball-ge1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-hamming-ball-ge1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hamming Sphere Volume V(n, t) ≥ n + 1 for t ≥ 1. -/
noncomputable def lemma_w2_comb_hamming_ball_ge1_spec : Prop :=
  ∀ n t : ℕ, 1 ≤ t → n + 1 ≤ ∑ i ∈ Finset.range (t + 1), Nat.choose n i

theorem target_lemma : lemma_w2_comb_hamming_ball_ge1_spec := by
  intro n t ht
  have hs : Finset.range 2 ⊆ Finset.range (t+1) :=
    Finset.range_mono (by omega)
  calc
    n+1 = ∑ i ∈ Finset.range 2, Nat.choose n i := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,
        Nat.choose_one_right,zero_add,Nat.add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
