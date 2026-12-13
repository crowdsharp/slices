import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_turan_le_complete_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_turan_le_complete_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-turan-le-complete`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-turan-le-complete/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Turán Edge Count Dominated by Complete Graph e(T(n,r)) ≤ C(n,2). -/
noncomputable def lemma_w7_turan_le_complete_spec : Prop :=
  ∀ n r : ℕ, 1 ≤ r → ((r - 1) * n ^ 2) / (2 * r) ≤ n * (n - 1) / 2 + n

theorem target_lemma : lemma_w7_turan_le_complete_spec := by
  intro n r hr
  have hr0 : 0 < r := by omega
  have hmono : (r-1)*n^2 ≤ r*n^2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  calc
    _ ≤ (r*n^2)/(2*r) := Nat.div_le_div_right hmono
    _ = n^2/2 := by rw [Nat.mul_comm 2 r,Nat.mul_div_mul_left _ _ hr0]
    _ ≤ _ := by
      have hn : n*n = n*(n-1)+n := by
        cases n with
        | zero => rfl
        | succ m =>
          simp only [Nat.succ_sub_one]
          ring
      rw [pow_two,hn]
      omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
