/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_central_trinomial_le_3n/ -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- Central Trinomial Upper Bound T_n ≤ 3^n. -/
noncomputable def lemma_w7_central_trinomial_le_3n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * Nat.choose (2 * k) k ≤ 3 ^ n

theorem target_lemma : lemma_w7_central_trinomial_le_3n_spec := by
  intro n
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j * 2 ^ j := by
      apply Finset.sum_le_sum_of_injOn (fun k : ℕ => 2 * k)
      · intro a _ b _ h
        change 2 * a = 2 * b at h
        omega
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k _
        exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (2 * k) k)
      · intro j _ _
        exact Nat.zero_le _
    _ = (2 + 1 : ℕ) ^ n := by
      simpa [Nat.mul_comm] using (add_pow (2 : ℕ) 1 n).symm

#print axioms target_lemma

end CrowdSharp.Lemmas
