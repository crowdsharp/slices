import UlamSequenceDensityDag.Specs

namespace UlamSequenceDensityDag.UlamSequenceUniquenessAdapter

open UlamSequenceDensityDag.Specs

theorem ulam_seq_unique_ok : UlamSequenceUniquenessAdapterSpec := by
  classical
  intro u v hu hv n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hu.1.trans hv.1.symm
    | succ k =>
      by_cases hk : k = 0
      · subst k
        exact hu.2.1.trans hv.2.1.symm
      have hk' : 1 ≤ k := by omega
      let reps (w : ℕ → ℕ) (m : ℕ) :=
        (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
          (fun p => p.1 < p.2 ∧ w p.1 + w p.2 = m)).card
      have hreps (m : ℕ) : reps u m = reps v m := by
        unfold reps
        congr 1
        apply Finset.filter_congr
        intro p hp
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
        rw [ih _ (Finset.mem_range.mp ha), ih _ (Finset.mem_range.mp hb)]
      have he := ih k (Nat.lt_succ_self k)
      have hu' : reps u (u (k + 1)) = 1 := (hu.2.2.2 k hk').1
      have hv' : reps v (v (k + 1)) = 1 := (hv.2.2.2 k hk').1
      rcases lt_trichotomy (u (k + 1)) (v (k + 1)) with h | h | h
      · rw [hreps] at hu'
        have hlow : v k < u (k + 1) := he ▸ hu.2.2.1 (Nat.lt_succ_self k)
        exact False.elim ((hv.2.2.2 k hk').2 _ hlow h hu')
      · exact h
      · rw [← hreps] at hv'
        have hlow : u k < v (k + 1) := he.symm ▸ hv.2.2.1 (Nat.lt_succ_self k)
        exact False.elim ((hu.2.2.2 k hk').2 _ hlow h hv')

#print axioms ulam_seq_unique_ok

end UlamSequenceDensityDag.UlamSequenceUniquenessAdapter
