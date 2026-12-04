import Goldbach.PhaseDeletionBounds

/-! Exact finite Buchstab partition. Each removed candidate is charged once,
at its first bad prime in the added support. The initial support is arbitrary. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def buchstabPrefix (P Q : Finset ℕ) (q : ℕ) : Finset ℕ :=
  P ∪ Q.filter (fun p => p < q)

theorem survivorCount_insert_partition (T P : Finset ℕ) (q : ℕ)
    (C : ℕ → Prop) (B : ℕ → ℕ → Prop) :
    survivorCount T P C B = survivorCount T (insert q P) C B +
      survivorCount T P (fun t => C t ∧ B q t) B := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t)) (fun t => ¬B q t)
  simpa only [survivorCount, Finset.filter_filter, Finset.forall_mem_insert,
    not_not, and_assoc, and_left_comm, and_comm] using h.symm

theorem buchstabPrefix_insert_max (P Q : Finset ℕ) {q : ℕ}
    (hq : ∀ p ∈ Q, p < q) : buchstabPrefix P (insert q Q) q = P ∪ Q := by
  unfold buchstabPrefix
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hp, h⟩
    · exact False.elim (lt_irrefl _ h)
    · exact hp
  · intro hp
    exact ⟨Or.inr hp, hq p hp⟩

theorem buchstabPrefix_insert_of_le (P Q : Finset ℕ) {p q : ℕ} (hpq : p ≤ q) :
    buchstabPrefix P (insert q Q) p = buchstabPrefix P Q p := by
  unfold buchstabPrefix
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ha, h⟩
    · exact False.elim (not_lt_of_ge hpq h)
    · exact ⟨ha,h⟩
  · rintro ⟨ha,h⟩
    exact ⟨Or.inr ha,h⟩

/-- No primality, non-overlap, or nonzero-product hypothesis is needed for
the exact identity. Such hypotheses enter only the arithmetic bounds. -/
theorem survivorCount_buchstab (T P Q : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) :
    survivorCount T P C B = survivorCount T (P ∪ Q) C B +
      ∑ q ∈ Q, survivorCount T (buchstabPrefix P Q q) (fun t => C t ∧ B q t) B := by
  induction Q using Finset.induction_on_max with
  | h0 => simp [buchstabPrefix]
  | @step q Q hq ih =>
    have hqQ : q ∉ Q := fun h => lt_irrefl q (hq q h)
    rw [Finset.sum_insert hqQ, buchstabPrefix_insert_max P Q hq]
    have hs : (∑ p ∈ Q, survivorCount T (buchstabPrefix P (insert q Q) p)
        (fun t => C t ∧ B p t) B) =
        ∑ p ∈ Q, survivorCount T (buchstabPrefix P Q p) (fun t => C t ∧ B p t) B := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [buchstabPrefix_insert_of_le P Q (hq p hp).le]
    rw [hs, Finset.union_insert]
    have h := survivorCount_insert_partition T (P ∪ Q) q C B
    omega

theorem survivorCount_buchstab_real (T P Q : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) :
    (survivorCount T (P ∪ Q) C B : ℝ) = (survivorCount T P C B : ℝ) -
      ∑ q ∈ Q, (survivorCount T (buchstabPrefix P Q q) (fun t => C t ∧ B q t) B : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (survivorCount_buchstab T P Q C B)
  push_cast at h
  linarith

/-- Finite lower-bound assembly; every leaf bound refers to the conditioned
count in the exact partition, rather than an unconditioned union bound. -/
theorem survivorCount_buchstab_lower (T P Q : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) (F : ℝ) (U : ℕ → ℝ)
    (hF : F ≤ (survivorCount T P C B : ℝ))
    (hU : ∀ q ∈ Q, (survivorCount T (buchstabPrefix P Q q)
      (fun t => C t ∧ B q t) B : ℝ) ≤ U q) :
    F - ∑ q ∈ Q, U q ≤ (survivorCount T (P ∪ Q) C B : ℝ) := by
  rw [survivorCount_buchstab_real]
  exact sub_le_sub hF (Finset.sum_le_sum hU)

end SelbergCounting
end Goldbach
