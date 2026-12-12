/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-bpg-admissible-tuple-prime-gap-reduction/ -/

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Landmark Lemma — Infinitely Many Two-Prime Shifts of a Diameter-D Tuple Imply liminf (p_{n+1} − p_n) ≤ D (`lemma-bpg-admissible-tuple-prime-gap-reduction`):
    Clean combinatorial bridge: if infinitely many shifts n+H contain at least two distinct primes and H has diameter D, then infinitely many consecutive prime gaps satisfy p_{m+1} - p_m ≤ D. -/
def admissible_tuple_prime_gap_reduction : Prop :=
  ∀ (H : Finset ℕ) (D : ℕ),
    (∀ a ∈ H, ∀ b ∈ H, a - b ≤ D) →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card) →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ D

theorem target_lemma : admissible_tuple_prime_gap_reduction := by
  intro H D hdiam hshifts N
  obtain ⟨n, hn, hcard⟩ := hshifts (Nat.nth Nat.Prime N)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have gap (u v : ℕ) (hu : u ∈ H.filter (fun h => Nat.Prime (n + h)))
      (hv : v ∈ H.filter (fun h => Nat.Prime (n + h))) (huv : u < v) :
      ∃ m, N ≤ m ∧ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ D := by
    obtain ⟨huH, hup⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvH, hvp⟩ := Finset.mem_filter.mp hv
    obtain ⟨m, hm⟩ := Nat.subset_range_nth (p := Nat.Prime) hup
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) hvp
    have hNm : N ≤ m := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      (hn.trans (by rw [hm]; omega))
    have hmk : m < k := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by rw [hm, hk]; omega)
    have hnext : Nat.nth Nat.Prime (m + 1) ≤ Nat.nth Nat.Prime k :=
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hmk
    refine ⟨m, hNm, (Nat.sub_le_sub_right hnext _).trans ?_⟩
    simpa only [hk, hm, Nat.add_sub_add_left] using hdiam v hvH u huH
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact gap a b ha hb hab
  · exact gap b a hb ha hba

#print axioms target_lemma

end CrowdSharp.Lemmas
