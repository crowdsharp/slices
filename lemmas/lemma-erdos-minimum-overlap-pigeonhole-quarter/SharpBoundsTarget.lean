import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Interval

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_minimum_overlap_pigeonhole_quarter/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős Minimum Overlap Pigeonhole Difference-Sum Lemma ((4n − 1) · max_k Overlap(A, k) ≥ n²) (`lemma-erdos-minimum-overlap-pigeonhole-quarter`): Proves the foundational pigeonhole bound on Erdős's Minimum Overlap function: every pair (a, b) ∈ A × Aᶜ has integer difference a − b ∈ [−(2n − 1), 2n − 1] (at most 4n − 1 shifts), forcing some shift k to have at least n² / (4n − 1) > n / 4 representations. -/
def lemma_erdos_minimum_overlap_pigeonhole_quarter_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ A : Finset (Fin (2 * n)), A.card = n →
      ∃ k : ℤ,
        n ^ 2 ≤ (4 * n - 1) *
          ((A.product (Finset.univ \ A)).filter
            (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card

private theorem some_difference_large (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    ∃ k : ℤ, n ^ 2 ≤ (4 * n - 1) *
      ((A.product (Finset.univ \ A)).filter
        (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card := by
  let P := A.product (Finset.univ \ A)
  let D (p : Fin (2 * n) × Fin (2 * n)) : ℤ := (p.1.val : ℤ) - (p.2.val : ℤ)
  let I := Finset.Icc (1 - 2 * (n : ℤ)) (2 * (n : ℤ) - 1)
  let count (k : ℤ) := (P.filter (fun p => D p = k)).card
  have hmap : ∀ p ∈ P, D p ∈ I := by
    intro p _
    apply Finset.mem_Icc.mpr
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    change 1 - 2 * (n : ℤ) ≤ (p.1.val : ℤ) - (p.2.val : ℤ) ∧
      (p.1.val : ℤ) - (p.2.val : ℤ) ≤ 2 * (n : ℤ) - 1
    omega
  have hnonempty : I.Nonempty := ⟨0, Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image I count hnonempty
  have hbound := Finset.card_le_mul_card_image_of_maps_to hmap (count k) hmax
  have hP : P.card = n ^ 2 := by
    calc
      _ = A.card * (Finset.univ \ A).card := Finset.card_product _ _
      _ = _ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin, hA, show 2 * n - n = n by omega, pow_two]
  have hI : I.card = 4 * n - 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [hP, hI, Nat.mul_comm] at hbound
  exact ⟨k, hbound⟩

theorem target_lemma : lemma_erdos_minimum_overlap_pigeonhole_quarter_spec := by
  exact some_difference_large

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
