/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-sauer-shelah-vc-shattering`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-sauer-shelah-vc-shattering/ (exclude .lake/) -/

import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Sauer–Shelah–Vapnik–Chervonenkis Shattering Growth Theorem (|F| ≤ ∑_{k≤d} C(n, k)) (`summit-sauer-shelah-vc-shattering`):
    Every set family F ⊆ 2^{[n]} shattering no (d + 1)-element subset has cardinality at most ∑_{k=0}^d C(n, k).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-sauer-shelah-vc-shattering/`. -/
def target_conjecture : Prop :=
  ∀ (n d : ℕ) (F : Finset (Finset (Fin n))),
    (¬ ∃ S : Finset (Fin n), S.card = d + 1 ∧ ∀ T : Finset (Fin n), T ⊆ S → ∃ A ∈ F, A ∩ S = T) →
    F.card ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose n k

theorem target_theorem : target_conjecture := by
  intro n d F hn
  classical
  have hdim : F.vcDim ≤ d := by
    unfold Finset.vcDim
    apply Finset.sup_le
    intro S hS
    by_contra! hc
    obtain ⟨T,hTS,hTc⟩ := Finset.exists_subset_card_eq (show d+1 ≤ S.card by omega)
    have hT := (Finset.mem_shatterer.mp hS).mono_right hTS
    apply hn
    refine ⟨T,hTc,fun U hUT => ?_⟩
    obtain ⟨A,hAF,hAU⟩ := hT hUT
    exact ⟨A,hAF,by simpa only [Finset.inter_comm] using hAU⟩
  calc
    F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim, Nat.choose n k := by
      simpa only [Fintype.card_fin] using Finset.card_shatterer_le_sum_vcDim (𝒜 := F)
    _ ≤ _ := by
      rw [Nat.range_succ_eq_Iic]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans hdim)) (by simp)

#print axioms target_theorem

end SharpBounds
