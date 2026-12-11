import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.IntegerSumsetDoublingLinearFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : IntegerSumsetDoublingLinearFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/in/integer-sumset-doubling-linear-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Ordered Integer Doubling Sumset Linear Coefficient (|A + A| + 1 ≥ C · |A| for All Finite A ≠ ∅, C = 2) (`integer-sumset-doubling-linear-floor`):
    Exact sharp linear constant C = 2 in |A + A| + 1 >= C * |A|. -/
def IntegerSumsetDoublingLinearFloorBound (C : ℝ) : Prop :=
  ∀ A : Finset ℤ,
    A.Nonempty →
    C * (A.card : ℝ) ≤ ((((A.product A).image (fun p => p.1 + p.2)).card + 1 : ℕ) : ℝ)

private theorem ordered_sumset_lower (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ ((A.product B).image (fun p => p.1 + p.2)).card := by
  let a := A.min' hA
  let b := B.max' hB
  let F := B.image (fun x => a + x)
  let G := (A.erase a).image (fun x => x + b)
  have ha : a ∈ A := Finset.min'_mem _ _
  have hb : b ∈ B := Finset.max'_mem _ _
  have hF : F.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hG : G.card = A.card - 1 := (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).trans
    (Finset.card_erase_of_mem ha)
  have hdisj : Disjoint F G := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzF hzG
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hzF
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hzG
    have hyne : y ≠ a := (Finset.mem_erase.mp hy).1
    have hay : a < y := lt_of_le_of_ne (A.min'_le y (Finset.mem_erase.mp hy).2) hyne.symm
    have hxb : x ≤ b := B.le_max' x hx
    omega
  have hsub : F ∪ G ⊆ (A.product B).image (fun p => p.1 + p.2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(a, x), Finset.mk_mem_product ha hx, he⟩
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(x, b), Finset.mk_mem_product (Finset.mem_erase.mp hx).2 hb, he⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hF, hG] at hc
  have hA₀ := Finset.card_pos.mpr hA
  omega

theorem target_bound : IntegerSumsetDoublingLinearFloorBound (2) := by
  intro A hA
  have h := ordered_sumset_lower A A hA hA
  have hn : 2 * A.card ≤ ((A.product A).image (fun p => p.1 + p.2)).card + 1 := by omega
  exact_mod_cast hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
