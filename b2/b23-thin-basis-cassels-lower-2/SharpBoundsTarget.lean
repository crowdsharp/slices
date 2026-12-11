/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ThinBasisCasselsLower2Bound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ThinBasisCasselsLower2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b23-thin-basis-cassels-lower-2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: if `A ⊆ {0,…,N}` satisfies `A + A ⊇ {0,…,N}`, then
    `|A| ≥ c * √N` (elementary Rohrbach bound: `c = √2` asymptotically, `|A|*(|A|+1)/2 ≥ N+1`). -/
def B23ThinBasisCasselsLower2Bound (c : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 1 ≤ N →
    (∀ n ≤ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    c * Real.sqrt (N : ℝ) ≤ (A.card : ℝ)

theorem target_bound : B23ThinBasisCasselsLower2Bound (1414213562373095/1000000000000000) := by
  intro N A hN hA
  let E := A.filter (fun a => a % 2 = 0)
  let O := A.filter (fun a => a % 2 = 1)
  have hDisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a he ho
    exact Nat.zero_ne_one ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp ho).2)
  have hUnion : E ∪ O = A := by
    ext a
    simp only [E,O,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro ha
      by_cases h : a % 2 = 0
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,by omega⟩
  have hcard : E.card + O.card = A.card := by
    rw [← Finset.card_union_of_disjoint hDisj,hUnion]
  let r := (N+1)/2
  let oddImage := (Finset.range r).image (fun i => 2*i+1)
  have hsubset : oddImage ⊆ (E ×ˢ O).image (fun p => p.1 + p.2) := by
    intro x hx
    obtain ⟨i,hik,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hik
    obtain ⟨a,ha,b,hb,hab⟩ := hA (2*i+1) (by omega)
    by_cases he : a % 2 = 0
    · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,he⟩,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩,hab⟩
    · exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hb,by omega⟩,Finset.mem_filter.mpr ⟨ha,by omega⟩⟩,by omega⟩
  have hl : oddImage.card = r := by
    unfold oddImage
    rw [Finset.card_image_of_injective _ (by intro a b h; change 2*a+1 = 2*b+1 at h; omega),Finset.card_range]
  have hle := (Finset.card_le_card hsubset).trans Finset.card_image_le
  rw [hl,Finset.card_product] at hle
  have hNat : N ≤ 2*(E.card * O.card) := by omega
  have hR : (N:ℝ) ≤ 2*((E.card:ℝ)*(O.card:ℝ)) := by exact_mod_cast hNat
  have hC : (E.card:ℝ)+(O.card:ℝ) = (A.card:ℝ) := by exact_mod_cast hcard
  have hs : 2*(N:ℝ) ≤ (A.card:ℝ)^2 := by
    rw [← hC]
    nlinarith only [hR,sq_nonneg ((E.card:ℝ)-(O.card:ℝ))]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ))]
  have hq : (1414213562373095/1000000000000000:ℝ)^2 ≤ 2 := by norm_num
  exact (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (N:ℝ))).trans hs

#print axioms target_bound

end SharpBounds
