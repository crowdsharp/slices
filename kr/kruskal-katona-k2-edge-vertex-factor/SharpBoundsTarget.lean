/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KruskalKatonaK2EdgeVertexFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KruskalKatonaK2EdgeVertexFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kr/kruskal-katona-k2-edge-vertex-factor/ (exclude .lake/) -/

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2-Uniform Edge-to-Vertex Shadow Quadratic Factor (|E| ≤ C · |∂E|² for All Simple Graphs, C = 1/2) (`kruskal-katona-k2-edge-vertex-factor`):
    Exact sharp asymptotic shadow factor C = 1/2 in |E| <= C * |partial E|^2. -/
def KruskalKatonaK2EdgeVertexFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
    (∀ e ∈ E, e.card = 2) →
    let shadow := (Finset.univ.powersetCard 1).filter (fun v => ∃ e ∈ E, v ⊆ e)
    (E.card : ℝ) ≤ C * ((shadow.card : ℝ) ^ 2)

private theorem vertex_shadow (n : ℕ) (E : Finset (Finset (Fin n)))
    (he : ∀ e ∈ E, e.card = 2) :
    E.card ≤ (((Finset.univ.powersetCard 1).filter
      (fun v => ∃ e ∈ E, v ⊆ e)).card).choose 2 := by
  let V := E.biUnion id
  let S := (Finset.univ.powersetCard 1).filter (fun v => ∃ e ∈ E, v ⊆ e)
  have hf : S = V.image (fun x => {x}) := by
    ext w
    constructor
    · intro hw
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.1 hw
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 h₁).2
      obtain ⟨e,he,hsub⟩ := h₂
      exact Finset.mem_image.2 ⟨x, Finset.mem_biUnion.2 ⟨e,he,hsub (by simp)⟩, rfl⟩
    · intro hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simp⟩,
        e,he,Finset.singleton_subset_iff.2 hxe⟩
  have hc : S.card = V.card := by
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.1 h)]
  have hs : E ⊆ V.powersetCard 2 := by
    intro e hm
    exact Finset.mem_powersetCard.2 ⟨fun v hv => Finset.mem_biUnion.2 ⟨e,hm,hv⟩, he e hm⟩
  change E.card ≤ S.card.choose 2
  rw [hc, ← Finset.card_powersetCard]
  exact Finset.card_le_card hs

theorem target_bound : KruskalKatonaK2EdgeVertexFactorBound (1/2) := by
  intro n F hF
  let S := (Finset.univ.powersetCard 1).filter (fun v => ∃ e ∈ F, v ⊆ e)
  change (F.card : ℝ) ≤ (1/2) * (S.card : ℝ)^2
  have hC : (F.card : ℝ) ≤ (S.card.choose 2 : ℝ) := by exact_mod_cast vertex_shadow n F hF
  have hS : (S.card.choose 2 : ℝ) ≤ (S.card : ℝ)^2 / 2 := by
    by_cases hs : S.card = 0
    · simp [hs]
    · exact (Nat.choose_lt_pow_div (α := ℝ) hs (by decide : 2 ≤ 2)).le
  linarith

#print axioms target_bound

end SharpBounds
