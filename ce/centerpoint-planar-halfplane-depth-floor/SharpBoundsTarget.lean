import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CenterpointPlanarHalfplaneDepthFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CenterpointPlanarHalfplaneDepthFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ce/centerpoint-planar-halfplane-depth-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Rado Planar Centerpoint Theorem Guarantee (Every n Planar Points Have x* ∈ ℝ² With ≥ C · n Points in Every Closed Halfplane Through x*, C = 1/3) (`centerpoint-planar-halfplane-depth-floor`):
    Exact sharp Tukey halfplane depth fraction C = 1/3 of Rado's planar centerpoint theorem. -/
def CenterpointPlanarHalfplaneDepthFloorBound (C : ℝ) : Prop :=
  C ≤ (1 / 3 : ℝ) ∧
  ∀ (m : ℕ) (pts : Fin (3 * (m + 1)) → Fin 2 → ℝ),
    ∃ x_star : Fin 2 → ℝ,
      ∀ u₀ u₁ : ℝ,
        C * ((3 * (m + 1) : ℕ) : ℝ) ≤
          (((Finset.univ.filter (fun i : Fin (3 * (m + 1)) =>
            0 ≤ u₀ * (pts i 0 - x_star 0) + u₁ * (pts i 1 - x_star 1))).card : ℕ) : ℝ)

theorem target_bound : CenterpointPlanarHalfplaneDepthFloorBound (1/3) := by
  refine ⟨le_rfl, ?_⟩
  intro m pts
  classical
  let n := 3 * (m+1)
  let I := Fin n
  let E := Fin 2 → ℝ
  let S := ((Finset.univ : Finset I).powerset).filter (fun J => J.card ≤ m)
  let F (J : Finset I) : Set E := convexHull ℝ (pts '' {i | i ∉ J})
  have hn : Fintype.card I = n := Fintype.card_fin n
  have hi : ∀ T ⊆ S, T.card ≤ Module.finrank ℝ E + 1 → (⋂ J ∈ T, F J).Nonempty := by
    intro T hT hc
    have h3 : T.card ≤ 3 := by simpa only [E, Module.finrank_pi, Fintype.card_fin] using hc
    have hsum : (T.biUnion id).card ≤ T.card * m := by
      exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun J hJ => (Finset.mem_filter.mp (hT hJ)).2)
    have hlt : (T.biUnion id).card < (Finset.univ : Finset I).card := by
      rw [Finset.card_univ, hn]
      have := hsum.trans (Nat.mul_le_mul_right m h3)
      dsimp only [n]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨pts i, Set.mem_iInter₂.mpr ?_⟩
    intro J hJ
    apply subset_convexHull ℝ
    exact ⟨i, fun h => hi (Finset.mem_biUnion.mpr ⟨J, hJ, h⟩), rfl⟩
  obtain ⟨x, hx⟩ := Convex.helly_theorem' (s := S) (F := F) (fun _ _ => convex_convexHull ℝ _) hi
  refine ⟨x, ?_⟩
  intro u₀ u₁
  let K := (Finset.univ : Finset I).filter
    (fun i => 0 ≤ u₀ * (pts i 0 - x 0) + u₁ * (pts i 1 - x 1))
  change (1 / 3 : ℝ) * (n : ℝ) ≤ (K.card : ℝ)
  have hk : m+1 ≤ K.card := by
    by_contra! hsmall
    have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by omega⟩
    have hxK : x ∈ F K := Set.mem_iInter₂.mp hx K hKS
    let f (y : E) := u₀ * y 0 + u₁ * y 1
    have hlin : IsLinearMap ℝ f := by
      constructor
      · intro a b
        change u₀ * (a 0 + b 0) + u₁ * (a 1 + b 1) = _
        dsimp only [f]
        ring
      · intro c a
        change u₀ * (c * a 0) + u₁ * (c * a 1) = _
        dsimp only [f, smul_eq_mul]
        ring
    have hconv := convex_halfSpace_lt hlin (f x)
    have hsubset : pts '' {i | i ∉ K} ⊆ {y | f y < f x} := by
      rintro _ ⟨i, hi, rfl⟩
      have hbad : ¬ 0 ≤ u₀ * (pts i 0 - x 0) + u₁ * (pts i 1 - x 1) :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      change f (pts i) < f x
      dsimp only [f]
      rw [mul_sub, mul_sub] at hbad
      linarith
    exact (lt_irrefl (f x)) ((convexHull_min hsubset hconv) hxK)
  have hkr : ((m+1 : ℕ) : ℝ) ≤ K.card := by exact_mod_cast hk
  dsimp only [n]
  push_cast at hkr ⊢
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
