import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SauerSpencerDegreeProductPackingBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SauerSpencerDegreeProductPackingBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/sauer-spencer-degree-product-packing-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Sauer–Spencer Graph Packing Degree-Product Coefficient (C · Δ(G₁) Δ(G₂) + Δ(G₁) + Δ(G₂) < n ⟹ Packing) (`sauer-spencer-degree-product-packing-coeff`):
    Smallest universal constant C ≥ 1 such that C · d₁ d₂ + d₁ + d₂ ≤ n (for d₁, d₂ ≥ 1) guarantees edge-disjoint packing of any n-vertex simple graphs G₁, G₂ with Δ(G₁) ≤ d₁ and Δ(G₂) ≤ d₂. -/
def SauerSpencerDegreeProductPackingBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n d1 d2 : ℕ), 1 ≤ d1 → 1 ≤ d2 →
    C * (d1 : ℝ) * (d2 : ℝ) + (d1 : ℝ) + (d2 : ℝ) ≤ (n : ℝ) →
    ∀ (G1 G2 : SimpleGraph (Fin n)) [DecidableRel G1.Adj] [DecidableRel G2.Adj],
      (∀ v : Fin n, G1.degree v ≤ d1) →
      (∀ v : Fin n, G2.degree v ≤ d2) →
      ∃ σ : Equiv.Perm (Fin n),
        ∀ u v : Fin n, G1.Adj u v → ¬ G2.Adj (σ u) (σ v)

private theorem two_step_neighbor_count {V : Type*} [DecidableEq V]
    (S : Finset V) (T : V → Finset V) (d : ℕ) (hT : ∀ v, (T v).card ≤ d) :
    (S.biUnion T).card ≤ S.card * d := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ S, d := Finset.sum_le_sum fun x _ => hT x
    _ = S.card * d := Finset.sum_const_nat fun _ _ => rfl

private theorem pack_by_swap (n d₁ d₂ : ℕ) (hn : 2 * (d₁*d₂) < n)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v, G.degree v ≤ d₁) (hH : ∀ v, H.degree v ≤ d₂) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v, G.Adj u v → ¬ H.Adj (σ u) (σ v) := by
  classical
  let conflicts (σ : Equiv.Perm (Fin n)) := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ H.Adj (σ p.1) (σ p.2))
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun σ => (conflicts σ).card)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  refine ⟨σ, ?_⟩
  by_contra! hbad
  obtain ⟨u,v,huv,hσuv⟩ := hbad
  let R (i : Fin n) := G.neighborFinset i
  let B (i : Fin n) := (H.neighborFinset (σ i)).map σ.symm.toEmbedding
  have hR (i j : Fin n) : j ∈ R i ↔ G.Adj i j := G.mem_neighborFinset i j
  have hB (i j : Fin n) : j ∈ B i ↔ H.Adj (σ i) (σ j) := by
    constructor
    · intro hj
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hj
      have ha' : a = σ j := by
        have h := congrArg σ he
        simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using h
      exact ha' ▸ (H.mem_neighborFinset (σ i) a).mp ha
    · intro hj
      exact Finset.mem_map.mpr ⟨σ j, (H.mem_neighborFinset (σ i) (σ j)).mpr hj, σ.symm_apply_apply j⟩
  have hBc (i) : (B i).card ≤ d₂ := by
    simp only [B, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact hH (σ i)
  let U := (R u).biUnion B
  let W := (B u).biUnion R
  have hUc : U.card ≤ d₁*d₂ :=
    (two_step_neighbor_count (R u) B d₂ hBc).trans (Nat.mul_le_mul_right _ (hG u))
  have hWc : W.card ≤ d₁*d₂ := by
    apply (two_step_neighbor_count (B u) R d₁ hG).trans
    simpa only [Nat.mul_comm d₂] using Nat.mul_le_mul_right d₁ (hBc u)
  have huU : u ∈ U := Finset.mem_biUnion.mpr ⟨v, (hR u v).mpr huv, (hB v u).mpr hσuv.symm⟩
  have huW : u ∈ W := Finset.mem_biUnion.mpr ⟨v, (hB u v).mpr hσuv, (hR v u).mpr huv.symm⟩
  let F := ((U.erase u) ∪ (W.erase u)) ∪ {u,v}
  have hFc : F.card ≤ 2 * (d₁*d₂) := by
    have h₁ := Finset.card_union_le (U.erase u ∪ W.erase u) ({u,v} : Finset (Fin n))
    have h₂ := Finset.card_union_le (U.erase u) (W.erase u)
    have h₃ := Finset.card_insert_le u ({v} : Finset (Fin n))
    rw [Finset.card_singleton] at h₃
    rw [Finset.card_erase_of_mem huU, Finset.card_erase_of_mem huW] at h₂
    have hpos := Finset.card_pos.mpr ⟨u, huU⟩
    change ((U.erase u ∪ W.erase u) ∪ {u,v}).card ≤ _
    omega
  have hproper : ¬ (Finset.univ : Finset (Fin n)) ⊆ F := by
    intro h
    have hc := Finset.card_le_card h
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨w, _, hw⟩ := Finset.not_subset.mp hproper
  have hwu : w ≠ u := fun he => hw (Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he))))
  have hwv : w ≠ v := fun he => hw (Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr
    (Or.inr (Finset.mem_singleton.mpr he)))))
  have hwU : w ∉ U := fun hi => hw (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_erase.mpr ⟨hwu, hi⟩)))))
  have hwW : w ∉ W := fun hi => hw (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_erase.mpr ⟨hwu, hi⟩)))))
  let τ := Equiv.swap u w
  let ρ := τ.trans σ
  have hswapU : ρ u = σ w := by simp only [ρ, τ, Equiv.trans_apply, Equiv.swap_apply_left]
  have hswapW : ρ w = σ u := by simp only [ρ, τ, Equiv.trans_apply, Equiv.swap_apply_right]
  have hfix (x : Fin n) (hxu : x ≠ u) (hxw : x ≠ w) : ρ x = σ x := by
    simp only [ρ, τ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxu hxw]
  have no_u (x : Fin n) (hxw : x ≠ w) (hr : G.Adj u x) : ¬ H.Adj (ρ u) (ρ x) := by
    intro hb
    rw [hswapU, hfix x hr.ne.symm hxw] at hb
    exact hwU (Finset.mem_biUnion.mpr ⟨x, (hR u x).mpr hr, (hB x w).mpr hb.symm⟩)
  have no_w (x : Fin n) (hxu : x ≠ u) (hr : G.Adj w x) : ¬ H.Adj (ρ w) (ρ x) := by
    intro hb
    rw [hswapW, hfix x hxu hr.ne.symm] at hb
    exact hwW (Finset.mem_biUnion.mpr ⟨x, (hB u x).mpr hb, (hR x w).mpr hr.symm⟩)
  have at_u (x : Fin n) (hr : G.Adj u x) (hb : H.Adj (ρ u) (ρ x)) : H.Adj (σ u) (σ x) := by
    by_cases he : x = w
    · subst x
      rw [hswapU, hswapW] at hb
      exact hb.symm
    · exact (no_u x he hr hb).elim
  have at_w (x : Fin n) (hr : G.Adj w x) (hb : H.Adj (ρ w) (ρ x)) : H.Adj (σ w) (σ x) := by
    by_cases he : x = u
    · subst x
      rw [hswapW, hswapU] at hb
      exact hb.symm
    · exact (no_w x he hr hb).elim
  have hsubset : conflicts ρ ⊆ conflicts σ := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩
    by_cases hau : a = u
    · subst a
      exact at_u b ha hb
    by_cases haw : a = w
    · subst a
      exact at_w b ha hb
    by_cases hbu : b = u
    · subst b
      exact (at_u a ha.symm hb.symm).symm
    by_cases hbw : b = w
    · subst b
      exact (at_w a ha.symm hb.symm).symm
    rwa [hfix a hau haw, hfix b hbu hbw] at hb
  have hvold : (u,v) ∈ conflicts σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hσuv⟩
  have hvnew : (u,v) ∉ conflicts ρ := fun h => no_u v hwv.symm huv (Finset.mem_filter.mp h).2.2
  have hstrict : conflicts ρ ⊂ conflicts σ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun he => hvnew (he.symm ▸ hvold)⟩
  exact (Finset.card_lt_card hstrict).not_ge (hmin ρ (Finset.mem_univ _))

theorem target_bound : SauerSpencerDegreeProductPackingBound (2) := by
  refine ⟨by norm_num, ?_⟩
  intro n d₁ d₂ hd₁ hd₂ hn G H _ _ hG hH
  have hn' : 2 * d₁ * d₂ + d₁ + d₂ ≤ n := by exact_mod_cast hn
  apply pack_by_swap n d₁ d₂ _ G H hG hH
  rw [← Nat.mul_assoc]
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
