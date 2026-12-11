import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Carathéodory's Theorem in `ℝ^2`:
    any convex combination of `n` points in `ℝ^2` is a convex combination of at most `C` of them (exact `3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin 2 → ℝ) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i : Fin n, w i) = 1 →
    ∃ (S : Finset (Fin n)) (v : Fin n → ℝ),
      (S.card : ℝ) ≤ C ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, i ∉ S → v i = 0) ∧
      (∑ i ∈ S, v i) = 1 ∧
      ∀ k : Fin 2, (∑ i ∈ S, v i * P i k) = ∑ i : Fin n, w i * P i k

end SharpBounds

namespace SharpBounds

private theorem small_support {d n : ℕ} (P : Fin n → Fin d → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i : Fin n, w i = 1) :
    ∃ (S : Finset (Fin n)) (v : Fin n → ℝ), S.card ≤ d+1 ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, i ∉ S → v i = 0) ∧ (∑ i ∈ S, v i) = 1 ∧
      ∀ k : Fin d, (∑ i ∈ S, v i * P i k) = ∑ i : Fin n, w i * P i k := by
  classical
  have hx : (∑ i : Fin n, w i • P i) ∈ convexHull ℝ (Set.range P) :=
    (convex_convexHull ℝ (Set.range P)).sum_mem (fun i _ => hw i) hw₁
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨ι,hι,z,a,hz,haz,ha,ha₁,hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype ι := hι
  have hidx (j : ι) : ∃ i : Fin n, P i = z j := hz (Set.mem_range_self j)
  choose pick hpick using hidx
  let emb : ι ↪ Fin n := ⟨pick,fun i j h => haz.injective (by rw [← hpick i,← hpick j,h])⟩
  let S := (Finset.univ : Finset ι).map emb
  let v (i : Fin n) : ℝ := ∑ j : ι, if emb j = i then a j else 0
  have hv (j : ι) : v (emb j) = a j := by simp [v,emb.injective.eq_iff]
  have hsSpace := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  rw [Module.finrank_fin_fun] at hsSpace
  have hc : Fintype.card ι ≤ d+1 := haz.card_le_finrank_succ.trans (by omega)
  refine ⟨S,v,by simpa [S] using hc,?_,?_,?_,?_⟩
  · intro i
    exact Finset.sum_nonneg (fun j _ => by split <;> first | exact (ha j).le | exact le_rfl)
  · intro i hi
    unfold v
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (fun he => hi (Finset.mem_map.mpr ⟨j,hj,he⟩))]
  · simpa only [S,Finset.sum_map,Function.Embedding.coeFn_mk,hv] using ha₁
  · intro k
    rw [show S = Finset.univ.map emb from rfl,Finset.sum_map]
    simp only [hv, show ∀ j, P (emb j) = z j from hpick]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hcomb k

theorem target_bound : target_pred (3) := by
  intro n P w hw hw₁
  obtain ⟨S,v,hc,hn,hz,hs,hk⟩ := small_support P w hw hw₁
  exact ⟨S,v,by exact_mod_cast hc,hn,hz,hs,hk⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
