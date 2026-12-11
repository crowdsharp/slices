import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Centrally Symmetric Convex Body All-Dimension Covering Base (N_cov(K) ≤ C^d) (`hadwiger-symmetric-covering-base`):
    Uniform exponential base C in N_cov(K) ≤ C^d for centrally symmetric convex bodies across all d ≥ 1. -/
def HadwigerSymmetricCoveringBaseBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)),
    1 ≤ d → IsCompact K → Convex ℝ K → (0 : Fin d → ℝ) ∈ interior K →
    (∀ x ∈ K, (-x) ∈ K) →
    ∃ (M : ℕ) (t : Fin M → Fin d → ℝ),
      (M : ℝ) ≤ (C ^ d) ∧
      ∀ x ∈ K, ∃ i : Fin M, (fun j : Fin d => x j - t i j) ∈ interior K

end SharpBounds

namespace SharpBounds

open Set MeasureTheory
open scoped Pointwise
theorem target_bound : HadwigerSymmetricCoveringBaseBound (3) := by
  classical
  intro d K hd hcompact hc hzero hsym
  let E := Fin d → ℝ
  let U := interior K
  let cell (c : E) : Set E := ((2 : ℝ) • c) +ᵥ U
  have cellOpen (c : E) : IsOpen (cell c) := isOpenMap_add_left _ _ isOpen_interior
  have cellVol (c : E) : volume (cell c) = volume U := measure_vadd _ _ _
  have contain (c : E) (hcK : c ∈ K) : cell c ⊆ (3 : ℝ) • U := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(2/3 : ℝ) • c + (1/3 : ℝ) • u,hc.combo_self_interior_mem_interior hcK hu (by norm_num) (by norm_num) (by norm_num),?_⟩
    ext j
    change 3 * (2/3*c j + 1/3*u j) = 2*c j + u j
    ring
  have overlap (x y : E) (hn : x-y ∉ U) : Disjoint (cell x) (cell y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    apply hn
    have hneg : -u ∈ K := hsym _ (interior_subset hu)
    have hv' := hc.combo_self_interior_mem_interior hneg hv (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hv' using 1
    ext j
    have hej := congrFun he j
    change 2 * y j + v j = 2 * x j + u j at hej
    change x j - y j = 1/2 * -u j + 1/2 * v j
    linarith
  let packed (S : Finset E) := (∀ x ∈ S, x ∈ K) ∧ (S : Set E).PairwiseDisjoint cell
  have bound (S : Finset E) (hp : packed S) : S.card ≤ 3 ^ d := by
    have hm : volume (⋃ c ∈ S, cell c) ≤ volume ((3 : ℝ) • U) := measure_mono (by
      simp only [iUnion_subset_iff]
      exact fun c h => contain c (hp.1 c h))
    rw [measure_biUnion_finset hp.2 (fun c _ => (cellOpen c).measurableSet),Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 3)] at hm
    simp only [cellVol,Finset.sum_const,nsmul_eq_mul,Module.finrank_fin_fun] at hm
    have huPos : 0 < volume U := isOpen_interior.measure_pos volume ⟨0,hzero⟩
    have huFin : volume U ≠ ⊤ := (lt_of_le_of_lt (measure_mono interior_subset) hcompact.measure_lt_top).ne
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top huFin) hm
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ (3:ℝ)^d)] at hr
    have hh := le_of_mul_le_mul_right hr (ENNReal.toReal_pos huPos.ne' huFin)
    exact_mod_cast hh
  let sizes := (Finset.range (3 ^ d + 1)).filter (fun n => ∃ S : Finset E, S.card = n ∧ packed S)
  have memSizes (S : Finset E) (hs : packed S) : S.card ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound S hs)),S,rfl,hs⟩
  have he : packed ∅ := ⟨by simp,by simp⟩
  obtain ⟨n,hn,hmax⟩ := sizes.exists_max_image id ⟨_,memSizes ∅ he⟩
  obtain ⟨S,hcard,hS⟩ := (Finset.mem_filter.mp hn).2
  let e : Fin S.card ≃ ↥S := (S.equivFin).symm
  refine ⟨S.card,fun i => (e i).val,by exact_mod_cast bound S hS,?_⟩
  intro x hx
  by_contra! miss
  have missing (y : E) (hy : y ∈ S) : x-y ∉ U := by
    change (fun j => x j - y j) ∉ interior K
    simpa only [Equiv.apply_symm_apply] using miss (e.symm ⟨y,hy⟩)
  have hxS : x ∉ S := fun h => missing x h (by simpa using hzero)
  have ins : packed (insert x S) := by
    refine ⟨fun y hy => ?_,?_⟩
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hS.1 y hy
    · change ((↑(insert x S) : Set E).Pairwise _) 
      rw [Finset.coe_insert,Set.pairwise_insert]
      exact ⟨hS.2,fun y hy _ => ⟨overlap x y (missing y hy),(overlap x y (missing y hy)).symm⟩⟩
  have hc' := hmax _ (memSizes _ ins)
  simp [id,Finset.card_insert_of_notMem hxS,← hcard] at hc'

end SharpBounds

#print axioms SharpBounds.target_bound
