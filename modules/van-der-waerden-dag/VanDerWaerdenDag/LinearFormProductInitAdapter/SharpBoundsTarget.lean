import VanDerWaerdenDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.EquivFin

open VanDerWaerdenDag.Specs

namespace VanDerWaerdenDag.LinearFormProductInitAdapter

private def multiplicities {n : ℕ} (f : Fin n → Fin n) : Fin n → ℕ :=
  fun j => (Finset.univ.filter (fun i => f i = j)).card

private noncomputable def coefficients {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin n → Fin n → R) (α : Fin n → ℕ) : R :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => multiplicities f = α),
    ∏ i, M i (f i)

private theorem multiplicities_mem {n : ℕ} (f : Fin n → Fin n) :
    multiplicities f ∈ monomialSlice n n := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_range.mpr
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => f i = j)
    simpa [multiplicities, Nat.lt_succ_iff] using h
  · have h := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [multiplicities] using h.symm

private theorem eval_coefficients {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin n → Fin n → R) (x : Fin n → R) :
    (∑ α ∈ monomialSlice n n, coefficients M α * (∏ j, x j ^ α j)) =
      ∏ i, ∑ j, M i j * x j := by
  classical
  let term (f : Fin n → Fin n) : R := ∏ i, M i (f i) * x (f i)
  rw [Fintype.prod_sum]
  change _ = ∑ f, term f
  rw [← Finset.sum_fiberwise_of_maps_to (fun f _ => multiplicities_mem f) term]
  apply Finset.sum_congr rfl
  intro α _
  rw [coefficients, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  have heq := (Finset.mem_filter.mp hf).2
  unfold term
  rw [Finset.prod_mul_distrib, ← heq]
  congr 1
  have h := Finset.prod_fiberwise_of_maps_to' (g := f)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) x
  simpa only [multiplicities, Finset.prod_const] using h

private theorem coefficients_permanent {n : ℕ} (M : Fin n → Fin n → ℝ) :
    coefficients M (fun _ => 1) = ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i) := by
  classical
  symm
  unfold coefficients
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext j
    have hset : Finset.univ.filter (fun i => σ i = j) = {σ.symm j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => σ.injective (h.trans (σ.apply_symm_apply j).symm),
        fun h => by rw [h, σ.apply_symm_apply]⟩
    simp [multiplicities, hset]
  · intro σ _ τ _ heq
    exact Equiv.ext (congrFun heq)
  · intro f hf
    have hmul := (Finset.mem_filter.mp hf).2
    have hsurj : Function.Surjective f := by
      intro j
      have hcard := congrFun hmul j
      change (Finset.univ.filter (fun i => f i = j)).card = 1 at hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun i => f i = j)).card)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    let σ := Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
    exact ⟨σ, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

theorem linear_form_product_init_ok : LinearFormProductInitAdapterSpec := by
  classical
  intro n M _ ⟨hnonneg, hRow, hCol⟩
  refine ⟨coefficients M, ⟨?_, ?_⟩, ?_, coefficients_permanent M⟩
  · intro α _
    exact Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hnonneg _ _))
  · intro z hz
    have hcast (α : Fin n → ℕ) :
        ((coefficients M α : ℝ) : ℂ) = coefficients (fun i j => (M i j : ℂ)) α := by
      simp [coefficients]
    unfold evalHomogC
    simp_rw [hcast]
    rw [eval_coefficients]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have him : (∑ j, (M i j : ℂ) * z j).im = ∑ j, M i j * (z j).im := by
      calc
        _ = ∑ j, ((M i j : ℂ) * z j).im := map_sum Complex.imCLM _ _
        _ = _ := by simp [Complex.mul_im]
    have hsome : ∃ j, 0 < M i j := by
      by_contra! h
      have hz' : ∀ j, M i j = 0 := fun j => le_antisymm (h j) (hnonneg i j)
      have h1 := hRow i
      simp [hz'] at h1
    obtain ⟨j, hj⟩ := hsome
    have hpos : 0 < (∑ j, (M i j : ℂ) * z j).im := by
      rw [him]
      exact (mul_pos hj (hz j)).trans_le
        (Finset.single_le_sum (fun l _ => mul_nonneg (hnonneg i l) (hz l).le)
          (Finset.mem_univ j))
    intro hzero
    rw [hzero, Complex.zero_im] at hpos
    exact lt_irrefl _ hpos
  · intro x hx
    unfold evalHomogR
    rw [eval_coefficients]
    have hWeighted (i : Fin n) :
        (∏ j, x j ^ M i j) ≤ ∑ j, M i j * x j :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (M i) x
        (fun j _ => hnonneg i j) (hRow i) (fun j _ => (hx j).le)
    calc
      (∏ j, x j) = ∏ i, ∏ j, x j ^ M i j := by
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro j _
        rw [← Real.rpow_sum_of_nonneg (hx j).le (fun i _ => hnonneg i j), hCol j,
          Real.rpow_one]
      _ ≤ _ := Finset.prod_le_prod₀
        (fun i _ => Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hx j).le _))
        (fun i _ => hWeighted i)

#print axioms linear_form_product_init_ok

end VanDerWaerdenDag.LinearFormProductInitAdapter
