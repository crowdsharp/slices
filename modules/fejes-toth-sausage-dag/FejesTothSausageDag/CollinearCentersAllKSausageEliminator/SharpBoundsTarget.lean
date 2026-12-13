import FejesTothSausageDag.Specs
import Mathlib.Data.Fintype.Lattice
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FejesTothSausageDag.CollinearCentersAllKSausageEliminator

open Specs MeasureTheory

private theorem spaced_span (k : ℕ) (f : Fin (k + 2) → ℝ) (lo hi : Fin (k + 2))
    (hl : ∀ i, f lo ≤ f i) (hh : ∀ i, f i ≤ f hi)
    (hgap : ∀ i j, i ≠ j → 4 ≤ (f i - f j) ^ 2) :
    2 * ((k : ℝ) + 1) ≤ f hi - f lo := by
  by_contra! h
  let t (i : Fin (k + 2)) := (f i - f lo) / 2
  have ht i : 0 ≤ t i := div_nonneg (sub_nonneg.mpr (hl i)) (by norm_num)
  have hk (i : Fin (k + 2)) : ⌊t i⌋₊ < k + 1 := by
    apply (Nat.floor_lt (ht i)).mpr
    push_cast
    dsimp [t]
    linarith only [hh i, h]
  let g (i : Fin (k + 2)) : Fin (k + 1) := ⟨⌊t i⌋₊, hk i⟩
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hf : ⌊t i⌋₊ = ⌊t j⌋₊ := congrArg Fin.val hij
    have h1 := Nat.floor_le (ht i)
    have h2 := Nat.floor_le (ht j)
    have h3 := Nat.lt_floor_add_one (t i)
    have h4 := Nat.lt_floor_add_one (t j)
    rw [hf] at h1 h3
    have hsmall : (f i - f j) ^ 2 < (2 : ℝ) ^ 2 := by
      apply sq_lt_sq' <;> dsimp [t] at h1 h2 h3 h4 <;>
        linarith only [h1, h2, h3, h4]
    linarith only [hsmall, hgap i j hne]
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem collinear_all_k_5d_sausage_ok : CollinearCentersAllKSausageEliminatorSpec := by
  classical
  intro k c haxis hd tube sausage
  obtain ⟨lo, hlo⟩ := Finite.exists_min (fun i => c i 0)
  obtain ⟨hi, hhi⟩ := Finite.exists_max (fun i => c i 0)
  have hgap (i j : Fin (k + 2)) (hij : i ≠ j) : 4 ≤ (c i 0 - c j 0) ^ 2 := by
    have h := hd i j hij
    rw [Finset.sum_eq_single (0 : Fin 5)] at h
    · exact h
    · intro a _ ha
      rw [haxis i a ha, haxis j a ha]
      norm_num
    · simp
  have hspan := spaced_span k (fun i => c i 0) lo hi hlo hhi hgap
  let D := c hi 0 - c lo 0
  have hD : 0 < D := by dsimp [D]; linarith only [hspan, Nat.cast_nonneg (α := ℝ) k]
  have hsub : tube sausage ⊆ (fun x => x + c lo) ⁻¹' tube c := by
    intro x hx
    obtain ⟨w, hw, hwsum, hball⟩ := hx
    let u : ℝ := ∑ i, w i * (2 * (i.val : ℝ))
    have hu : 0 ≤ u := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
    have hule : u ≤ 2 * ((k : ℝ) + 1) := by
      calc
        u ≤ ∑ i : Fin (k + 2), w i * (2 * ((k : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw i)
          have hi : i.val ≤ k + 1 := by have := i.isLt; omega
          have hi' : (i.val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hi
          linarith only [hi']
        _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]
    let t := u / D
    have ht0 : 0 ≤ t := div_nonneg hu hD.le
    have ht1 : t ≤ 1 := (div_le_one hD).mpr (hule.trans hspan)
    have hmul : t * D = u := div_mul_cancel₀ _ hD.ne'
    let w' (i : Fin (k + 2)) : ℝ :=
      (if i = lo then 1 - t else 0) + (if i = hi then t else 0)
    change ∃ w₁ : Fin (k + 2) → ℝ, (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i) = 1 ∧
      (∑ a : Fin 5, (((x + c lo) a - ∑ i, w₁ i * c i a) ^ 2)) ≤ 1
    have hw' (i) : 0 ≤ w' i := by
      dsimp [w']
      exact add_nonneg (by split <;> linarith only [ht1]) (by split <;> linarith only [ht0])
    refine ⟨w', hw', ?_, ?_⟩
    · simp [w', Finset.sum_add_distrib]
    have hsumc (a : Fin 5) :
        (∑ i, w' i * c i a) = (1 - t) * c lo a + t * c hi a := by
      simp [w', add_mul, Finset.sum_add_distrib, ite_mul]
    have hres (a : Fin 5) : (x + c lo) a - (∑ i, w' i * c i a) =
        x a - ∑ i, w i * sausage i a := by
      rw [Pi.add_apply, hsumc]
      by_cases ha : a = 0
      · subst a
        change x 0 + c lo 0 - ((1 - t) * c lo 0 + t * c hi 0) = x 0 - u
        dsimp [D] at hmul
        linarith only [hmul]
      · simp [sausage, ha, haxis lo a ha, haxis hi a ha]
    simpa only [hres] using hball
  calc
    volume (tube sausage) ≤ volume ((fun x => x + c lo) ⁻¹' tube c) := measure_mono hsub
    _ = volume (tube c) := by rw [measure_preimage_add_right]

#print axioms collinear_all_k_5d_sausage_ok

end FejesTothSausageDag.CollinearCentersAllKSausageEliminator
