import Dim6MubThreeDag.Specs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace Dim6MubThreeDag.SevenMubsCeilingDim6Witness


theorem seven_mubs_ceiling_dim6_ok : Dim6MubThreeDag.Specs.SevenMubsCeilingDim6WitnessSpec := by
  classical
  rintro ⟨U, hU, hM⟩
  let P (b : Fin 8) (i : Fin 6) (p : Fin 6 × Fin 6) : ℂ :=
    star (U b i p.1) * U b i p.2
  let probe (b : Fin 8) (i : Fin 6) : ((Fin 6 × Fin 6) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z => ∑ p, star (P b i p) * z p
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring) }
  have overlap (b c : Fin 8) (i j : Fin 6) :
      probe b i (P c j) = ((‖∑ k : Fin 6, star (U b i k) * U c j k‖ ^ 2 : ℝ) : ℂ) := by
    set z := ∑ k : Fin 6, star (U b i k) * U c j k with hz
    change ∑ p, star (P b i p) * P c j p = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hz, map_sum,
      Finset.sum_mul, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, P, star_mul, star_star, ← Complex.star_def]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  have same (b : Fin 8) (i j : Fin 6) : probe b i (P b j) = if i = j then 1 else 0 := by
    rw [overlap]
    have h : (∑ k : Fin 6, star (U b i k) * U b j k) = (if i = j then 1 else 0) := hU b i j
    rw [h]
    split_ifs <;> simp
  have across (b c : Fin 8) (i j : Fin 6) (hne : b ≠ c) :
      probe b i (P c j) = (↑(1 / 6 : ℝ) : ℂ) := by
    rw [overlap]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hM b c i j hne)
  let Q (t : Fin 8 × Fin 5) := P t.1 t.2.castSucc - P t.1 (Fin.last 5)
  have hProbe (s t : Fin 8 × Fin 5) :
      probe s.1 s.2.castSucc (Q t) = if s = t then 1 else 0 := by
    change probe s.1 s.2.castSucc (P t.1 t.2.castSucc - P t.1 (Fin.last 5)) = _
    rw [map_sub]
    rcases s with ⟨b, i⟩
    rcases t with ⟨c, j⟩
    by_cases he : b = c
    · subst c
      rw [same, same]
      have hlast : i.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last i
      rw [ite_eq_right hlast, sub_zero]
      simp
    · rw [across _ _ _ _ he, across _ _ _ _ he]
      simp [he]
  have hInd : LinearIndependent ℂ Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro weights hsum t
    have hzero := congrArg (probe t.1 t.2.castSucc) hsum
    simp only [map_sum, map_smul, map_zero, hProbe, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hzero
    exact hzero
  have hc := LinearIndependent.fintype_card_le_finrank hInd
  norm_num [Fintype.card_prod, Module.finrank_pi] at hc

end Dim6MubThreeDag.SevenMubsCeilingDim6Witness
