import GilbertVarshamovDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset

open scoped Classical

namespace GilbertVarshamovDag.QaryHammingBallCardinalityWitness


theorem qary_hamming_ball_card_ok : GilbertVarshamovDag.Specs.QaryHammingBallCardinalityWitnessSpec := by
  classical
  intro q n d x _ _ _ _
  let diff (y : Fin n → Fin q) := Finset.univ.filter (fun i => x i ≠ y i)
  have hcount (S : Finset (Fin n)) :
      (Finset.univ.filter (fun y : Fin n → Fin q => diff y = S)).card = (q-1)^S.card := by
    let allowed (i : Fin n) : Finset (Fin q) :=
      if i ∈ S then Finset.univ.erase (x i) else {x i}
    have he : Finset.univ.filter (fun y : Fin n → Fin q => diff y = S) =
        Fintype.piFinset allowed := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        by_cases hi : i ∈ S
        · have hd : i ∈ diff y := h.symm ▸ hi
          have hn := (Finset.mem_filter.mp hd).2
          simp [allowed,hi,hn.symm]
        · have hy : x i = y i := by
            by_contra hn
            exact hi (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
          simp [allowed,hi,hy]
      · intro h
        ext i
        by_cases hi : i ∈ S
        · have hn : y i ≠ x i := by simpa [allowed,hi] using h i
          simp [diff,hi,hn.symm]
        · have hy : y i = x i := by simpa [allowed,hi] using h i
          simp [diff,hi,hy]
    have hc (i : Fin n) : (allowed i).card = if i ∈ S then q-1 else 1 := by
      by_cases hi : i ∈ S
      · simp [allowed,hi,Finset.card_erase_of_mem (Finset.mem_univ (x i))]
      · simp [allowed,hi]
    have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [he, Fintype.card_piFinset]
    simp only [hc, ← Finset.prod_filter, hfilter, Finset.prod_const]
  let small := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card < d)
  change (Finset.univ.filter (fun y : Fin n → Fin q => (diff y).card < d)).card = _
  calc
    _ = ∑ S ∈ small, (Finset.univ.filter (fun y : Fin n → Fin q => diff y = S)).card := by
      symm
      simpa [small] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ small diff
    _ = ∑ S ∈ small, (q-1)^S.card := Finset.sum_congr rfl (fun S _ => hcount S)
    _ = ∑ r ∈ Finset.range d, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
        (q-1)^r := by
      symm
      simpa only [small, Finset.mem_range] using
        Finset.sum_fiberwise_eq_sum_filter' (Finset.univ : Finset (Finset (Fin n)))
          (Finset.range d) Finset.card (fun r => (q-1)^r)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have he : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = r)) =
          (Finset.univ : Finset (Fin n)).powersetCard r := by
        ext S
        simp [Finset.mem_powersetCard]
      rw [he,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

end GilbertVarshamovDag.QaryHammingBallCardinalityWitness
