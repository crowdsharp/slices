import AlonJaegerTarsiDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace AlonJaegerTarsiDag.LargeFieldHyperplaneCountingEliminator

open scoped BigOperators

private theorem row_bad_card {p n : ℕ} [Fact (Nat.Prime p)]
    (row : Fin (n + 1) → ZMod p) {pivot : Fin (n + 1)} (h : row pivot ≠ 0) :
    (Finset.univ.filter (fun x : Fin (n + 1) → (ZMod p)ˣ =>
      (∑ j, row j * (x j : ZMod p)) = 0)).card ≤
      Fintype.card (Fin n → (ZMod p)ˣ) := by
  let del (x : Fin (n + 1) → (ZMod p)ˣ) (j : Fin n) : (ZMod p)ˣ := x (pivot.succAbove j)
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn del (fun _ _ => Finset.mem_univ _) ?_
  intro x hx y hy hxy
  have hx0 := (Finset.mem_filter.mp hx).2
  have hy0 := (Finset.mem_filter.mp hy).2
  rw [Fin.sum_univ_succAbove _ pivot] at hx0 hy0
  have he (j : Fin n) : x (pivot.succAbove j) = y (pivot.succAbove j) := congrFun hxy j
  simp_rw [he] at hx0
  have hs : row pivot * (x pivot : ZMod p) = row pivot * (y pivot : ZMod p) :=
    add_right_cancel (hx0.trans hy0.symm)
  have hp : x pivot = y pivot := Units.ext (mul_left_cancel₀ h hs)
  funext j
  by_cases hj : j = pivot
  · simpa only [hj] using hp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact he k
theorem large_field_ajt_ok : AlonJaegerTarsiDag.Specs.LargeFieldHyperplaneCountingEliminatorSpec := by
  intro p n _ M hp hn hdim hdet
  have row_nonzero (i : Fin n) : ∃ j, M i j ≠ 0 := by
    by_contra! h
    exact hdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i h)
  cases n with
  | zero => omega
  | succ n =>
    let T := Fin (n + 1) → (ZMod p)ˣ
    let bad (i : Fin (n + 1)) : Finset T :=
      Finset.univ.filter fun x => (∑ j, M i j * (x j : ZMod p)) = 0
    have sizeT : (Finset.univ : Finset T).card = (p - 1) ^ (n + 1) := by
      simp [T, Fintype.card_pi, Nat.totient_prime (Fact.out : Nat.Prime p)]
    have hBad (i : Fin (n + 1)) : (bad i).card ≤ (p - 1) ^ n := by
      obtain ⟨k, hk⟩ := row_nonzero i
      have hdel := row_bad_card (fun j => M i j) hk
      simpa [Fintype.card_pi, Nat.totient_prime (Fact.out : Nat.Prime p), bad] using hdel
    let allBad := (Finset.univ : Finset (Fin (n + 1))).biUnion bad
    have hsmall : allBad.card ≤ (n + 1) * (p - 1) ^ n := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        (∑ i : Fin (n + 1), (bad i).card) ≤ ∑ _i : Fin (n + 1), (p - 1) ^ n :=
          Finset.sum_le_sum (fun i _ => hBad i)
        _ = (n + 1) * (p - 1) ^ n := by simp
    have hlt : allBad.card < (Finset.univ : Finset T).card := by
      rw [sizeT, pow_succ, mul_comm ((p - 1) ^ n)]
      exact hsmall.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega)
        (pow_pos (by omega) _))
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun j => (x j : ZMod p), fun j => (x j).ne_zero, ?_⟩
    intro i h
    apply hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

end AlonJaegerTarsiDag.LargeFieldHyperplaneCountingEliminator
