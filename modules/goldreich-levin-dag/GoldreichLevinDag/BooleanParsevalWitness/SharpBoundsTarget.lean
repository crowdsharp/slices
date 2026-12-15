import GoldreichLevinDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldreichLevinDag.BooleanParsevalWitness
open GoldreichLevinDag.Specs

private def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !x j else x j

private theorem involutive_flip {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem sign_flip {n : ℕ} (i : Fin n) (x r : Fin n → Bool) :
    walshSign (flip i x) r = if r i then -walshSign x r else walshSign x r := by
  let S := Finset.univ.filter (fun j : Fin n => x j && r j)
  let T := Finset.univ.filter (fun j : Fin n => flip i x j && r j)
  have hor : S.erase i = T.erase i := by
    ext j
    by_cases h : j = i <;> simp [S, T, flip, h]
  have hS : i ∈ S ↔ (x i && r i) = true := by simp [S]
  have hT : i ∈ T ↔ (!x i && r i) = true := by simp [T, flip]
  cases hri : r i with
  | false =>
    have hnS : i ∉ S := by simp [hS, hri]
    have hnT : i ∉ T := by simp [hT, hri]
    rw [Finset.erase_eq_of_notMem hnS, Finset.erase_eq_of_notMem hnT] at hor
    simp only [hri, Bool.false_eq_true, ite_false]
    change (if T.card % 2 = 1 then (-1 : ℝ) else 1) = (if S.card % 2 = 1 then -1 else 1)
    rw [hor]
  | true =>
    have hcards : S.card = T.card + 1 ∨ T.card = S.card + 1 := by
      cases hxi : x i with
      | false =>
        have hnS : i ∉ S := by simp [hS, hxi, hri]
        have hmT : i ∈ T := by simp [hT, hxi, hri]
        rw [Finset.erase_eq_of_notMem hnS] at hor
        exact Or.inr ((congrArg (fun A : Finset (Fin n) => A.card + 1) hor).trans
          (Finset.card_erase_add_one hmT)).symm
      | true =>
        have hmS : i ∈ S := by simp [hS, hxi, hri]
        have hnT : i ∉ T := by simp [hT, hxi, hri]
        rw [Finset.erase_eq_of_notMem hnT] at hor
        exact Or.inl ((congrArg (fun A : Finset (Fin n) => A.card + 1) hor).symm.trans
          (Finset.card_erase_add_one hmS)).symm
    simp only [hri, ite_true]
    change (if T.card % 2 = 1 then (-1 : ℝ) else 1) = -(if S.card % 2 = 1 then -1 else 1)
    by_cases h : S.card % 2 = 1
    · have ht : T.card % 2 ≠ 1 := by rcases hcards with h' | h' <;> omega
      simp [h, ht]
    · have ht : T.card % 2 = 1 := by rcases hcards with h' | h' <;> omega
      simp [h, ht]

private theorem orthogonal (n : ℕ) (r s : Fin n → Bool) :
    (∑ x : Fin n → Bool, walshSign x r * walshSign x s) =
      if r = s then (2 ^ n : ℝ) else 0 := by
  by_cases h : r = s
  · subst s
    rw [if_pos rfl]
    have hsign (x : Fin n → Bool) : walshSign x r * walshSign x r = 1 := by
      unfold walshSign
      split <;> simp
    simp [hsign]
  · rw [if_neg h]
    have hdiff : ∃ i, r i ≠ s i := by
      apply Classical.byContradiction
      intro hn
      exact h (funext (fun i => Classical.byContradiction (fun hi => hn ⟨i, hi⟩)))
    obtain ⟨i, hi⟩ := hdiff
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨flip i, flip i, involutive_flip i, involutive_flip i⟩
    let f := fun x : Fin n → Bool => walshSign x r * walshSign x s
    have hflip (x : Fin n → Bool) : f (e x) = -f x := by
      change walshSign (flip i x) r * walshSign (flip i x) s = -(walshSign x r * walshSign x s)
      rw [sign_flip, sign_flip]
      cases hr : r i <;> cases hs : s i <;> simp_all
    have hs : (∑ x, f x) = ∑ x, -f x :=
      Fintype.sum_equiv e f (fun x => -f x) (fun x => by rw [hflip, neg_neg])
    rw [Finset.sum_neg_distrib] at hs
    exact (show (∑ x, f x) = 0 by linarith only [hs])

theorem boolean_parseval_ok : BooleanParsevalWitnessSpec := by
  intro n g
  let C : ℝ := 1 / (2 ^ n : ℝ)
  let prod := fun (x r s : Fin n → Bool) => (g r * g s) * (walshSign x r * walshSign x s)
  have expand (x : Fin n → Bool) :
      (walshCoeff g x) ^ 2 = C ^ 2 * ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, prod x r s := by
    change (C * ∑ r : Fin n → Bool, g r * walshSign x r) ^ 2 = _
    rw [mul_pow]
    congr 1
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    dsimp [prod]
    ring
  have reorder :
      (∑ x : Fin n → Bool, ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, prod x r s) =
      ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, ∑ x : Fin n → Bool, prod x r s := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  have evaluate (r s : Fin n → Bool) :
      (∑ x : Fin n → Bool, prod x r s) = if r = s then g r ^ 2 * (2 ^ n : ℝ) else 0 := by
    dsimp [prod]
    rw [← Finset.mul_sum, orthogonal]
    by_cases h : r = s
    · subst s
      simp [pow_two]
    · simp [h]
  simp_rw [expand]
  rw [← Finset.mul_sum, reorder]
  simp_rw [evaluate]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul]
  dsimp [C]
  have h : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp
#print axioms boolean_parseval_ok
end GoldreichLevinDag.BooleanParsevalWitness
