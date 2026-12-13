import BooleanFourierPoincareDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace BooleanFourierPoincareDag.TotalInfluenceFourierSpectrumWitness

-- Walsh orthogonality and Parseval are adapted from CrowdSharp record #2966.
private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

private theorem walshOrthogonal {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) = if y = x then (2 : ℝ) ^ n else 0 := by
  classical
  let p (i : Fin n) := bitSign (x i) * bitSign (y i)
  have hF (S : Finset (Fin n)) : walsh S x * walsh S y = ∏ i ∈ S, p i := by
    simp only [walsh, p, Finset.prod_mul_distrib]
  have hprod : (∑ S : Finset (Fin n), ∏ i ∈ S, p i) = ∏ i, (p i + 1) := by
    simpa only [Finset.powerset_univ] using (Finset.prod_add_one (f := p) Finset.univ).symm
  have hbit (a b : Bool) : bitSign a * bitSign b + 1 = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [bitSign]
  simp only [hF, hprod]
  split_ifs with hxy
  · subst y
    simp only [p, hbit, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext fun i => (h i).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [p, hbit, ite_eq_right hi])

private theorem walshParseval (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (((1 : ℝ) / (2 : ℝ) ^ n) *
      ∑ x : (Fin n → Bool), f x * walsh S x) ^ 2) =
      ((1 : ℝ) / (2 : ℝ) ^ n) * ∑ x : (Fin n → Bool), f x ^ 2 := by
  classical
  let c : ℝ := 2 ^ n
  let F (S : Finset (Fin n)) := ∑ x : (Fin n → Bool), f x * walsh S x
  have hraw : (∑ S : Finset (Fin n), F S ^ 2) = c * ∑ x : (Fin n → Bool), f x ^ 2 := calc
    _ = ∑ S : Finset (Fin n), ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool),
        (f x * f y) * (walsh S x * walsh S y) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pow_two]
      simp only [F, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), ∑ S : Finset (Fin n),
        (f x * f y) * (walsh S x * walsh S y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), if y = x then c * f x ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, walshOrthogonal]
      by_cases h : y = x
      · subst y
        simp only [ite_true, c]
        ring
      · simp only [ite_eq_right h, mul_zero]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  change (∑ S : Finset (Fin n), ((1 / c) * F S) ^ 2) = (1 / c) * _
  simp only [mul_pow, ← Finset.mul_sum, hraw]
  have hc : c ≠ 0 := by dsimp [c]; positivity
  field_simp [hc]

private def flip {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem walsh_flip {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S (flip i x) = if i ∈ S then -walsh S x else walsh S x := by
  classical
  have hsign (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> norm_num [bitSign]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hprod : (∏ j ∈ S.erase i, bitSign (flip i x j)) =
        ∏ j ∈ S.erase i, bitSign (x j) := by
      exact Finset.prod_congr rfl fun j hj => by simp [flip, Finset.ne_of_mem_erase hj]
    unfold walsh
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S (fun j => bitSign (x j)) hi,
      hprod]
    simp [flip, hsign]
  · rw [ite_eq_right hi]
    exact Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [flip, hji]

private noncomputable def coeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ)^n) * ∑ x : (Fin n → Bool), f x * walsh S x

private theorem coeff_flip {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    coeff (fun x => f (flip i x)) S = if i ∈ S then -coeff f S else coeff f S := by
  classical
  have htwice (x : Fin n → Bool) : flip i (flip i x) = x := (flip i).left_inv x
  have he := Equiv.sum_comp (flip i) (fun x => f (flip i x) * walsh S x)
  unfold coeff
  rw [← he]
  simp only [htwice, walsh_flip]
  split_ifs <;> simp [Finset.sum_neg_distrib]
theorem influence_fourier_ok : BooleanFourierPoincareDag.Specs.TotalInfluenceFourierSpectrumWitnessSpec := by
  classical
  intro n f fhat inf
  have hi (i : Fin n) :
      (1 / (2 : ℝ)^(n+2)) * (∑ x : (Fin n → Bool), (f x - f (flip i x))^2) =
        ∑ S : Finset (Fin n), if i ∈ S then (coeff f S)^2 else 0 := by
    let g (x : Fin n → Bool) := f x - f (flip i x)
    have hg (S : Finset (Fin n)) : coeff g S = if i ∈ S then 2 * coeff f S else 0 := by
      have hs : coeff g S = coeff f S - coeff (fun x => f (flip i x)) S := by
        unfold coeff
        simp only [g, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [hs, coeff_flip]
      split_ifs <;> ring
    have hp := walshParseval n g
    change (∑ S : Finset (Fin n), (coeff g S)^2) =
      (1 / (2 : ℝ)^n) * ∑ x : (Fin n → Bool), (g x)^2 at hp
    change (1 / (2 : ℝ)^(n+2)) * (∑ x : (Fin n → Bool), (g x)^2) = _
    rw [show (1 / (2 : ℝ)^(n+2)) = (1/4) * (1 / (2 : ℝ)^n) by
      rw [pow_add]; ring, mul_assoc, ← hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [hg]
    split_ifs <;> ring
  change (∑ i : Fin n, (1 / (2 : ℝ)^(n+2)) *
    (∑ x : (Fin n → Bool), (f x - f (flip i x))^2)) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (coeff f S)^2
  simp only [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp,
    Finset.sum_const, nsmul_eq_mul]

end BooleanFourierPoincareDag.TotalInfluenceFourierSpectrumWitness
