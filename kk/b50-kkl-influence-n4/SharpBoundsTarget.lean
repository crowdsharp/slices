import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kk/b50-kkl-influence-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Boolean Cube Poincaré Inequality:
    for every `f : (Fin n → Bool) → ℝ`, `Var(f) ≤ C · ∑_i (1/4) E[(f(x) - f(x^⊕i))²]` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    let N : ℝ := (2 : ℝ) ^ n
    let μ : ℝ := (∑ x : Fin n → Bool, f x) / N
    (∑ x : Fin n → Bool, (f x - μ) ^ 2) / N ≤
      C * ∑ i : Fin n,
        (∑ x : Fin n → Bool, (f x - f (Function.update x i (!x i))) ^ 2) / (4 * N)

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

private theorem walshOrthogonal {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) = if y = x then (2 : ℝ) ^ n else 0 := by
  classical
  let p (i : Fin n) := bitSign (x i) * bitSign (y i)
  let F (S : Finset (Fin n)) := ∏ i ∈ S, p i
  have hF (S : Finset (Fin n)) : walsh S x * walsh S y = F S := by
    simp only [walsh, F, p, Finset.prod_mul_distrib]
  simp only [hF]
  by_cases hxy : y = x
  · subst y
    rw [ite_eq_left rfl]
    have hOne (S : Finset (Fin n)) : F S = 1 := by
      apply Finset.prod_eq_one
      intro i _
      change bitSign (x i) * bitSign (x i) = 1
      cases x i <;> norm_num [bitSign]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [ite_eq_right hxy]
  have hi : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    by_contra hi
    exact h ⟨i, Ne.symm hi⟩
  obtain ⟨i, hi⟩ := hi
  have hsign : p i = -1 := by
    dsimp [p]
    cases hx : x i <;> cases hy : y i <;> simp_all [bitSign]
  let flip (S : Finset (Fin n)) := if i ∈ S then S.erase i else insert i S
  have hinv : Function.Involutive flip := by
    intro S
    by_cases h : i ∈ S
    · simp only [flip, ite_eq_left h, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase h]
    · simp only [flip, ite_eq_right h, ite_eq_left (Finset.mem_insert_self i S), Finset.erase_insert h]
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨flip, flip, hinv, hinv⟩
  have hflip (S : Finset (Fin n)) : F (flip S) = - F S := by
    by_cases h : i ∈ S
    · have hp := Finset.mul_prod_erase S p h
      rw [hsign, neg_one_mul] at hp
      change -(F (S.erase i)) = F S at hp
      rw [show flip S = S.erase i from ite_eq_left h, ← hp, neg_neg]
    · simp only [flip, ite_eq_right h, F, Finset.prod_insert h, hsign, neg_one_mul]
  have hs := Equiv.sum_comp e F
  change (∑ S : Finset (Fin n), F (flip S)) = ∑ S : Finset (Fin n), F S at hs
  simp only [hflip, Finset.sum_neg_distrib] at hs
  linarith only [hs]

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
  field_simp [hc] <;> ring

private def cubeFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

private theorem cubeFlip_involution {n : ℕ} (i : Fin n) : Function.Involutive (cubeFlip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [cubeFlip, h]

private theorem walshFlip {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S (cubeFlip i x) = if i ∈ S then -walsh S x else walsh S x := by
  classical
  have hSame (U : Finset (Fin n)) (hU : i ∉ U) :
      walsh U (cubeFlip i x) = walsh U x := by
    unfold walsh
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ i := fun h => hU (h ▸ hj)
    simp only [cubeFlip, ite_eq_right hn]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hFlip := Finset.prod_erase_mul S (fun j => bitSign (cubeFlip i x j)) hi
    have hOrig := Finset.prod_erase_mul S (fun j => bitSign (x j)) hi
    change walsh (S.erase i) (cubeFlip i x) * bitSign (cubeFlip i x i) = walsh S (cubeFlip i x) at hFlip
    change walsh (S.erase i) x * bitSign (x i) = walsh S x at hOrig
    rw [← hFlip, ← hOrig, hSame (S.erase i) (Finset.notMem_erase i S)]
    simp only [cubeFlip, ite_true, bitSign]
    cases x i <;> simp
  · exact (hSame S hi).trans (ite_eq_right hi).symm
private theorem cubePoincare :
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    let mean := ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), f x
    (((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), (f x - mean) ^ 2) ≤
      (1 : ℝ) * (∑ i : Fin n, ((1 : ℝ) / ((2 : ℝ) ^ (n + 2))) *
        ∑ x : (Fin n → Bool), (f x - f (fun j => if j = i then !(x j) else x j)) ^ 2) := by
  classical
  intro n f
  let c : ℝ := (2 : ℝ) ^ n
  let m : ℝ := (1 / c) * ∑ x : (Fin n → Bool), f x
  let coeff (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :=
    (1 / c) * ∑ x : (Fin n → Bool), g x * walsh S x
  let F := coeff f
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcubes : (Fintype.card (Fin n → Bool) : ℝ) = c := by
    dsimp only [c]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hF0 : F ∅ = m := by
    simp only [F, coeff, m, walsh, Finset.prod_empty, mul_one]
  have hp : (∑ S : Finset (Fin n), (F S) ^ 2) = (1 / c) * ∑ x : (Fin n → Bool), f x ^ 2 :=
    walshParseval n f
  have hexpand : (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      (∑ x : (Fin n → Bool), f x ^ 2) - 2 * m * (∑ x : (Fin n → Bool), f x) + c * m ^ 2 := by
    calc
      _ = ∑ x : (Fin n → Bool), (f x ^ 2 - 2 * m * f x + m ^ 2) :=
        Finset.sum_congr rfl (fun x _ => by ring)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcubes]
  have hvar : (1 / c) * (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      (∑ S : Finset (Fin n), (F S) ^ 2) - m ^ 2 := by
    rw [hexpand, hp]
    dsimp only [m]
    field_simp [hc] <;> ring
  have hvar' : (1 / c) * (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), (F S) ^ 2 := by
    have hs := Finset.sum_erase_add Finset.univ (fun S : Finset (Fin n) => F S ^ 2)
      (Finset.mem_univ ∅)
    rw [hF0] at hs
    linarith only [hvar, hs]
  have hcoeff (i : Fin n) (S : Finset (Fin n)) :
      coeff (fun x => f x - f (cubeFlip i x)) S = if i ∈ S then 2 * F S else 0 := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨cubeFlip i, cubeFlip i, cubeFlip_involution i, cubeFlip_involution i⟩
    have hperm : (∑ x : (Fin n → Bool), f (cubeFlip i x) * walsh S x) =
        ∑ x : (Fin n → Bool), f x * walsh S (cubeFlip i x) := by
      have h := Equiv.sum_comp e (fun x => f x * walsh S (cubeFlip i x))
      change (∑ x : (Fin n → Bool), f (cubeFlip i x) * walsh S (cubeFlip i (cubeFlip i x))) = _ at h
      have hh (x : Fin n → Bool) : cubeFlip i (cubeFlip i x) = x := cubeFlip_involution i x
      simpa only [hh] using h
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, hperm, walshFlip]
    by_cases h : i ∈ S
    · simp only [ite_eq_left h, F, coeff, mul_neg, Finset.sum_neg_distrib]
      ring
    · simp only [ite_eq_right h, sub_self, mul_zero]
  have hEnergy (i : Fin n) :
      ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) * (∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2) =
        ∑ S : Finset (Fin n), (if i ∈ S then F S ^ 2 else 0) := by
    have hp' : (∑ S : Finset (Fin n), (coeff (fun x => f x - f (cubeFlip i x)) S) ^ 2) =
        (1 / c) * ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2 :=
      walshParseval n (fun x => f x - f (cubeFlip i x))
    calc
      _ = (1 / 4 : ℝ) * (∑ S : Finset (Fin n), (coeff (fun x => f x - f (cubeFlip i x)) S) ^ 2) := by
        rw [hp']
        simp only [pow_add, c]
        field_simp
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [hcoeff]
        by_cases h : i ∈ S
        · simp only [ite_eq_left h]
          ring
        · simp only [ite_eq_right h, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
  have hTotal :
      (∑ i : Fin n, ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) *
        ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2) =
        ∑ S : Finset (Fin n), (S.card : ℝ) * F S ^ 2 := by
    simp only [hEnergy]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have hs : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul]
  change (1 / c) * (∑ x : (Fin n → Bool), (f x - m) ^ 2) ≤ 1 *
    ∑ i : Fin n, ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) * ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2
  rw [one_mul, hTotal, hvar']
  calc
    _ ≤ ∑ S ∈ Finset.univ.erase ∅, (S.card : ℝ) * F S ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hs : 1 ≤ S.card := Finset.one_le_card.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ S.card by exact_mod_cast hs) (sq_nonneg (F S))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun S _ _ => by positivity)

theorem target_bound : target_pred (1) := by
  intro n f
  have he (x : Fin n → Bool) (i : Fin n) :
      (fun j => if j = i then !(x j) else x j) = Function.update x i (!x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [ite_true,Function.update_self]
    · simp only [h,ite_false,Function.update_of_ne h]
  have hp := cubePoincare n f
  simp only [he, pow_add, show (2:ℝ)^2=4 by norm_num, mul_comm _ (4:ℝ),
    one_div, ← div_eq_inv_mul] at hp
  exact hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
