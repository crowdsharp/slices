import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b50-parseval-boolean-cube/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Boolean Fourier Parseval Constant:
    `∑_S f̂(S)² ≤ C · E[f²]` for all `f : (Fin n → Bool) → ℝ` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    let N : ℝ := (2 : ℝ) ^ n
    (∑ S : Finset (Fin n),
      ((∑ x : Fin n → Bool, f x * ∏ i ∈ S, (if x i then (1 : ℝ) else -1)) / N) ^ 2) ≤
      C * ((∑ x : Fin n → Bool, (f x) ^ 2) / N)

private def bitSign (b : Bool) : ℝ := if b then 1 else -1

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

theorem target_bound : target_pred (1) := by
  intro n f
  have h := walshParseval n f
  simp only [walsh,bitSign, one_div, ← div_eq_inv_mul] at h
  simpa only [one_mul] using h.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
