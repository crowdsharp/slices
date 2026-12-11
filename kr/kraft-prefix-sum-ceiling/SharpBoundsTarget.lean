/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KraftPrefixSumCeilingBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KraftPrefixSumCeilingBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kr/kraft-prefix-sum-ceiling/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kraft–McMillan Binary Prefix-Free Weight Sum Ceiling (∑_i 2^{−ℓ_i} ≤ C) (`kraft-prefix-sum-ceiling`):
    Exact sharp ceiling C = 1 in Kraft's prefix-free binary code inequality. -/
def KraftPrefixSumCeilingBound (C : ℝ) : Prop :=
  ∀ (M L : ℕ) (ℓ : Fin M → ℕ) (code : ∀ i : Fin M, Fin (ℓ i) → Bool),
    (∀ i : Fin M, ℓ i ≤ L) →
    (∀ i j : Fin M, i ≠ j → ∀ h : ℓ i ≤ ℓ j,
      ∃ k : Fin (ℓ i), code i k ≠ code j ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩) →
    (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ C

private theorem kraftNat (M L : ℕ) (ℓ : Fin M → ℕ) (code : ∀ i : Fin M, Fin (ℓ i) → Bool)
    (hL : ∀ i, ℓ i ≤ L)
    (hP : ∀ i j : Fin M, i ≠ j → ∀ h : ℓ i ≤ ℓ j,
      ∃ k : Fin (ℓ i), code i k ≠ code j ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩) :
    (∑ i : Fin M, 2 ^ (L - ℓ i)) ≤ 2 ^ L := by
  let encode (w : Σ i : Fin M, (Fin (L-ℓ i) → Bool)) (k : Fin L) : Bool :=
    if h : k.val < ℓ w.1 then code w.1 ⟨k.val,h⟩ else w.2 ⟨k.val-ℓ w.1, by
      have hk := k.isLt
      have hl := hL w.1
      omega⟩
  have compare {i j : Fin M} {x : Fin (L-ℓ i) → Bool} {y : Fin (L-ℓ j) → Bool}
      (hle : ℓ i ≤ ℓ j) (he : encode ⟨i,x⟩ = encode ⟨j,y⟩) : i=j := by
    by_contra! hn
    obtain ⟨k,hk⟩ := hP i j hn hle
    have hki : k.val < ℓ i := k.isLt
    have hkj : k.val < ℓ j := hki.trans_le hle
    have hkl : k.val < L := hki.trans_le (hL i)
    have heq := congrFun he (⟨k.val,hkl⟩ : Fin L)
    exact hk (by simpa [encode, hki, hkj] using heq)
  have hInj : Function.Injective encode := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i=j := (le_total (ℓ i) (ℓ j)).elim (fun h => compare h he) (fun h => (compare h he.symm).symm)
    subst j
    congr
    funext k
    have hk : k.val < L-ℓ i := k.isLt
    have hki : ¬ ℓ i + k.val < ℓ i := by omega
    have hkl : ℓ i+k.val < L := by have h := hL i; omega
    have heq := congrFun he (⟨ℓ i+k.val,hkl⟩ : Fin L)
    simpa [encode, hki] using heq
  simpa only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective encode hInj

theorem target_bound : KraftPrefixSumCeilingBound 1 := by
  intro M L ℓ code hL hP
  have h := kraftNat M L ℓ code hL hP
  have h' : (∑ i : Fin M, (2 : ℝ) ^ (L - ℓ i)) ≤ (2 : ℝ) ^ L := by exact_mod_cast h
  have he (i : Fin M) : (2 : ℝ)^(L-ℓ i) = (2 : ℝ)^L * (1/2 : ℝ)^(ℓ i) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))).2
    rw [← pow_add, Nat.sub_add_cancel (hL i)]
  simp_rw [he] at h'
  rw [← Finset.mul_sum] at h'
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h') (pow_pos (by norm_num : (0:ℝ) < 2) _)

theorem coefficient_floor (C : ℝ) (h : KraftPrefixSumCeilingBound C) : 1 ≤ C := by
  have h' := h 1 0 (fun _ => 0) (fun _ => Fin.elim0) (fun _ => le_rfl)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  simpa [Fin.sum_univ_one] using h'

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
