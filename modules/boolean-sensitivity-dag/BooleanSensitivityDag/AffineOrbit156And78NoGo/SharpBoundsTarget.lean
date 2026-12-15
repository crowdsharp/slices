import BooleanSensitivityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic

open scoped BigOperators

namespace BooleanSensitivityDag.AffineOrbit156And78NoGo
open BooleanSensitivityDag.Specs

@[local simp] private theorem choose_0_2 : Nat.choose 0 2 = 0 := by decide
@[local simp] private theorem choose_0_3 : Nat.choose 0 3 = 0 := by decide
@[local simp] private theorem choose_0_4 : Nat.choose 0 4 = 0 := by decide
@[local simp] private theorem choose_0_5 : Nat.choose 0 5 = 0 := by decide
@[local simp] private theorem choose_0_6 : Nat.choose 0 6 = 0 := by decide
@[local simp] private theorem choose_0_7 : Nat.choose 0 7 = 0 := by decide
@[local simp] private theorem choose_0_8 : Nat.choose 0 8 = 0 := by decide
@[local simp] private theorem choose_1_2 : Nat.choose 1 2 = 0 := by decide
@[local simp] private theorem choose_1_3 : Nat.choose 1 3 = 0 := by decide
@[local simp] private theorem choose_1_4 : Nat.choose 1 4 = 0 := by decide
@[local simp] private theorem choose_1_5 : Nat.choose 1 5 = 0 := by decide
@[local simp] private theorem choose_1_6 : Nat.choose 1 6 = 0 := by decide
@[local simp] private theorem choose_1_7 : Nat.choose 1 7 = 0 := by decide
@[local simp] private theorem choose_1_8 : Nat.choose 1 8 = 0 := by decide
@[local simp] private theorem choose_2_3 : Nat.choose 2 3 = 0 := by decide
@[local simp] private theorem choose_2_4 : Nat.choose 2 4 = 0 := by decide
@[local simp] private theorem choose_2_5 : Nat.choose 2 5 = 0 := by decide
@[local simp] private theorem choose_2_6 : Nat.choose 2 6 = 0 := by decide
@[local simp] private theorem choose_2_7 : Nat.choose 2 7 = 0 := by decide
@[local simp] private theorem choose_2_8 : Nat.choose 2 8 = 0 := by decide
@[local simp] private theorem choose_3_2 : Nat.choose 3 2 = 3 := by decide
@[local simp] private theorem choose_3_4 : Nat.choose 3 4 = 0 := by decide
@[local simp] private theorem choose_3_5 : Nat.choose 3 5 = 0 := by decide
@[local simp] private theorem choose_3_6 : Nat.choose 3 6 = 0 := by decide
@[local simp] private theorem choose_3_7 : Nat.choose 3 7 = 0 := by decide
@[local simp] private theorem choose_3_8 : Nat.choose 3 8 = 0 := by decide
@[local simp] private theorem choose_4_2 : Nat.choose 4 2 = 6 := by decide
@[local simp] private theorem choose_4_3 : Nat.choose 4 3 = 4 := by decide
@[local simp] private theorem choose_4_5 : Nat.choose 4 5 = 0 := by decide
@[local simp] private theorem choose_4_6 : Nat.choose 4 6 = 0 := by decide
@[local simp] private theorem choose_4_7 : Nat.choose 4 7 = 0 := by decide
@[local simp] private theorem choose_4_8 : Nat.choose 4 8 = 0 := by decide
@[local simp] private theorem choose_5_2 : Nat.choose 5 2 = 10 := by decide
@[local simp] private theorem choose_5_3 : Nat.choose 5 3 = 10 := by decide
@[local simp] private theorem choose_5_4 : Nat.choose 5 4 = 5 := by decide
@[local simp] private theorem choose_5_6 : Nat.choose 5 6 = 0 := by decide
@[local simp] private theorem choose_5_7 : Nat.choose 5 7 = 0 := by decide
@[local simp] private theorem choose_5_8 : Nat.choose 5 8 = 0 := by decide
@[local simp] private theorem choose_6_2 : Nat.choose 6 2 = 15 := by decide
@[local simp] private theorem choose_6_3 : Nat.choose 6 3 = 20 := by decide
@[local simp] private theorem choose_6_4 : Nat.choose 6 4 = 15 := by decide
@[local simp] private theorem choose_6_5 : Nat.choose 6 5 = 6 := by decide
@[local simp] private theorem choose_6_7 : Nat.choose 6 7 = 0 := by decide
@[local simp] private theorem choose_6_8 : Nat.choose 6 8 = 0 := by decide
@[local simp] private theorem choose_7_2 : Nat.choose 7 2 = 21 := by decide
@[local simp] private theorem choose_7_3 : Nat.choose 7 3 = 35 := by decide
@[local simp] private theorem choose_7_4 : Nat.choose 7 4 = 35 := by decide
@[local simp] private theorem choose_7_5 : Nat.choose 7 5 = 21 := by decide
@[local simp] private theorem choose_7_6 : Nat.choose 7 6 = 7 := by decide
@[local simp] private theorem choose_7_8 : Nat.choose 7 8 = 0 := by decide
@[local simp] private theorem choose_8_2 : Nat.choose 8 2 = 28 := by decide
@[local simp] private theorem choose_8_3 : Nat.choose 8 3 = 56 := by decide
@[local simp] private theorem choose_8_4 : Nat.choose 8 4 = 70 := by decide
@[local simp] private theorem choose_8_5 : Nat.choose 8 5 = 56 := by decide
@[local simp] private theorem choose_8_6 : Nat.choose 8 6 = 28 := by decide
@[local simp] private theorem choose_8_7 : Nat.choose 8 7 = 8 := by decide
@[local simp] private theorem choose_9_2 : Nat.choose 9 2 = 36 := by decide
@[local simp] private theorem choose_9_3 : Nat.choose 9 3 = 84 := by decide
@[local simp] private theorem choose_9_4 : Nat.choose 9 4 = 126 := by decide
@[local simp] private theorem choose_9_5 : Nat.choose 9 5 = 126 := by decide
@[local simp] private theorem choose_9_6 : Nat.choose 9 6 = 84 := by decide
@[local simp] private theorem choose_9_7 : Nat.choose 9 7 = 36 := by decide
@[local simp] private theorem choose_9_8 : Nat.choose 9 8 = 9 := by decide
@[local simp] private theorem choose_10_2 : Nat.choose 10 2 = 45 := by decide
@[local simp] private theorem choose_10_3 : Nat.choose 10 3 = 120 := by decide
@[local simp] private theorem choose_10_4 : Nat.choose 10 4 = 210 := by decide
@[local simp] private theorem choose_10_5 : Nat.choose 10 5 = 252 := by decide
@[local simp] private theorem choose_10_6 : Nat.choose 10 6 = 210 := by decide
@[local simp] private theorem choose_10_7 : Nat.choose 10 7 = 120 := by decide
@[local simp] private theorem choose_10_8 : Nat.choose 10 8 = 45 := by decide
@[local simp] private theorem choose_11_2 : Nat.choose 11 2 = 55 := by decide
@[local simp] private theorem choose_11_3 : Nat.choose 11 3 = 165 := by decide
@[local simp] private theorem choose_11_4 : Nat.choose 11 4 = 330 := by decide
@[local simp] private theorem choose_11_5 : Nat.choose 11 5 = 462 := by decide
@[local simp] private theorem choose_11_6 : Nat.choose 11 6 = 462 := by decide
@[local simp] private theorem choose_11_7 : Nat.choose 11 7 = 330 := by decide
@[local simp] private theorem choose_11_8 : Nat.choose 11 8 = 165 := by decide
@[local simp] private theorem choose_12_2 : Nat.choose 12 2 = 66 := by decide
@[local simp] private theorem choose_12_3 : Nat.choose 12 3 = 220 := by decide
@[local simp] private theorem choose_12_4 : Nat.choose 12 4 = 495 := by decide
@[local simp] private theorem choose_12_5 : Nat.choose 12 5 = 792 := by decide
@[local simp] private theorem choose_12_6 : Nat.choose 12 6 = 924 := by decide
@[local simp] private theorem choose_12_7 : Nat.choose 12 7 = 792 := by decide
@[local simp] private theorem choose_12_8 : Nat.choose 12 8 = 495 := by decide
@[local simp] private theorem choose_13_2 : Nat.choose 13 2 = 78 := by decide
@[local simp] private theorem choose_13_3 : Nat.choose 13 3 = 286 := by decide
@[local simp] private theorem choose_13_4 : Nat.choose 13 4 = 715 := by decide
@[local simp] private theorem choose_13_5 : Nat.choose 13 5 = 1287 := by decide
@[local simp] private theorem choose_13_6 : Nat.choose 13 6 = 1716 := by decide
@[local simp] private theorem choose_13_7 : Nat.choose 13 7 = 1716 := by decide
@[local simp] private theorem choose_13_8 : Nat.choose 13 8 = 1287 := by decide
@[local simp] private theorem choose_14_2 : Nat.choose 14 2 = 91 := by decide
@[local simp] private theorem choose_14_3 : Nat.choose 14 3 = 364 := by decide
@[local simp] private theorem choose_14_4 : Nat.choose 14 4 = 1001 := by decide
@[local simp] private theorem choose_14_5 : Nat.choose 14 5 = 2002 := by decide
@[local simp] private theorem choose_14_6 : Nat.choose 14 6 = 3003 := by decide
@[local simp] private theorem choose_14_7 : Nat.choose 14 7 = 3432 := by decide
@[local simp] private theorem choose_14_8 : Nat.choose 14 8 = 3003 := by decide
@[local simp] private theorem choose_14_9 : Nat.choose 14 9 = 2002 := by decide
@[local simp] private theorem choose_14_12 : Nat.choose 14 12 = 91 := by decide
@[local simp] private theorem choose_13_11 : Nat.choose 13 11 = 78 := by decide
@[local simp] private theorem choose_13_12 : Nat.choose 13 12 = 13 := by decide

set_option maxHeartbeats 1500000 in
private theorem global_numbers (w : ℕ → ℤ)
    (hzero : w 0 = 1) (hone : w 1 = 0)
    (h2 : 0 ≤ w 2) (h12₀ : 0 ≤ w 12) (h12 : w 12 ≤ 91)
    (h4 : w 4 ≤ 1001) (h5 : w 5 ≤ 2002) (h9 : 0 ≤ w 9)
    (hm2 : w 2 % 13 = 0) (hm3 : w 3 % 13 = 0) (hm12 : w 12 % 13 = 0)
    (h13 : w 13 = 0 ∨ w 13 = 1 ∨ w 13 = 13 ∨ w 13 = 14)
    (h14 : w 14 = 0 ∨ w 14 = 1)
    (hmoment : ∀ k : ℕ, 6 ≤ k → k ≤ 14 →
      (∑ j ∈ Finset.range 15, (-1 : ℤ) ^ j * (Nat.choose (14 - j) (14 - k) : ℤ) * w j) = 0) :
    w 2 = 0 ∧ w 3 = 130 ∧ w 12 = 91 ∧ w 13 = 14 ∧ w 14 = 0 := by
  have e6 := hmoment 6 (by decide) (by decide)
  have e7 := hmoment 7 (by decide) (by decide)
  have e8 := hmoment 8 (by decide) (by decide)
  have e9 := hmoment 9 (by decide) (by decide)
  have e10 := hmoment 10 (by decide) (by decide)
  have e11 := hmoment 11 (by decide) (by decide)
  have e12 := hmoment 12 (by decide) (by decide)
  have e13 := hmoment 13 (by decide) (by decide)
  have e14 := hmoment 14 (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at e6 e7 e8 e9 e10 e11 e12 e13 e14
  have r3 : w 3 = 165 + 9 * w 2 + w 12 - 9 * w 13 + 45 * w 14 := by
    linear_combination -e6 + 3 * e7 - 6 * e8 + 10 * e9 - 15 * e10 + 21 * e11 - 28 * e12 + 36 * e13 - 45 * e14 + 165 * hzero - 45 * hone
  have r4 : w 4 = 990 + 36 * w 2 + 9 * w 12 - 80 * w 13 + 396 * w 14 := by
    linear_combination -8 * e6 + 25 * e7 - 51 * e8 + 86 * e9 - 130 * e10 + 183 * e11 - 245 * e12 + 316 * e13 - 396 * e14 + 990 * hzero - 240 * hone
  have r5 : w 5 = 2772 + 84 * w 2 + 36 * w 12 - 315 * w 13 + 1540 * w 14 := by
    linear_combination -28 * e6 + 91 * e7 - 190 * e8 + 325 * e9 - 496 * e10 + 703 * e11 - 946 * e12 + 1225 * e13 - 1540 * e14 + 2772 * hzero - 630 * hone
  have r9 : w 9 = 1540 + 36 * w 2 + 84 * w 12 - 630 * w 13 + 2772 * w 14 := by
    linear_combination -28 * e6 + 105 * e7 - 246 * e8 + 461 * e9 - 756 * e10 + 1134 * e11 - 1596 * e12 + 2142 * e13 - 2772 * e14 + 1540 * hzero - 315 * hone
  clear hmoment e6 e7 e8 e9 e10 e11 e12 e13 e14

  have hh14 : w 14 = 0 := by
    clear r4 r5 r9
    omega
  have hh13 : w 13 = 14 := by
    have hres : w 13 = 1 ∨ w 13 = 14 := by
      clear * - h13 hh14 r3 hm2 hm3 hm12
      omega
    rcases hres with hf | hf
    · linarith only [hf, r5, hh14, h5, h2, h12₀]
    · exact hf
  have hup : 36 * w 2 + 9 * w 12 ≤ 1131 := by
    linarith only [r4, hh13, hh14, h4]
  have hlo : 7280 ≤ 36 * w 2 + 84 * w 12 := by
    linarith only [r9, hh13, hh14, h9]
  have hl : 6149 ≤ 75 * w 12 := by linarith only [hup, hlo]
  have hh12 : w 12 = 91 := by
    clear * - h12 hm12 hl
    omega
  have hh2 : w 2 = 0 := by
    clear * - h2 hm2 hup hh12
    omega
  exact ⟨hh2, by linarith only [r3, hh2, hh12, hh13, hh14], hh12, hh13, hh14⟩

set_option maxHeartbeats 1500000 in
private theorem slice_numbers (w : ℕ → ℤ)
    (hzero : w 0 = 1) (hone : w 1 = 0) (htwo : w 2 = 0)
    (hlast₁ : w 12 = 13) (hlast : w 13 = 1)
    (h5 : w 5 ≤ 1287) (h8 : 0 ≤ w 8) (hm11 : w 11 % 13 = 0)
    (hmoment : ∀ k : ℕ, 6 ≤ k → k ≤ 13 →
      (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * (Nat.choose (13 - j) (13 - k) : ℤ) * w j) = 0) : w 3 = 104 := by
  have e6 := hmoment 6 (by decide) (by decide)
  have e7 := hmoment 7 (by decide) (by decide)
  have e8 := hmoment 8 (by decide) (by decide)
  have e9 := hmoment 9 (by decide) (by decide)
  have e10 := hmoment 10 (by decide) (by decide)
  have e11 := hmoment 11 (by decide) (by decide)
  have e12 := hmoment 12 (by decide) (by decide)
  have e13 := hmoment 13 (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at e6 e7 e8 e9 e10 e11 e12 e13
  have r3 : w 3 = w 11 + 52 := by
    linear_combination -e6 + 3 * e7 - 6 * e8 + 10 * e9 - 15 * e10 + 21 * e11 - 28 * e12 + 36 * e13 + 120 * hzero - 36 * hone + 8 * htwo - 8 * hlast₁ + 36 * hlast
  have r5 : w 5 = 28 * w 11 - 351 := by
    linear_combination -21 * e6 + 69 * e7 - 145 * e8 + 249 * e9 - 381 * e10 + 541 * e11 - 729 * e12 + 945 * e13 + 1512 * hzero - 378 * hone + 56 * htwo - 216 * hlast₁ + 945 * hlast
  have r8 : w 8 = 56 * w 11 - 2457 := by
    linear_combination -21 * e6 + 78 * e7 - 181 * e8 + 336 * e9 - 546 * e10 + 812 * e11 - 1134 * e12 + 1512 * e13 + 945 * hzero - 216 * hone + 28 * htwo - 378 * hlast₁ + 1512 * hlast
  clear hmoment e6 e7 e8 e9 e10 e11 e12 e13

  omega

private theorem invert {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (U : Finset α) :
    (∑ S ∈ U.powerset, (-1 : ℤ) ^ (U.card - S.card) * (∑ T ∈ S.powerset, f T)) = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha]
    let w (S : Finset α) : ℤ := (-1 : ℤ) ^ (U.card - S.card)
    let L (g : Finset α → ℤ) (S : Finset α) := w S * (∑ T ∈ S.powerset, g T)
    let g (S : Finset α) := f (insert a S)
    have hleft :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - S.card) *
          (∑ T ∈ S.powerset, f T)) = -(∑ S ∈ U.powerset, L f S) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha,
        show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ]
      simp [L, w]
    have hright :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - (insert a S).card) *
          (∑ T ∈ (insert a S).powerset, f T)) =
          (∑ S ∈ U.powerset, L f S) + (∑ S ∈ U.powerset, L g S) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have has : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
        Nat.add_sub_add_right, Finset.sum_powerset_insert has]
      simp only [L, w, g, mul_add]
    rw [hleft, hright, neg_add_cancel_left]
    exact ih g

private theorem signedSubsetSum (f : Finset (Fin 14) → ℤ) (U : Finset (Fin 14)) :
    (∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * mobiusEval f S) = (-1 : ℤ)^U.card * f U := by
  rw [← invert f U, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have he : U.card = S.card + (U.card - S.card) := by omega
  have hsign : (-1 : ℤ) ^ U.card = (-1 : ℤ)^S.card * (-1 : ℤ)^(U.card-S.card) :=
    (congrArg (fun n : ℕ => (-1 : ℤ)^n) he).trans (pow_add _ _ _)
  have hsq : ((-1 : ℤ)^(U.card-S.card))^2 = 1 := by
    rw [← pow_mul, mul_comm (U.card-S.card) 2, pow_mul]
    norm_num
  change (-1 : ℤ)^S.card * mobiusEval f S =
    (-1 : ℤ)^U.card * ((-1 : ℤ)^(U.card-S.card) * mobiusEval f S)
  rw [hsign]
  calc
    _ = ((-1 : ℤ)^S.card * ((-1 : ℤ)^(U.card-S.card))^2) * mobiusEval f S := by rw [hsq, mul_one]
    _ = _ := by ring

private def profile (cap : Finset (Fin 14)) (F : Finset (Fin 14) → ℤ) (k : ℕ) : ℤ :=
  ∑ S ∈ cap.powersetCard k, F S

private theorem profile_eq_card (cap : Finset (Fin 14)) (F : Finset (Fin 14) → ℤ)
    (hb : ∀ S, F S = 0 ∨ F S = 1) (k : ℕ) :
    profile cap F k = (((cap.powersetCard k).filter (fun S => F S = 1)).card : ℤ) := by
  unfold profile
  have hs (S : Finset (Fin 14)) : F S = if F S = 1 then 1 else 0 := by
    rcases hb S with h | h <;> simp [h]
  conv_lhs => enter [2, S]; rw [hs S]
  rw [← Finset.sum_filter]
  simp

private theorem profile_bounds (cap : Finset (Fin 14)) (F : Finset (Fin 14) → ℤ)
    (hb : ∀ S, F S = 0 ∨ F S = 1) (k : ℕ) :
    0 ≤ profile cap F k ∧ profile cap F k ≤ (Nat.choose cap.card k : ℤ) := by
  rw [profile_eq_card cap F hb k, ← Finset.card_powersetCard]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Finset.card_filter_le _ _⟩

private theorem countSupersets (C S : Finset (Fin 14)) (hSC : S ⊆ C) (k : ℕ) (hk : k ≤ C.card) :
    ((C.powersetCard k).filter (S ⊆ ·)).card = Nat.choose (C.card - S.card) (C.card - k) := by
  have hScard := Finset.card_le_card hSC
  by_cases hS : S.card ≤ k
  · rw [Finset.card_filter_powersetCard_subset _ _ _ hSC hS]
    rw [show C.card-k = (C.card-S.card) - (k-S.card) by omega, Nat.choose_symm (by omega)]
  · have he : (C.powersetCard k).filter (S ⊆ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro U hU hSU
      have hh := (Finset.card_le_card hSU).trans_eq (Finset.mem_powersetCard.mp hU).2
      exact hS hh
    rw [he, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]

private theorem profile_moment (C : Finset (Fin 14)) (f : Finset (Fin 14) → ℤ)
    (hd : ∀ S, 5 < S.card → f S = 0) (k : ℕ) (hk₀ : 6 ≤ k) (hk : k ≤ C.card) :
    (∑ j ∈ Finset.range (C.card + 1),
      (-1 : ℤ) ^ j * (Nat.choose (C.card - j) (C.card - k) : ℤ) * profile C (mobiusEval f) j) = 0 := by
  let term (j : ℕ) := (-1 : ℤ)^j * (Nat.choose (C.card - j) (C.card - k) : ℤ)
  let w (S : Finset (Fin 14)) := (-1 : ℤ)^S.card * mobiusEval f S
  have hz : (∑ U ∈ C.powersetCard k, ∑ S ∈ U.powerset, w S) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    have hcard := (Finset.mem_powersetCard.mp hU).2
    dsimp only [w]
    rw [signedSubsetSum, hd U (by omega), mul_zero]
  have hs : (∑ U ∈ C.powersetCard k, ∑ S ∈ U.powerset, w S) =
      ∑ S ∈ C.powerset, term S.card * mobiusEval f S := calc
    _ = ∑ U ∈ C.powersetCard k, ∑ S ∈ C.powerset, if S ⊆ U then w S else 0 := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powersetCard.mp hU).1, h⟩, And.right⟩
    _ = ∑ S ∈ C.powerset, ∑ U ∈ C.powersetCard k, if S ⊆ U then w S else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        countSupersets C S (Finset.mem_powerset.mp hS) k hk]
      dsimp only [term, w]
      ring
  have hmaps (S : Finset (Fin 14)) (hS : S ∈ C.powerset) : S.card ∈ Finset.range (C.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  rw [hs, ← Finset.sum_fiberwise_of_maps_to hmaps (fun S => term S.card * mobiusEval f S)] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j _
  change term j * profile C (mobiusEval f) j = _
  simp only [profile, Finset.powersetCard_eq_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]

private def last : Fin 14 := 13
private def first : Finset (Fin 14) := Finset.univ.erase last

private theorem card_first : first.card = 13 := by decide

private noncomputable def affine (a b : ℕ) (h : Function.Bijective (affinePerm13Plus1 a b)) : Equiv.Perm (Fin 14) :=
  Equiv.ofBijective _ h

private noncomputable def shift : Equiv.Perm (Fin 14) := affine 1 1 (by decide)

private theorem shift_last : shift last = last := by rfl

private theorem shift_first : first.map shift.toEmbedding = first := by
  rw [Finset.map_eq_image]
  exact (by decide : first.image (affinePerm13Plus1 1 1) = first)

private theorem shift_reaches (i : Fin 14) (hi : i ∈ first) : ∃ k : Fin 13, (shift^[k.val]) 0 = i := by
  have h : ∀ j : Fin 14, j ∈ first → ∃ k : Fin 13, ((affinePerm13Plus1 1 1)^[k.val]) 0 = j := by decide
  exact h i hi

private theorem incidences_eq (F : Finset (Fin 14) → ℤ) (k : ℕ)
    (hinv : ∀ S, F (S.map shift.toEmbedding) = F S) (i : Fin 14) :
    (((first.powersetCard k).filter (fun S => F S = 1)).filter (i ∈ ·)).card =
      (((first.powersetCard k).filter (fun S => F S = 1)).filter (shift i ∈ ·)).card := by
  classical
  let e := shift.toEmbedding
  let E := shift.symm.toEmbedding
  have eE : e.trans E = Function.Embedding.refl (Fin 14) := by
    apply Function.Embedding.ext
    intro x
    exact shift.symm_apply_apply x
  have Ee : E.trans e = Function.Embedding.refl (Fin 14) := by
    apply Function.Embedding.ext
    intro x
    exact shift.apply_symm_apply x
  have hinv' (S : Finset (Fin 14)) : F (S.map E) = F S := by
    have h := hinv (S.map E)
    change F ((S.map E).map e) = F (S.map E) at h
    simpa only [Finset.map_map, Ee, Finset.map_refl] using h.symm
  have hfirst : first.map E = first := by
    have h := congrArg (fun s : Finset (Fin 14) => s.map E) shift_first
    change (first.map e).map E = first.map E at h
    simpa only [Finset.map_map, eE, Finset.map_refl] using h.symm
  refine Finset.card_bij' (fun S _ => S.map e) (fun T _ => T.map E) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨⟨?_, by simpa using hS.1.1.2⟩, hinv S ▸ hS.1.2⟩, ?_⟩
    · exact shift_first ▸ Finset.map_subset_map.mpr hS.1.1.1
    · exact Finset.mem_map.mpr ⟨i, hS.2, rfl⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨⟨?_, by simpa using hS.1.1.2⟩, hinv' S ▸ hS.1.2⟩, ?_⟩
    · exact hfirst ▸ Finset.map_subset_map.mpr hS.1.1.1
    · exact Finset.mem_map.mpr ⟨shift i, hS.2, shift.symm_apply_apply i⟩
  · intro S _
    exact (by rw [Finset.map_map, eE, Finset.map_refl] : (S.map e).map E = S)
  · intro S _
    exact (by rw [Finset.map_map, Ee, Finset.map_refl] : (S.map E).map e = S)

private theorem cyclic_incidence (F : Finset (Fin 14) → ℤ)
    (hinv : ∀ S, F (S.map shift.toEmbedding) = F S) (k : ℕ) :
    let A := (first.powersetCard k).filter (fun S => F S = 1)
    k * A.card = 13 * (A.filter (fun S => (0 : Fin 14) ∈ S)).card := by
  classical
  let layer := (first.powersetCard k).filter fun S => F S = 1
  let count (i : Fin 14) := (layer.filter (i ∈ ·)).card
  change k * layer.card = 13 * count 0
  have hshift (i : Fin 14) : count i = count (shift i) := incidences_eq F k hinv i
  have hrepeated (t : ℕ) : count ((shift^[t]) 0) = count 0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ← hshift, ih]
  have hsame (i : Fin 14) (hi : i ∈ first) : count i = count 0 := by
    obtain ⟨t, ht⟩ := shift_reaches i hi
    rw [← ht]
    exact hrepeated t.val
  calc
    _ = ∑ S ∈ layer, k := by simp [Finset.sum_const, mul_comm]
    _ = ∑ S ∈ layer, ∑ i ∈ first, if i ∈ S then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      have he : first.filter (· ∈ S) = S := by
        ext j
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      rfl
    _ = ∑ i ∈ first, ∑ S ∈ layer, if i ∈ S then 1 else 0 := Finset.sum_comm
    _ = ∑ i ∈ first, count i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [count]
    _ = 13 * count 0 := by
      rw [Finset.sum_congr rfl hsame]
      simp [Finset.sum_const, card_first, nsmul_eq_mul]

private theorem cyclic_profile (F : Finset (Fin 14) → ℤ) (hb : ∀ S, F S = 0 ∨ F S = 1)
    (hinv : ∀ S, F (S.map shift.toEmbedding) = F S) (k : ℕ) (hk₀ : 0 < k) (hk : k < 13) :
    profile first F k % 13 = 0 := by
  classical
  let layer := (first.powersetCard k).filter fun S => F S = 1
  have hdouble := cyclic_incidence F hinv k
  have hp : Nat.Prime 13 := by decide
  have hdiv : 13 ∣ layer.card := by
    rcases hp.dvd_mul.mp (show 13 ∣ k * layer.card from ⟨_, hdouble⟩) with h | h
    · exact False.elim ((not_le_of_gt hk) (Nat.le_of_dvd hk₀ h))
    · exact h
  obtain ⟨d, hd⟩ := hdiv
  rw [profile_eq_card first F hb]
  change ((layer.card : ℤ) % 13 = 0)
  rw [hd, Nat.cast_mul]
  omega

private theorem profile_split (F : Finset (Fin 14) → ℤ) (k : ℕ) :
    profile Finset.univ F (k + 1) = profile first F (k + 1) + profile first (fun S => F (insert last S)) k := by
  classical
  have hlast : last ∉ first := by simp [first]
  have hu : insert last first = Finset.univ := Finset.insert_erase (Finset.mem_univ last)
  unfold profile
  rw [← hu, Finset.powersetCard_succ_insert hlast]
  rw [Finset.sum_union]
  · congr 1
    apply Finset.sum_image
    intro S hS T hT he
    have hs : last ∉ S := fun h => hlast ((Finset.mem_powersetCard.mp hS).1 h)
    have ht : last ∉ T := fun h => hlast ((Finset.mem_powersetCard.mp hT).1 h)
    simpa [hs, ht] using congrArg (fun s : Finset (Fin 14) => s.erase last) he
  · apply Finset.disjoint_left.mpr
    intro S hS hI
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hI
    exact hlast ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self _ _))

private theorem normalize (a : ℕ) (f : Finset (Fin 14) → ℤ)
    (hb : IsBooleanMobius 14 f) (hd : mobiusDegree 14 f ≤ 5) (hs : zeroSensitivity 14 f = 14)
    (hA : IsInvariantUnder13Plus1 f a 0) (hT : IsInvariantUnder13Plus1 f 1 1) :
    ∃ g : Finset (Fin 14) → ℤ, IsBooleanMobius 14 g ∧ (∀ S, 5 < S.card → g S = 0) ∧
      mobiusEval g ∅ = 1 ∧ (∀ i : Fin 14, mobiusEval g {i} = 0) ∧
      IsInvariantUnder13Plus1 g a 0 ∧ IsInvariantUnder13Plus1 g 1 1 := by
  classical
  have hf (S : Finset (Fin 14)) (hS : 5 < S.card) : f S = 0 := by
    by_contra hn
    have hh : S.card ≤ mobiusDegree 14 f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    omega
  have hdif (i : Fin 14) : mobiusEval f {i} ≠ mobiusEval f ∅ := by
    change (Finset.univ.filter (fun i : Fin 14 => f ∅ + f {i} ≠ f ∅)).card = 14 at hs
    have he : Finset.univ.filter (fun i : Fin 14 => f ∅ + f {i} ≠ f ∅) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa only [Finset.card_univ, Fintype.card_fin] using hs.ge)
    have hi := (Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ i)).2
    rw [show ({i} : Finset (Fin 14)) = insert i ∅ from rfl, mobiusEval,
      Finset.sum_powerset_insert (by simp)]
    simpa [mobiusEval, add_comm] using hi
  rcases hb ∅ with he | he
  · let g (S : Finset (Fin 14)) : ℤ := (if S = ∅ then 1 else 0) - f S
    have hg (S : Finset (Fin 14)) : mobiusEval g S = 1 - mobiusEval f S := by
      simp only [g, mobiusEval, Finset.sum_sub_distrib]
      have hm : (∅ : Finset (Fin 14)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
      simp [hm]
    refine ⟨g, fun S => ?_, ?_, by rw [hg, he]; decide, ?_, ?_, ?_⟩
    · rcases hb S with h | h <;> simp [hg, h]
    · intro S hS
      have hne : S ≠ ∅ := by intro e; simp [e] at hS
      simp [g, hne, hf S hS]
    · intro i
      have hn := hdif i
      rcases hb {i} with h | h
      · exact False.elim (hn (h.trans he.symm))
      · simp [hg, h]
    · intro S
      rw [hg, hg, hA S]
    · intro S
      rw [hg, hg, hT S]
  · refine ⟨f, hb, hf, he, fun i => ?_, hA, hT⟩
    rcases hb {i} with h | h
    · exact h
    · exact False.elim (hdif i (h.trans he.symm))

private theorem pair_profile (a : ℕ) (f : Finset (Fin 14) → ℤ)
    (hb : IsBooleanMobius 14 f) (hd : mobiusDegree 14 f ≤ 5) (hs : zeroSensitivity 14 f = 14)
    (hA : IsInvariantUnder13Plus1 f a 0) (hT : IsInvariantUnder13Plus1 f 1 1) :
    ∃ F : Finset (Fin 14) → ℤ, (∀ S, F S = 0 ∨ F S = 1) ∧
      (∀ S, F (S.map shift.toEmbedding) = F S) ∧
      (∀ S, F (S.image (affinePerm13Plus1 a 0)) = F S) ∧ profile first F 2 = 26 := by
  classical
  obtain ⟨g, hg, hdg, ho, hsingle, hA', hT'⟩ := normalize a f hb hd hs hA hT
  let F := mobiusEval g
  let B (S : Finset (Fin 14)) := F (insert last S)
  let w := profile Finset.univ F
  let p := profile first F
  let q := profile first B
  have hB : ∀ S, B S = 0 ∨ B S = 1 := fun S => hg (insert last S)
  have hinv (S : Finset (Fin 14)) : F (S.map shift.toEmbedding) = F S := by
    rw [Finset.map_eq_image]
    exact hT' S
  have hbInv (S : Finset (Fin 14)) : B (S.map shift.toEmbedding) = B S := by
    change F (insert last (S.map shift.toEmbedding)) = F (insert last S)
    have h := hinv (insert last S)
    rw [Finset.map_insert] at h
    change F (insert (shift last) (S.map shift.toEmbedding)) = F (insert last S) at h
    simpa only [shift_last] using h
  have w0 : w 0 = 1 := by simpa [w, profile, F] using ho
  have p0 : p 0 = 1 := by simpa [p, profile, F] using ho
  have one_zero (C : Finset (Fin 14)) : profile C F 1 = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    exact hsingle i
  have wp (k : ℕ) : w (k + 1) = p (k + 1) + q k := profile_split F k
  have pw (k : ℕ) : 0 ≤ p k ∧ p k ≤ (Nat.choose 13 k : ℤ) := by
    simpa only [card_first] using profile_bounds first F hg k
  have qw (k : ℕ) : 0 ≤ q k ∧ q k ≤ (Nat.choose 13 k : ℤ) := by
    simpa only [card_first] using profile_bounds first B hB k
  have ww (k : ℕ) : 0 ≤ w k ∧ w k ≤ (Nat.choose 14 k : ℤ) := by
    simpa using profile_bounds Finset.univ F hg k
  have pm (k : ℕ) (hk₀ : 0 < k) (hk₁ : k < 13) : p k % 13 = 0 := cyclic_profile F hg hinv k hk₀ hk₁
  have qm (k : ℕ) (hk₀ : 0 < k) (hk₁ : k < 13) : q k % 13 = 0 := cyclic_profile B hB hbInv k hk₀ hk₁
  have wm (k : ℕ) (hk₀ : 2 ≤ k) (hk₁ : k ≤ 12) : w k % 13 = 0 := by
    have hp := pm k (by omega) (by omega)
    have hq := qm (k - 1) (by omega) (by omega)
    have h := wp (k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    omega
  have w13 : w 13 = 0 ∨ w 13 = 1 ∨ w 13 = 13 ∨ w 13 = 14 := by
    have h₁ := pw 13
    have h₂ := qw 12
    have h₃ := qm 12 (by decide) (by decide)
    have h₄ := wp 12
    norm_num at h₁ h₂ h₄
    omega
  have w14 : w 14 = 0 ∨ w 14 = 1 := by
    have h := ww 14
    norm_num at h
    omega
  have wmom (k : ℕ) (hk₀ : 6 ≤ k) (hk₁ : k ≤ 14) :=
    profile_moment Finset.univ g hdg k hk₀ (by simpa using hk₁)
  have g12 := (ww 12).2
  have g4 := (ww 4).2
  have g5 := (ww 5).2
  norm_num at g12 g4 g5
  obtain ⟨w2, w3, w12, hw13, _⟩ := global_numbers w w0 (one_zero Finset.univ) (ww 2).1 (ww 12).1 g12 g4 g5 (ww 9).1
    (wm 2 (by decide) (by decide)) (wm 3 (by decide) (by decide)) (wm 12 (by decide) (by decide))
    w13 w14 (fun k h₀ h₁ => by simpa [w, F] using wmom k h₀ h₁)
  have p2 : p 2 = 0 := by
    have h := wp 1
    norm_num at h
    have h₁ := (pw 2).1
    have h₂ := (qw 1).1
    omega
  have p12 : p 12 = 13 := by
    have h := wp 11
    have h₁ := (pw 12).2
    have h₂ := (qw 11).2
    norm_num at h h₁ h₂
    omega
  have p13 : p 13 = 1 := by
    have h := wp 12
    have h₁ := (pw 13).2
    have h₂ := (qw 12).2
    norm_num at h h₁ h₂
    omega
  have plim := (pw 5).2
  norm_num at plim
  have p3 := slice_numbers p p0 (one_zero first) p2 p12 p13 plim (pw 8).1 (pm 11 (by decide) (by decide))
    (fun k h₀ h₁ => by simpa only [card_first] using profile_moment first g hdg k h₀ (by simpa [card_first] using h₁))
  refine ⟨B, hB, hbInv, ?_, ?_⟩
  · intro S
    have hf : affinePerm13Plus1 a 0 last = last := by rfl
    change F (insert last (S.image (affinePerm13Plus1 a 0))) = F (insert last S)
    rw [← hf, ← Finset.image_insert]
    exact hA' _
  · have h := wp 2
    norm_num at h
    change q 2 = 26
    omega

private theorem pair_neighbors (F : Finset (Fin 14) → ℤ) :
    (((first.powersetCard 2).filter (fun S => F S = 1)).filter (fun S => (0 : Fin 14) ∈ S)).card =
      ∑ j ∈ first.erase (0 : Fin 14), if F ({0, j} : Finset (Fin 14)) = 1 then 1 else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  symm
  apply Finset.card_bij (fun j _ => ({0, j} : Finset (Fin 14)))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_erase] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hj.2⟩,
      Finset.mem_insert_self _ _⟩
    · have h0 : (0 : Fin 14) ∈ first := by decide
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h0, hj.1.2⟩
    · simp [Finset.card_insert_of_notMem, hj.1.1.symm]
  · intro j hj k hk h
    have hj' := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hk' := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    simpa [hj', hk', hj'.symm, hk'.symm] using congrArg (fun s : Finset (Fin 14) => s.erase 0) h
  · intro S hS
    obtain ⟨⟨⟨hsub, hcard⟩, hf⟩, h0⟩ := Finset.mem_filter.mp hS |>.imp_left (fun h =>
      Finset.mem_filter.mp h |>.imp_left Finset.mem_powersetCard.mp)
    have hcard' : (S.erase 0).card = 1 := Finset.card_erase_of_mem h0 |>.trans (by rw [hcard])
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard'
    have hj' : j ∈ S.erase 0 := by simp [hj]
    have hEq : ({0, j} : Finset (Fin 14)) = S := by
      rw [← hj, Finset.insert_erase h0]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj').1,
      hsub (Finset.mem_of_mem_erase hj')⟩, hEq.symm ▸ hf⟩, hEq⟩

private theorem pair_restriction (F : Finset (Fin 14) → ℤ)
    (hb : ∀ S, F S = 0 ∨ F S = 1) (hT : ∀ S, F (S.map shift.toEmbedding) = F S)
    (h3 : ∀ S, F (S.image (affinePerm13Plus1 3 0)) = F S) (hp : profile first F 2 = 26) : False := by
  classical
  let N (i : Fin 14) : ℕ := if F ({0, i} : Finset (Fin 14)) = 1 then 1 else 0
  have hn (i : Fin 14) : N (affinePerm13Plus1 3 0 i) = N i := by
    have hh := h3 ({0, i} : Finset (Fin 14))
    simp only [Finset.image_insert, Finset.image_singleton] at hh
    change F ({0, affinePerm13Plus1 3 0 i} : Finset (Fin 14)) = F {0, i} at hh
    simp [N, hh]
  have hsum : (∑ i ∈ first.erase (0 : Fin 14), N i) = 4 := by
    rw [profile_eq_card first F hb] at hp
    have hc : ((first.powersetCard 2).filter (fun S => F S = 1)).card = 26 := by exact_mod_cast hp
    have hi := cyclic_incidence F hT 2
    dsimp only at hi
    rw [hc, pair_neighbors F] at hi
    change 2 * 26 = 13 * ∑ i ∈ first.erase (0 : Fin 14), N i at hi
    omega
  have c1 : N 3 = N 1 := hn 1
  have c2 : N 9 = N 3 := hn 3
  have c3 : N 6 = N 2 := hn 2
  have c4 : N 5 = N 6 := hn 6
  have c5 : N 12 = N 4 := hn 4
  have c6 : N 10 = N 12 := hn 12
  have c7 : N 8 = N 7 := hn 7
  have c8 : N 11 = N 8 := hn 8
  rw [show first.erase (0 : Fin 14) = ({1,3,9,2,6,5,4,12,10,7,8,11} : Finset (Fin 14)) by decide] at hsum
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton] at hsum
  omega

private theorem pair_excludes (a r : ℕ)
    (ha : ((affinePerm13Plus1 a 0)^[r]) = affinePerm13Plus1 3 0)
    (f : Finset (Fin 14) → ℤ)
    (hb : IsBooleanMobius 14 f) (hd : mobiusDegree 14 f ≤ 5) (hs : zeroSensitivity 14 f = 14)
    (hA : IsInvariantUnder13Plus1 f a 0) (hT : IsInvariantUnder13Plus1 f 1 1) : False := by
  obtain ⟨F, hB, hshift, hA', hp⟩ := pair_profile a f hb hd hs hA hT
  have hinv (r : ℕ) (S : Finset (Fin 14)) : F (S.image ((affinePerm13Plus1 a 0)^[r])) = F S := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ', ← Finset.image_image, hA', ih]
  exact pair_restriction F hB hshift (fun S => ha ▸ hinv r S) hp

theorem orbit_156_78_nogo_ok : Orbit156And78NoGoSpec := by
  constructor
  · rintro ⟨f, hb, hd, hs, hA, hT⟩
    exact pair_excludes 2 4 (funext (by decide)) f hb hd hs hA hT
  · rintro ⟨f, hb, hd, hs, hA, hT⟩
    exact pair_excludes 4 2 (funext (by decide)) f hb hd hs hA hT

#print axioms orbit_156_78_nogo_ok
end BooleanSensitivityDag.AffineOrbit156And78NoGo
