/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TomaszewskiUnitStddevProbFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TomaszewskiUnitStddevProbFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under to/tomaszewski-unit-stddev-probability-floor/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Sort

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Tomaszewski Unit-Variance Rademacher Concentration Constant (Pr[|∑ ε_i a_i| ≤ ‖a‖₂] ≥ C) (`tomaszewski-unit-stddev-probability-floor`):
    Universal lower bound C ∈ (0, 1/2] on the fraction of sign vectors ε ∈ {±1}ⁿ satisfying |∑ ε_i a_i| ≤ 1 whenever ∑ a_i² ≤ 1. -/
def TomaszewskiUnitStddevProbFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∑ i : Fin n, (a i) ^ 2) ≤ 1 →
    C * (2 ^ n : ℝ) ≤ ((Finset.univ.filter (fun ε : Fin n → Bool =>
      |∑ i : Fin n, (if ε i then a i else -(a i))| ≤ 1)).card : ℝ)

private def signSum {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i, if ε i then a i else -a i

private noncomputable def signAverage {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ ε, f ε) / (2 : ℝ) ^ n

private theorem average_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    signAverage (fun ε => f ε + g ε) = signAverage f + signAverage g := by
  simp only [signAverage, Finset.sum_add_distrib, add_div]

private theorem average_mul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    signAverage (fun ε => c * f ε) = c * signAverage f := by
  simp only [signAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem average_const (n : ℕ) (c : ℝ) :
    signAverage (n := n) (fun _ => c) = c := by
  simp only [signAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private theorem average_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (h : ∀ ε, f ε ≤ g ε) : signAverage f ≤ signAverage g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun ε _ => h ε

private theorem average_insert {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) :
    signAverage (fun ε => f (signSum a ε)) =
      signAverage (fun ε => (f (a i + signSum (a ∘ i.succAbove) ε) +
        f (-a i + signSum (a ∘ i.succAbove) ε)) / 2) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Bool) i
  have hs : (∑ ε : Fin (n + 1) → Bool, f (signSum a ε)) =
      ∑ p : Bool × (Fin n → Bool),
        f ((if p.1 then a i else -a i) + signSum (a ∘ i.succAbove) p.2) := by
    symm
    apply Fintype.sum_equiv e
    intro p
    rw [signSum, signSum, Fin.sum_univ_succAbove _ i]
    simp [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Function.comp_apply]
  unfold signAverage
  rw [hs, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
  rw [pow_succ]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]

private theorem second_moment {n : ℕ} (a : Fin n → ℝ) :
    signAverage (fun ε => signSum a ε ^ 2) = ∑ i, (a i) ^ 2 := by
  induction n with
  | zero =>
    simp only [signSum, Fin.sum_univ_zero, zero_pow (by decide : 2 ≠ 0), average_const]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let b := a ∘ i.succAbove
    rw [average_insert i a (fun x => x ^ 2), Fin.sum_univ_succAbove _ i]
    change signAverage (fun ε => ((a i + signSum b ε) ^ 2 +
      (-a i + signSum b ε) ^ 2) / 2) = (a i) ^ 2 + ∑ j, (b j) ^ 2
    have h : ∀ ε, ((a i + signSum b ε) ^ 2 + (-a i + signSum b ε) ^ 2) / 2 =
        (a i) ^ 2 + signSum b ε ^ 2 := by
      intro ε
      ring
    simp_rw [h, average_add, average_const, ih b]

private theorem fourth_moment {n : ℕ} (a : Fin n → ℝ) :
    signAverage (fun ε => signSum a ε ^ 4) =
      3 * (∑ i, (a i) ^ 2) ^ 2 - 2 * ∑ i, (a i) ^ 4 := by
  induction n with
  | zero =>
    simp only [signSum, Fin.sum_univ_zero, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), average_const, mul_zero, sub_zero]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let b := a ∘ i.succAbove
    rw [average_insert i a (fun x => x ^ 4),
      Fin.sum_univ_succAbove (fun j => (a j) ^ 2) i,
      Fin.sum_univ_succAbove (fun j => (a j) ^ 4) i]
    change signAverage (fun ε => ((a i + signSum b ε) ^ 4 +
      (-a i + signSum b ε) ^ 4) / 2) =
        3 * ((a i) ^ 2 + ∑ j, (b j) ^ 2) ^ 2 - 2 * ((a i) ^ 4 + ∑ j, (b j) ^ 4)
    have h : ∀ ε, ((a i + signSum b ε) ^ 4 + (-a i + signSum b ε) ^ 4) / 2 =
        (a i) ^ 4 + (6 * (a i) ^ 2) * signSum b ε ^ 2 + signSum b ε ^ 4 := by
      intro ε
      ring
    simp_rw [h, average_add, average_const, average_mul, second_moment b, ih b]
    ring

private noncomputable def inside (r x : ℝ) : ℝ :=
  if |x| ≤ r then 1 else 0

private theorem inside_nonneg (r x : ℝ) : 0 ≤ inside r x := by
  unfold inside
  split <;> norm_num

private theorem average_shift_sign_flip {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) :
    signAverage (fun ε => f (- signSum a ε)) = signAverage (fun ε => f (signSum a ε)) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε i => !(ε i)
      invFun := fun ε i => !(ε i)
      left_inv := fun ε => by funext i; simp
      right_inv := fun ε => by funext i; simp }
  unfold signAverage
  congr 1
  apply Fintype.sum_equiv e
  intro ε
  congr 1
  unfold signSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : ε i <;> simp [e, h]

private theorem inside_shift_pair (x y : ℝ) (hx : |x| ≤ 1) :
    inside (1 + |x|) y ≤ inside 1 (x + y) + inside 1 (x - y) := by
  by_cases hy : |y| ≤ 1 + |x|
  · have hx' := abs_le.mp hx
    have hone : |x + y| ≤ 1 ∨ |x - y| ≤ 1 := by
      rcases le_total 0 x with hxz | hxz <;> rcases le_total 0 y with hyz | hyz
      · rw [abs_of_nonneg hxz, abs_of_nonneg hyz] at hy
        exact Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_of_nonneg hxz, abs_of_nonpos hyz] at hy
        exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_of_nonpos hxz, abs_of_nonneg hyz] at hy
        exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_of_nonpos hxz, abs_of_nonpos hyz] at hy
        exact Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hleft : inside (1 + |x|) y = 1 := ite_eq_left hy
    rw [hleft]
    rcases hone with h | h
    · have hh : inside 1 (x + y) = 1 := ite_eq_left h
      rw [hh]
      linarith only [inside_nonneg 1 (x - y)]
    · have hh : inside 1 (x - y) = 1 := ite_eq_left h
      rw [hh]
      linarith only [inside_nonneg 1 (x + y)]
  · have hh : inside (1 + |x|) y = 0 := ite_eq_right hy
    rw [hh]
    exact add_nonneg (inside_nonneg _ _) (inside_nonneg _ _)

private theorem average_shift_lower {n : ℕ} (a : Fin n → ℝ) (x : ℝ) (hx : |x| ≤ 1) :
    signAverage (fun ε => inside (1 + |x|) (signSum a ε)) ≤
      2 * signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  have h := average_mono (fun ε => inside_shift_pair x (signSum a ε) hx)
  rw [average_add] at h
  have hflip := average_shift_sign_flip a (fun y => inside 1 (x + y))
  change signAverage (fun ε => inside 1 (x + -signSum a ε)) = _ at hflip
  simp only [← sub_eq_add_neg] at hflip
  rw [hflip, ← two_mul] at h
  exact h

private theorem average_shift_of_tail_support {n : ℕ} (a : Fin n → ℝ) (x : ℝ)
    (hx : |x| ≤ 1) (hs : ∀ ε, |signSum a ε| ≤ 1 + |x|) :
    (1 / 2 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  have h := average_shift_lower a x hx
  have hfull : (fun ε => inside (1 + |x|) (signSum a ε)) = fun _ => 1 := by
    funext ε
    exact ite_eq_left (hs ε)
  rw [hfull, average_const] at h
  linarith only [h]

/-- Boppana–Holzman's fourth-moment estimate for a shifted Rademacher sum. -/
private theorem average_shift_of_small_variance {n : ℕ} (a : Fin n → ℝ) (x : ℝ)
    (hx : |x| ≤ 1) (hv : (∑ i, (a i) ^ 2) ≤ (2 / 7 : ℝ) * (1 + |x|) ^ 2) :
    (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  let r := 1 + |x|
  have hr : 0 < r := by dsimp [r]; positivity
  let v : ℝ := ∑ i, (a i) ^ 2
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hm4 : signAverage (fun ε => signSum a ε ^ 4) ≤ (12 / 49 : ℝ) * r ^ 4 := by
    have hs := (sq_le_sq₀ hv0 (by positivity : 0 ≤ (2 / 7 : ℝ) * r ^ 2)).mpr hv
    have hpow : 0 ≤ ∑ i, (a i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    rw [fourth_moment a]
    change 3 * v ^ 2 - 2 * ∑ i, (a i) ^ 4 ≤ _
    nlinarith only [hs, hpow]
  have hpoint (y : ℝ) : r ^ 4 + (-r ^ 4) * inside r y ≤ y ^ 4 := by
    by_cases hy : |y| ≤ r
    · have hy' : inside r y = 1 := ite_eq_left hy
      rw [hy', mul_one, add_neg_cancel]
      positivity
    · have hy' : inside r y = 0 := ite_eq_right hy
      rw [hy', mul_zero, add_zero]
      have hpow := pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge hy)) 4
      rwa [← abs_pow, abs_of_nonneg (show 0 ≤ y ^ 4 by positivity)] at hpow
  have hpoly := average_mono (fun ε => hpoint (signSum a ε))
  rw [average_add, average_const, average_mul] at hpoly
  have hscaled : r ^ 4 * (37 / 49 : ℝ) ≤
      r ^ 4 * signAverage (fun ε => inside r (signSum a ε)) := by
    linarith only [hpoly, hm4]
  have hwide := (mul_le_mul_iff_right₀ (pow_pos hr 4)).mp hscaled
  have hshift := average_shift_lower a x hx
  change signAverage (fun ε => inside r (signSum a ε)) ≤ _ at hshift
  linarith only [hwide, hshift]

private theorem average_shift_insert {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (x : ℝ) :
    signAverage (fun ε => inside 1 (x + signSum a ε)) =
      (1 / 2 : ℝ) *
        (signAverage (fun ε => inside 1 (x + a i + signSum (a ∘ i.succAbove) ε)) +
         signAverage (fun ε => inside 1 (x + -a i + signSum (a ∘ i.succAbove) ε))) := by
  rw [average_insert i a (fun y => inside 1 (x + y))]
  simp_rw [← add_assoc, div_eq_mul_inv]
  have h (u v : ℝ) : (u + v) * (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * (u + v) := by ring
  simp_rw [h, average_mul, average_add, one_div, one_mul]

private theorem abs_signed (z : ℝ) (s : Bool) : |(if s then z else -z)| = |z| := by
  cases s <;> simp

private theorem average_shift_one (a : Fin 1 → ℝ) (x : ℝ)
    (hx : |x| ≤ 1) (ha : |a 0| ≤ 1) :
    (1 / 2 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  apply average_shift_of_tail_support a x hx
  intro ε
  simp only [signSum, Fin.sum_univ_one, abs_signed]
  linarith only [ha, abs_nonneg x]

private theorem average_shift_two (a : Fin 2 → ℝ) (x : ℝ)
    (hx : |x| ≤ 1) (ha : |a 0| ≤ 1) (hpair : |a 0| + |a 1| ≤ 2 - |a 1|) :
    (1 / 2 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  by_cases hstop : |x| + |a 1| ≤ 1
  · let i := Fin.last 1
    let b := a ∘ i.succAbove
    have ha' : |b 0| ≤ 1 := by simpa [b, i, Fin.succAbove_last] using ha
    change |x| + |a i| ≤ 1 at hstop
    have hp : |x + a i| ≤ 1 := (abs_add_le _ _).trans hstop
    have hm : |x + -a i| ≤ 1 := (abs_add_le _ _).trans (by simpa only [abs_neg] using hstop)
    rw [average_shift_insert i a x]
    linarith only [average_shift_one b (x + a i) hp ha', average_shift_one b (x + -a i) hm ha']
  · apply average_shift_of_tail_support a x hx
    intro ε
    simp only [signSum, Fin.sum_univ_two]
    have ht := abs_add_le (if ε 0 then a 0 else -a 0) (if ε 1 then a 1 else -a 1)
    simp only [abs_signed] at ht
    exact ht.trans (by linarith only [hpair, lt_of_not_ge hstop])

/-- The last two coefficients to be revealed are stored at positions zero and one.
Revealing any other sign either advances the induction or invokes the fourth-moment bound. -/
private theorem average_shift_remaining (n : ℕ) (a : Fin (n + 2) → ℝ) (x d : ℝ)
    (hx : |x| ≤ 1) (hd : 0 ≤ d)
    (hv : (∑ i, (a i) ^ 2) ≤ 1 - 2 * d ^ 2)
    (ha : |a 0| ≤ 1) (hpair : |a 0| + |a 1| ≤ 2 - |a 1|)
    (hsmall : ∀ i : Fin (n + 2), 2 ≤ i.val → |a i| ≤ d) :
    (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum a ε)) := by
  induction n generalizing x with
  | zero =>
    exact (by norm_num : (37 / 98 : ℝ) ≤ 1 / 2).trans (average_shift_two a x hx ha hpair)
  | succ n ih =>
    let i : Fin (n + 2 + 1) := Fin.last (n + 2)
    let b : Fin (n + 2) → ℝ := a ∘ i.succAbove
    have hi : |a i| ≤ d := hsmall i (by simp [i])
    by_cases hstop : |x| + |a i| ≤ 1
    · have hb0 : b 0 = a 0 := by
        simp [b, i, Fin.succAbove_last]
      have hb1 : b 1 = a 1 := by
        apply congrArg a
        simp only [i, Fin.succAbove_last]
        apply Fin.ext
        norm_num [Fin.val_one]
      have hsmall' (j : Fin (n + 2)) (hj : 2 ≤ j.val) : |b j| ≤ d := by
        have hj' : 2 ≤ (i.succAbove j).val := by simpa [i, Fin.succAbove_last] using hj
        exact hsmall _ hj'
      rw [Fin.sum_univ_succAbove (fun j => (a j) ^ 2) i] at hv
      have hv' : (∑ j, (b j) ^ 2) ≤ 1 - 2 * d ^ 2 := by
        change (a i) ^ 2 + (∑ j, (b j) ^ 2) ≤ 1 - 2 * d ^ 2 at hv
        linarith only [hv, sq_nonneg (a i)]
      have hpair' : |b 0| + |b 1| ≤ 2 - |b 1| := by simpa only [hb0, hb1] using hpair
      have hp : |x + a i| ≤ 1 := (abs_add_le _ _).trans hstop
      have hm : |x + -a i| ≤ 1 := (abs_add_le _ _).trans (by simpa only [abs_neg] using hstop)
      rw [average_shift_insert i a x]
      have hass : |b 0| ≤ 1 := by simpa only [hb0] using ha
      linarith only [ih b (x + a i) hp hv' hass hpair' hsmall',
        ih b (x + -a i) hm hv' hass hpair' hsmall']
    · have ht : 1 - |x| ≤ d := by linarith only [lt_of_not_ge hstop, hi]
      have hsq := (sq_le_sq₀ (sub_nonneg.mpr hx) hd).mpr ht
      have hnorm : 1 - 2 * (1 - |x|) ^ 2 ≤ (2 / 7 : ℝ) * (1 + |x|) ^ 2 := by
        nlinarith only [sq_nonneg (4 * |x| - 3)]
      exact average_shift_of_small_variance a x hx (by linarith only [hv, hsq, hnorm])

private theorem average_permute {n : ℕ} (a : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (f : ℝ → ℝ) :
    signAverage (fun ε => f (signSum (a ∘ e) ε)) =
      signAverage (fun ε => f (signSum a ε)) := by
  unfold signAverage
  congr 1
  apply Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Bool) e)
  intro ε
  congr 1
  unfold signSum
  apply Fintype.sum_equiv e
  intro j
  simp only [Function.comp_apply, Equiv.piCongrLeft_apply_apply]

private theorem abs_ordered_start {n : ℕ} (a : Fin (n + 4) → ℝ)
    (ha : (∑ i, (a i) ^ 2) ≤ 1) (hsort : Antitone fun i => |a i|) :
    (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (signSum a ε)) := by
  let i : Fin (n + 4) := 1
  let c : Fin (n + 3) → ℝ := a ∘ i.succAbove
  let j : Fin (n + 3) := 2
  let b : Fin (n + 2) → ℝ := c ∘ j.succAbove
  have hcj : c j = a 3 := by rfl
  have hb0 : b 0 = a 0 := by rfl
  have hb1 : b 1 = a 2 := by rfl
  have h21 : |a 2| ≤ |a 1| := hsort (show (1 : Fin (n + 4)) ≤ 2 by
    change (1 : ℕ) ≤ 2
    omega)
  have h32 : |a 3| ≤ |a 2| := hsort (show (2 : Fin (n + 4)) ≤ 3 by
    change (2 : ℕ) ≤ 3
    omega)
  have h10 : |a 1| ≤ |a 0| := hsort (show (0 : Fin (n + 4)) ≤ 1 by
    change (0 : ℕ) ≤ 1
    omega)
  let four : Finset (Fin (n + 4)) := {0, 1, 2, 3}
  have distinct (u v : Fin (n + 4)) (h : u.val ≠ v.val) : u ≠ v :=
    fun huv => h (congrArg Fin.val huv)
  have h01 := distinct 0 1 (show (0 : ℕ) ≠ 1 by decide)
  have h02 := distinct 0 2 (show (0 : ℕ) ≠ 2 by decide)
  have h03 := distinct 0 3 (show (0 : ℕ) ≠ 3 by decide)
  have h12 := distinct 1 2 (show (1 : ℕ) ≠ 2 by decide)
  have h13 := distinct 1 3 (show (1 : ℕ) ≠ 3 by decide)
  have h23 := distinct 2 3 (show (2 : ℕ) ≠ 3 by decide)
  have hs4 := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (a i) ^ 2)
    (Finset.subset_univ four) (fun i _ _ => sq_nonneg (a i))).trans ha
  have h4 : (a 0) ^ 2 + ((a 1) ^ 2 + ((a 2) ^ 2 + (a 3) ^ 2)) ≤ 1 := by
    simpa [four, Finset.sum_insert, h01, h02, h03, h12, h13, h23] using hs4
  have hsum : |a 0| + |a 1| + |a 2| + |a 3| ≤ 2 := by
    have hs0 := sq_nonneg (|a 0| - 1 / 2)
    have hs1 := sq_nonneg (|a 1| - 1 / 2)
    have hs2 := sq_nonneg (|a 2| - 1 / 2)
    have hs3 := sq_nonneg (|a 3| - 1 / 2)
    nlinarith only [h4, hs0, hs1, hs2, hs3,
      sq_abs (a 0), sq_abs (a 1), sq_abs (a 2), sq_abs (a 3)]
  have hstart : |a 1| + |a 3| ≤ 1 := by linarith only [hsum, h10, h32]
  have hbound0 : |a 0| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [sq_abs]
    nlinarith only [h4, sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
  have hlast : |b 0| + |b 1| ≤ 2 - |b 1| := by
    rw [hb0, hb1]
    linarith only [hsum, h21, abs_nonneg (a 3)]
  have hsmall (k : Fin (n + 2)) (hk : 2 ≤ k.val) : |b k| ≤ |a 3| := by
    have he₁ : j.succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ (by
      change 2 ≤ k.val
      exact hk)
    have he₂ : i.succAbove (j.succAbove k) = (j.succAbove k).succ :=
      Fin.succAbove_of_le_castSucc _ _ (by
        rw [he₁]
        change 1 ≤ k.val + 1
        omega)
    apply hsort
    rw [he₂, he₁]
    change 3 ≤ (k.val + 1) + 1
    omega
  have hv : (∑ k, (b k) ^ 2) ≤ 1 - 2 * |a 3| ^ 2 := by
    rw [Fin.sum_univ_succAbove (fun k => (a k) ^ 2) i] at ha
    change (a 1) ^ 2 + (∑ k, (c k) ^ 2) ≤ 1 at ha
    rw [Fin.sum_univ_succAbove (fun k => (c k) ^ 2) j, hcj] at ha
    change (a 1) ^ 2 + ((a 3) ^ 2 + ∑ k, (b k) ^ 2) ≤ 1 at ha
    have hsq := (sq_le_sq₀ (abs_nonneg (a 3)) (abs_nonneg (a 1))).mpr (h32.trans h21)
    rw [sq_abs, sq_abs] at hsq
    rw [sq_abs]
    linarith only [ha, hsq]
  have hstem (x : ℝ) (hx : |x| ≤ |a 1|) :
      (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (x + signSum c ε)) := by
    rw [average_shift_insert j c x]
    have hp : |x + c j| ≤ 1 := (abs_add_le _ _).trans (by
      rw [hcj]
      linarith only [hx, hstart])
    have hm : |x + -c j| ≤ 1 := (abs_add_le _ _).trans (by
      rw [abs_neg, hcj]
      linarith only [hx, hstart])
    have hhead : |b 0| ≤ 1 := by rwa [hb0]
    linarith only [average_shift_remaining n b (x + c j) |a 3| hp (abs_nonneg _) hv hhead hlast hsmall,
      average_shift_remaining n b (x + -c j) |a 3| hm (abs_nonneg _) hv hhead hlast hsmall]
  have hsplit := average_shift_insert i a 0
  simp only [zero_add] at hsplit
  rw [hsplit]
  have hp : |a i| ≤ |a 1| := le_rfl
  have hm : |-a i| ≤ |a 1| := by simpa only [abs_neg] using hp
  linarith only [hstem (a i) hp, hstem (-a i) hm]

private theorem average_inside_at_least_four {n : ℕ} (a : Fin (n + 4) → ℝ)
    (ha : (∑ i, (a i) ^ 2) ≤ 1) :
    (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (signSum a ε)) := by
  let e := Tuple.sortDesc (fun i => |a i|)
  let b := a ∘ e
  have hsort : Antitone (fun i => |b i|) := Tuple.antitone_sortDesc (fun i => |a i|)
  have henergy : (∑ i, (b i) ^ 2) = ∑ i, (a i) ^ 2 := by
    apply Fintype.sum_equiv e
    intro j
    rfl
  have h := abs_ordered_start b (henergy.trans_le ha) hsort
  change (37 / 98 : ℝ) ≤ signAverage (fun ε => inside 1 (signSum (a ∘ e) ε)) at h
  rwa [average_permute a e (inside 1)] at h

private theorem average_zero_cons {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) :
    signAverage (fun ε => f (signSum (Fin.cons 0 a) ε)) =
      signAverage (fun ε => f (signSum a ε)) := by
  rw [average_insert 0 (Fin.cons 0 a) f]
  simp only [Fin.cons_zero, Fin.succAbove_zero, Function.comp_def, Fin.cons_succ,
    neg_zero, zero_add]
  congr 1
  funext ε
  ring

/-- The constant 37/98 is from Boppana and Holzman, Theorem 2 of
https://arxiv.org/abs/1704.00350. The proof applies their stopping rule inductively
to the remaining independent signs. -/
theorem target_bound : TomaszewskiUnitStddevProbFloor (37 / 98) := by
  refine ⟨by norm_num, ?_⟩
  intro n a ha
  let b : Fin (n + 4) → ℝ := Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 a)))
  have hb : (∑ i, (b i) ^ 2) ≤ 1 := by
    simpa only [b, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      zero_pow (by decide : 2 ≠ 0), zero_add] using ha
  have h := average_inside_at_least_four b hb
  simp only [b, average_zero_cons] at h
  simp only [signAverage, inside, Finset.sum_boole] at h
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp h

#print axioms target_bound

end SharpBounds
