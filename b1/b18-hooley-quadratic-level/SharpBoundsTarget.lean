/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B18HooleyQuadraticLevelBound (θ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B18HooleyQuadraticLevelBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b18-hooley-quadratic-level/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hooley / Deshouillers-Iwaniec level of distribution `θ` for
    `n² + 1` in arithmetic progressions: for every `ε > 0`,
    `∑_{d ≤ X^(θ - ε)} |#{n ≤ X : d ∣ (n² + 1)} - ρ(d) X / d| ≪ X / (log X)^2` (`θ = 1/2`). -/
def B18HooleyQuadraticLevelBound (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
    (∑ d ∈ Finset.Icc 1 (Nat.floor ((X : ℝ) ^ (θ - ε))),
      let ρd : ℕ := ((Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)).card
      let cnt : ℕ := ((Finset.Icc 1 X).filter (fun n => d ∣ (n ^ 2 + 1))).card
      |(cnt : ℝ) - (ρd : ℝ) * (X : ℝ) / (d : ℝ)|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

private theorem individual_residue_error (X d r : ℕ) (hd : 0 < d) :
    |(((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD d])).card : ℝ) -
      (X : ℝ) / d| ≤ 1 := by
  have hInterval : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hInterval]
  have h := Nat.Ioc_filter_modEq_card 0 X hd r
  simp only [← Rat.floor_cast (α := ℝ), Rat.cast_div, Rat.cast_sub,
    Rat.cast_natCast, Nat.cast_zero, zero_sub] at h
  let u : ℝ := ((X : ℝ) - r) / d
  let v : ℝ := (-(r : ℝ)) / d
  change ((((Finset.Ioc 0 X).filter (fun n => n ≡ r [MOD d])).card : ℕ) : ℤ) =
    max (⌊u⌋ - ⌊v⌋) 0 at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hvu : v ≤ u := by
    apply div_le_div_of_nonneg_right _ hd'.le
    have hn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    linarith
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hvu))] at h
  have hreal : (((Finset.Ioc 0 X).filter (fun n => n ≡ r [MOD d])).card : ℝ) =
      (⌊u⌋ : ℝ) - (⌊v⌋ : ℝ) := by exact_mod_cast h
  have huv : u - v = (X : ℝ) / d := by
    dsimp only [u, v]
    rw [← sub_div]
    congr 1
    ring
  rw [hreal, ← huv]
  apply abs_le.mpr
  constructor <;>
    linarith [Int.floor_le u, Int.lt_floor_add_one u, Int.floor_le v, Int.lt_floor_add_one v]

private theorem modulus_error (X d : ℕ) (hd : 0 < d) :
    |(((Finset.Icc 1 X).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
      (((Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)).card : ℝ) * X / d| ≤ d := by
  let R := (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)
  let S := Finset.Icc 1 X
  let F (v : ℕ) := (S.filter (fun n => n % d = v)).card
  have hcard := Finset.sum_card_fiberwise_eq_card_filter S R (fun n => n % d)
  have hfilter : S.filter (fun n => n % d ∈ R) = S.filter (fun n => d ∣ n ^ 2 + 1) := by
    ext n
    have he : ((n % d) ^ 2 + 1) % d = (n ^ 2 + 1) % d :=
      ((Nat.mod_modEq n d).pow 2).add_right 1
    simp only [R, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hd,
      true_and, he, Nat.dvd_iff_mod_eq_zero]
  rw [hfilter] at hcard
  change (∑ v ∈ R, F v) = _ at hcard
  have hconst : (∑ _ ∈ R, (X : ℝ) / (d : ℝ)) = (R.card : ℝ) * X / d := by
    simp [nsmul_eq_mul, mul_div_assoc]
  change |((S.filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
    (R.card : ℝ) * X / d| ≤ d
  rw [← hcard, Nat.cast_sum, ← hconst, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ R, |(F v : ℝ) - (X : ℝ) / d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ R, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      have hv' : v < d := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hf : S.filter (fun n => n % d = v) = S.filter (fun n => n ≡ v [MOD d]) := by
        ext n
        simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hv']
      simpa only [F, hf, S] using individual_residue_error X d v hd
    _ = (R.card : ℝ) := by simp
    _ ≤ (d : ℝ) := by
      have h := Finset.card_filter_le (s := Finset.range d) (p := fun r => (r ^ 2 + 1) % d = 0)
      have hR : R.card ≤ d := by simpa only [R, Finset.card_range] using h
      exact_mod_cast hR

theorem target_bound : B18HooleyQuadraticLevelBound (1 / 2) := by
  intro ε hε
  let δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨1 / δ ^ 2, by positivity, ?_⟩
  intro X hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxgt : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0 : ℝ) < X := lt_trans zero_lt_one hxgt
  have hlog0 : 0 < Real.log (X : ℝ) := Real.log_pos hxgt
  let D := Nat.floor ((X : ℝ) ^ ((1 / 2 : ℝ) - ε))
  let y := (X : ℝ) ^ ((1 / 2 : ℝ) - δ)
  have hDy : (D : ℝ) ≤ y := by
    apply (Nat.floor_le (by positivity)).trans
    exact Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left _ _) _)
  have hlog : Real.log (X : ℝ) ≤ (X : ℝ) ^ δ / δ := by
    apply (le_div_iff₀ hδ).2
    rw [mul_comm, ← Real.log_rpow hx0]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)]
  have hsum :
      (∑ d ∈ Finset.Icc 1 D,
        |(((Finset.Icc 1 X).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
          (((Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)).card : ℝ) * X / d|)
        ≤ y ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 D, (D : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hd
        exact (modulus_error X d (by omega)).trans (by exact_mod_cast hu)
      _ = (D : ℝ) ^ 2 := by simp [Nat.card_Icc, nsmul_eq_mul, pow_two]
      _ ≤ y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDy 2
  change (∑ d ∈ Finset.Icc 1 D,
    |(((Finset.Icc 1 X).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
      (((Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)).card : ℝ) * X / d|)
    ≤ (1 / δ ^ 2) * X / (Real.log (X : ℝ)) ^ 2
  apply (le_div_iff₀ (pow_pos hlog0 2)).2
  have hy : 0 ≤ y := by positivity
  calc
    _ ≤ y ^ 2 * Real.log (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ ≤ (y * ((X : ℝ) ^ δ / δ)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0.le hlog 2) (sq_nonneg y)
    _ = (1 / δ ^ 2) * X := by
      rw [← mul_div_assoc, show y * (X : ℝ) ^ δ = (X : ℝ) ^ (1 / 2 : ℝ) by
        unfold y
        rw [← Real.rpow_add hx0, sub_add_cancel]]
      rw [div_pow, ← Real.rpow_mul_natCast hx0.le]
      norm_num; ring

#print axioms target_bound

end SharpBounds
