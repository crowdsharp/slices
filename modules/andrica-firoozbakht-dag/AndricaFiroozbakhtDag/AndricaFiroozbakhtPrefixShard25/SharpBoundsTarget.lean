import AndricaFiroozbakhtDag.Specs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring.Basic

namespace AndricaFiroozbakhtDag.AndricaFiroozbakhtPrefixShard25

open Specs

private theorem andrica_of_sq {p q : ℕ} (h : ((q : ℝ) - p - 1) ^ 2 < 4 * (p : ℝ)) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 := by
  have hp := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hp0 := Real.sqrt_nonneg (p : ℝ)
  have hq0 := Real.sqrt_nonneg (q : ℝ)
  have hsq : |(q : ℝ) - p - 1| ^ 2 < (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [sq_abs]
    nlinarith only [h, hp]
  have hab := (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hp0)).mp hsq
  have hsum : (q : ℝ) < (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    have hle := le_abs_self ((q : ℝ) - p - 1)
    nlinarith only [hab, hle, hp]
  have hroot : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + 1 :=
    (sq_lt_sq₀ hq0 (add_nonneg hp0 zero_le_one)).mp (hq.symm ▸ hsum)
  linarith only [hroot]

private theorem firoozbakht_of_pow {n p q : ℕ} (hn : 1 ≤ n) (hpq : q ^ n < p ^ (n + 1)) :
    ((q : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) <
      ((p : ℝ) ^ ((1 : ℝ) / (n : ℝ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsR : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hq := Nat.cast_nonneg (α := ℝ) q
  have hp := Nat.cast_nonneg (α := ℝ) p
  let k : ℝ := (n : ℝ) * ((n + 1 : ℕ) : ℝ)
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hq _) (Real.rpow_nonneg hp _)
    (z := k) (mul_pos hnR hsR)).mp
  rw [← Real.rpow_mul hq, ← Real.rpow_mul hp]
  have h₁ : (1 / ((n + 1 : ℕ) : ℝ)) * k = (n : ℝ) := by
    dsimp [k]
    field_simp [hsR.ne']
  have h₂ : (1 / (n : ℝ)) * k = ((n + 1 : ℕ) : ℝ) := by
    dsimp [k]
    field_simp [hnR.ne']
  rw [h₁, h₂, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hpq

private theorem nth_at (p i : ℕ) (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hi]
  exact Nat.nth_count hp

section
set_option maxRecDepth 2048

private theorem p0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_at 2 0 (by norm_num) (by decide)
private theorem p1 : Nat.nth Nat.Prime 1 = 3 :=
  nth_at 3 1 (by norm_num) (by decide)
private theorem p2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_at 5 2 (by norm_num) (by decide)
private theorem p3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_at 7 3 (by norm_num) (by decide)
private theorem p4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_at 11 4 (by norm_num) (by decide)
private theorem p5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_at 13 5 (by norm_num) (by decide)
private theorem p6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_at 17 6 (by norm_num) (by decide)
private theorem p7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_at 19 7 (by norm_num) (by decide)
private theorem p8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_at 23 8 (by norm_num) (by decide)
private theorem p9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_at 29 9 (by norm_num) (by decide)
private theorem p10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_at 31 10 (by norm_num) (by decide)
private theorem p11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_at 37 11 (by norm_num) (by decide)
private theorem p12 : Nat.nth Nat.Prime 12 = 41 :=
  nth_at 41 12 (by norm_num) (by decide)
private theorem p13 : Nat.nth Nat.Prime 13 = 43 :=
  nth_at 43 13 (by norm_num) (by decide)
private theorem p14 : Nat.nth Nat.Prime 14 = 47 :=
  nth_at 47 14 (by norm_num) (by decide)
private theorem p15 : Nat.nth Nat.Prime 15 = 53 :=
  nth_at 53 15 (by norm_num) (by decide)
private theorem p16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_at 59 16 (by norm_num) (by decide)
private theorem p17 : Nat.nth Nat.Prime 17 = 61 :=
  nth_at 61 17 (by norm_num) (by decide)
private theorem p18 : Nat.nth Nat.Prime 18 = 67 :=
  nth_at 67 18 (by norm_num) (by decide)
private theorem p19 : Nat.nth Nat.Prime 19 = 71 :=
  nth_at 71 19 (by norm_num) (by decide)
private theorem p20 : Nat.nth Nat.Prime 20 = 73 :=
  nth_at 73 20 (by norm_num) (by decide)
private theorem p21 : Nat.nth Nat.Prime 21 = 79 :=
  nth_at 79 21 (by norm_num) (by decide)
private theorem p22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_at 83 22 (by norm_num) (by decide)
private theorem p23 : Nat.nth Nat.Prime 23 = 89 :=
  nth_at 89 23 (by norm_num) (by decide)
private theorem p24 : Nat.nth Nat.Prime 24 = 97 :=
  nth_at 97 24 (by norm_num) (by decide)
private theorem p25 : Nat.nth Nat.Prime 25 = 101 :=
  nth_at 101 25 (by norm_num) (by decide)

end

theorem andrica_firoozbakht_25_ok : AndricaFiroozbakhtPrefixShard25Spec := by
  intro n h₁ h₂
  interval_cases n <;> simp only [Nat.reduceSub, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25] <;>
    constructor
  all_goals first
    | exact andrica_of_sq (by norm_num)
    | exact firoozbakht_of_pow (by norm_num) (by norm_num)

#print axioms andrica_firoozbakht_25_ok

end AndricaFiroozbakhtDag.AndricaFiroozbakhtPrefixShard25
