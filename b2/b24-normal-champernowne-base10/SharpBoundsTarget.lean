/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24NormalChampernowneBase10Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24NormalChampernowneBase10Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b24-normal-champernowne-base10/ (exclude .lake/) -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: any real number whose base-10 digit sequence contains arbitrarily
    long runs of zeros followed by a nonzero digit (like Champernowne's `C₁₀`) is irrational (`C = 1`). -/
def B24NormalChampernowneBase10Bound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ (x : ℝ),
    (∀ k : ℕ, ∃ n : ℕ, 0 < Int.fract (x * (10 : ℝ) ^ n) ∧
      Int.fract (x * (10 : ℝ) ^ n) < ((10 : ℝ) ^ k)⁻¹) →
    Irrational x

theorem target_bound : B24NormalChampernowneBase10Bound 1 := by
  refine ⟨rfl,?_⟩
  intro x hx
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have hbReal : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hpos : 0 < |(b:ℝ)| := abs_pos.mpr hbReal
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |(b:ℝ)| (by norm_num : (1:ℝ)<10)
  obtain ⟨n,hlo,hhi⟩ := hx k
  let y := x*10^n
  let j : ℤ := a*(10:ℤ)^n-b*⌊y⌋
  have hj : (j:ℝ) = (b:ℝ)* Int.fract y := by
    dsimp [j,y]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.fract]
    have hz : (b:ℝ)*(x*10^n) = (a:ℝ)*10^n := by
      rw [he]
      field_simp [hbReal]
    linarith only [hz, mul_sub (b:ℝ) (x*10^n) (⌊x*10^n⌋:ℤ)]
  have he' : |(j:ℝ)| = |(b:ℝ)| * Int.fract y := by
    rw [hj,abs_mul,abs_of_pos hlo]
  have hjPos : 0 < |(j:ℝ)| := by rw [he']; exact mul_pos hpos hlo
  have hInt : 0 < |j| := by exact_mod_cast hjPos
  have hMin : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by omega)
  have hp : (0:ℝ) < 10^k := pow_pos (by norm_num) _
  have hMax : |(j:ℝ)| < 1 := by
    rw [he']
    calc
      _ < |(b:ℝ)| *((10:ℝ)^k)⁻¹ := mul_lt_mul_of_pos_left hhi hpos
      _ < (10:ℝ)^k*((10:ℝ)^k)⁻¹ := mul_lt_mul_of_pos_right hk (inv_pos.mpr hp)
      _ = _ := mul_inv_cancel₀ hp.ne'
  exact (not_lt_of_ge hMin) hMax

#print axioms target_bound

end SharpBounds
