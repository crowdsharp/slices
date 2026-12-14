import LittlewoodDiophantineDag.Specs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace LittlewoodDiophantineDag.AffineDependentLineLittlewoodEliminator


theorem affine_dependent_littlewood_ok : LittlewoodDiophantineDag.Specs.AffineDependentLineLittlewoodEliminatorSpec := by

  intro approx α m k ε hε
  let Q := ⌈|(m : ℝ)| / ε⌉₊ + 1
  have hQ : 1 ≤ Q := by dsimp [Q]; omega
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hcut : |(m : ℝ)| / ε < (Q : ℝ) := by
    have hc := Nat.le_ceil (|(m : ℝ)| / ε)
    dsimp [Q]
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  obtain ⟨n,a,hn,hnQ,ha⟩ := approx α Q hQ
  refine ⟨n,hn,a,m*a+(n : ℤ)*k,?_⟩
  have he :
      (n : ℝ)*((m : ℝ)*α+(k : ℝ)) - ((m*a+(n : ℤ)*k : ℤ) : ℝ) =
        (m : ℝ)*((n : ℝ)*α-(a : ℝ)) := by push_cast; ring
  let u := |(n : ℝ)*α-(a : ℝ)|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hnQ' : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hnQ
  have hu : u^2 ≤ (1/(Q : ℝ))^2 := pow_le_pow_left₀ hu0 ha 2
  have hsmall : |(m : ℝ)| / (Q : ℝ) < ε := by
    apply (div_lt_iff₀ hQr).mpr
    exact (mul_comm (Q : ℝ) ε) ▸ (div_lt_iff₀ hε).mp hcut
  rw [he,abs_mul]
  change (n : ℝ)*u*(|(m : ℝ)| * u) < ε
  calc
    _ = |(m : ℝ)| * ((n : ℝ)*u^2) := by ring
    _ ≤ |(m : ℝ)| * ((Q : ℝ)*(1/(Q : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hnQ' hu (sq_nonneg _) hQr.le) (abs_nonneg _)
    _ = |(m : ℝ)| / (Q : ℝ) := by field_simp
    _ < ε := hsmall


end LittlewoodDiophantineDag.AffineDependentLineLittlewoodEliminator
