import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Soundness of the floor/ceiling arithmetic used by the Python DFS certificates.
This module proves the rounding rules, not completeness of the DFS enumeration.
-/
namespace BrunTitchmarsh
open Finset

def roundDown (scale numerator denominator : ℕ) : ℕ := scale * numerator / denominator

def roundUp (scale numerator denominator : ℕ) : ℕ :=
  (scale * numerator + denominator - 1) / denominator

theorem roundDown_sound {S n d : ℕ} (hS : 0 < S) (hd : 0 < d) :
    (roundDown S n d : ℝ) / S ≤ (n : ℝ) / d := by
  have h := Nat.div_mul_le_self (S * n) d
  have h' : ((S * n / d : ℕ) : ℝ) * (d : ℝ) ≤ (S : ℝ) * n := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < S) (by positivity : (0 : ℝ) < d)]
  simpa only [roundDown, mul_comm] using h'

theorem numerator_le_roundUp_mul {S n d : ℕ} (hd : 0 < d) :
    S * n ≤ roundUp S n d * d := by
  have h := Nat.lt_div_mul_add (a := S * n + d - 1) hd
  unfold roundUp
  omega

theorem roundUp_sound {S n d : ℕ} (hS : 0 < S) (hd : 0 < d) :
    (n : ℝ) / d ≤ (roundUp S n d : ℝ) / S := by
  have h := numerator_le_roundUp_mul (S := S) (n := n) hd
  have h' : (S : ℝ) * n ≤ (roundUp S n d : ℝ) * d := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < d) (by positivity : (0 : ℝ) < S)]
  simpa only [mul_comm] using h'

theorem sum_roundDown_sound {ι : Type*} (s : Finset ι) (n d : ι → ℕ) {S : ℕ}
    (hS : 0 < S) (hd : ∀ i ∈ s, 0 < d i) :
    ((∑ i ∈ s, roundDown S (n i) (d i) : ℕ) : ℝ) / S ≤
      ∑ i ∈ s, (n i : ℝ) / d i := by
  push_cast
  rw [Finset.sum_div]
  exact sum_le_sum (fun i hi => roundDown_sound hS (hd i hi))

theorem sum_roundUp_sound {ι : Type*} (s : Finset ι) (n d : ι → ℕ) {S : ℕ}
    (hS : 0 < S) (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, (n i : ℝ) / d i) ≤
      ((∑ i ∈ s, roundUp S (n i) (d i) : ℕ) : ℝ) / S := by
  push_cast
  rw [Finset.sum_div]
  exact sum_le_sum (fun i hi => roundUp_sound hS (hd i hi))

end BrunTitchmarsh
