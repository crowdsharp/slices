import KargerMincutDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace KargerMincutDag.TelescopingContractionProductWitness


theorem telescoping_karger_prod_ok : KargerMincutDag.Specs.TelescopingContractionProductWitnessSpec := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega) _, ih]
    push_cast
    have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ≠ 0 := by linarith
    have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
    rw [show (n : ℝ) + 1 - 1 = n by ring]
    field_simp <;> ring

end KargerMincutDag.TelescopingContractionProductWitness
