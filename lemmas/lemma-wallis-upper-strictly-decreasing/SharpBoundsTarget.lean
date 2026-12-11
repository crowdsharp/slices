/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_wallis_upper_strictly_decreasing_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_wallis_upper_strictly_decreasing_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-wallis-upper-strictly-decreasing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-wallis-upper-strictly-decreasing/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wallis Upper Envelope Strict Decrease (U_{n+1} / U_n = (4n(n+1) + 0) / ... = (2n(2n+3)(2n+2)) / ((2n+1)²(2n+2)) < 1) (`lemma-wallis-upper-strictly-decreasing`): Proves the crisp rational step ratio U_{n+1} / U_n = (4n² + 4n) / (4n² + 4n + 1) < 1, showing the upper Wallis bracket U_n = ((2n + 1)/(2n)) W_n strictly decreases for every n ≥ 1! -/
def lemma_wallis_upper_strictly_decreasing_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let fn := (n : ℝ)
    ((2 * fn + 3) / (2 * fn + 2)) * ((4 * (fn + 1) ^ 2) / (4 * (fn + 1) ^ 2 - 1)) <
      (2 * fn + 1) / (2 * fn)


private theorem wallisUpperStep {x : ℝ} (hx : 0 < x) :
    ((2 * x + 3) / (2 * x + 2)) * ((4 * (x + 1) ^ 2) / (4 * (x + 1) ^ 2 - 1)) <
      (2 * x + 1) / (2 * x) := by
  have h1 : 0 < 2 * x + 1 := by positivity
  have h2 : 0 < 2 * x + 2 := by positivity
  have h3 : 0 < 2 * x + 3 := by positivity
  have hp : 0 < 2 * x := by positivity
  have hfactor : 4 * (x + 1) ^ 2 - 1 = (2 * x + 1) * (2 * x + 3) := by ring
  rw [hfactor]
  calc
    _ = (2 * x + 2) / (2 * x + 1) := by
      field_simp [h1.ne', h2.ne', h3.ne']
      ring
    _ < _ := by
      apply (div_lt_div_iff₀ h1 hp).2
      nlinarith

theorem target_lemma : lemma_wallis_upper_strictly_decreasing_spec := by
  intro n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  exact wallisUpperStep hn'

#print axioms target_lemma

end CrowdSharp.Lemmas
