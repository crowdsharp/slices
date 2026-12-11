/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b34-euler-quartic-mod16-min-summands/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

private theorem quartic_mod16 (n : ℕ) : n ^ 4 % 16 ≤ 1 := by
  rw [Nat.pow_mod]
  have hn := Nat.mod_lt n (by decide : 0 < 16)
  generalize (n % 16) = r at hn ⊢
  interval_cases r <;> decide

private theorem sum_quartic_mod16_le {s : ℕ} (f : Fin s → ℕ) :
    ((∑ i, f i ^ 4) % 16) ≤ s := by
  have he : (∑ i, f i ^ 4) ≡ (∑ i, f i ^ 4 % 16) [MOD 16] :=
    Nat.ModEq.sum fun i _ => (Nat.mod_modEq (f i ^ 4) 16).symm
  unfold Nat.ModEq at he
  rw [he]
  exact (Nat.mod_le _ _).trans (by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin s => f i ^ 4 % 16) (g := fun _ => 1) (fun i _ => quartic_mod16 (f i))))


namespace SharpBounds

/-- 2-Adic Obstruction: Minimum Positive 4th Powers Needed to Represent 15 (mod 16) (`min {s >= 1 : exists x_1..x_s, sum x_i^4 == 15 (mod 16)} = C = 15`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ (s : ℕ) (f : Fin s → ℕ), (s : ℝ) < C → ((Finset.univ.sum (fun i => (f i) ^ 4)) % 16 ≠ 15)) ∧ ∃ (s : ℕ) (f : Fin s → ℕ), (s : ℝ) ≤ C ∧ (Finset.univ.sum (fun i => (f i) ^ 4)) % 16 = 15

theorem target_bound : target_pred (15) := by
  constructor
  · intro s f hsf he
    have hs : s < 15 := by exact_mod_cast hsf
    have h := sum_quartic_mod16_le f
    omega
  · exact ⟨15, fun _ => 1, by norm_num, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
