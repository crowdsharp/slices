import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b34-congruent-elliptic-torsion-order-4/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- 2-Torsion Subgroup Size #E_n(ℚ)[2] of the Congruent-Number Elliptic Curve y² = x³ − n²x (`#{x in Q : x^3 - n^2 * x = 0} + 1 = C = 4  for every integer n >= 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 + (({0, (n : ℤ), -(n : ℤ)} : Finset ℤ).filter (fun x => x ^ 3 - (n : ℤ) ^ 2 * x = 0)).card : ℝ) = C

theorem target_bound : target_pred (4) := by
  intro n hn
  have hp : 0 < (n : ℤ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have hfilter : (({0, (n : ℤ), -(n : ℤ)} : Finset ℤ).filter
      (fun x => x^3 - (n : ℤ)^2*x = 0)) = {0, (n : ℤ), -(n : ℤ)} := by
    apply Finset.filter_true_of_mem
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> ring
  have h0 : (0 : ℤ) ∉ ({(n : ℤ), -(n : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have h1 : (n : ℤ) ∉ ({-(n : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [hfilter, Finset.card_insert_of_notMem h0,
    Finset.card_insert_of_notMem h1, Finset.card_singleton]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
