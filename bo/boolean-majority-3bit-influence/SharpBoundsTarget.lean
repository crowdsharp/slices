import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BooleanMajority3bitInfluenceBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BooleanMajority3bitInfluenceBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/boolean-majority-3bit-influence/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Bit Majority Total Influence I[Maj₃] on {±1}³ (`boolean-majority-3bit-influence`):
    Exact total Banzhaf influence 3/2 of 3-bit Majority on {0, 1}³. -/
def BooleanMajority3bitInfluenceBound (C : ℝ) : Prop :=
  let maj : (Fin 3 → Bool) → Bool := fun x => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x i = true)).card
  C ≤ ∑ i : Fin 3, ((1 : ℝ) / 8) *
    ((Finset.univ.filter (fun x : (Fin 3 → Bool) => maj x ≠ maj (fun j => if j = i then !(x j) else x j))).card : ℝ)

theorem target_bound : BooleanMajority3bitInfluenceBound (3/2) := by
  let maj : (Fin 3 → Bool) → Bool := fun x => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x i = true)).card
  let flips (i : Fin 3) := Finset.univ.filter
    (fun x : Fin 3 → Bool => maj x ≠ maj (fun j => if j = i then !(x j) else x j))
  have h (i : Fin 3) : (flips i).card = 4 := by
    fin_cases i <;> decide
  change (3 / 2 : ℝ) ≤ ∑ i : Fin 3, (1 / 8 : ℝ) * ((flips i).card : ℝ)
  simp only [h, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
