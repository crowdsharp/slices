import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b45-proth-k5-primes-count-n3-to-25/ (exclude .lake/) -/


namespace SharpBounds

/-- Proth k = 5 Ray Prime Count #{3 ≤ n ≤ 25 : 5 · 2ⁿ + 1 Prime} ≥ C (Exact 5: n ∈ {3, 7, 13, 15, 25}) (`|{3 <= n <= 25 : 5 * 2^n + 1 prime}| >= C  (3 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 25).filter (fun n => Nat.Prime (5 * 2 ^ n + 1))).card : ℕ) : ℝ)

private theorem prime_167772161 : Nat.Prime 167772161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization := [(2,25),(5,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel

theorem target_bound : target_pred (5) := by
  unfold target_pred
  change (↑(5:ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  rw [show (5:ℕ) = ({3,7,13,15,25}:Finset ℕ).card by decide]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals rw [Finset.mem_filter]
  all_goals constructor
  all_goals first | exact prime_167772161 | norm_num [Finset.mem_Icc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
