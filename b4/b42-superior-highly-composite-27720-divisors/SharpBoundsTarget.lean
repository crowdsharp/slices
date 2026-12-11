import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b42-superior-highly-composite-27720-divisors/ (exclude .lake/) -/


namespace SharpBounds

/-- Divisor Count d(27720) ≥ C at Ramanujan's Superior Highly Composite Number 27,720 = 2³·3²·5·7·11 (`d(27720) = |{1 <= d <= 27720 : d | 27720}| >= C  (80 -> sharp 96 = 4 * 3 * 2 * 2 * 2)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 27720).filter (fun d => d ∣ 27720)).card : ℕ) : ℝ)

private theorem divisor_card : (27720:ℕ).divisors.card=96 := by
  rw [show (27720:ℕ) = (2^3)*(3^2)*(5^1)*(7^1)*(11^1) by decide]
  rw [(show ((2^3)*(3^2)*(5^1)*(7^1):ℕ).Coprime (11^1) by decide).card_divisors_mul]
  rw [(show ((2^3)*(3^2)*(5^1):ℕ).Coprime (7^1) by decide).card_divisors_mul]
  rw [(show ((2^3)*(3^2):ℕ).Coprime (5^1) by decide).card_divisors_mul]
  rw [(show ((2^3):ℕ).Coprime (3^2) by decide).card_divisors_mul]
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 2) 3,Finset.card_map,Finset.card_range]
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 3) 2,Finset.card_map,Finset.card_range]
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 5) 1,Finset.card_map,Finset.card_range]
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 7) 1,Finset.card_map,Finset.card_range]
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 11) 1,Finset.card_map,Finset.card_range]
  all_goals decide

theorem target_bound : target_pred (96) := by
  change (96:ℝ) ≤
    (((Finset.Icc 1 27720).filter (fun d => d∣27720)).card:ℝ)
  have he : ((Finset.Icc 1 27720).filter (fun d => d∣27720)) = (27720:ℕ).divisors := by
    ext d
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · exact fun h => ⟨h.2,by decide⟩
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by decide),Nat.le_of_dvd (by decide) h.1⟩,h.1⟩
  rw [he,divisor_card]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
