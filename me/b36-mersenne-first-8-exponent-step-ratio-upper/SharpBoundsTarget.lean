import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

set_option maxRecDepth 1024

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b36-mersenne-first-8-exponent-step-ratio-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Consecutive Mersenne-Exponent Ratio max_{p<q≤31} q / p ≤ C Across Mersenne Primes up to M₃₁ (`max_{2 <= p < q <= 31 consecutive Mersenne prime exponents} q / p <= C  (13 / 7 = 1.857143...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 2 ≤ p ∧ p < q ∧ q ≤ 31 ∧ Nat.Prime (2 ^ p - 1) ∧ Nat.Prime (2 ^ q - 1) ∧ (∀ r : ℕ, p < r ∧ r < q → ¬ Nat.Prime (2 ^ r - 1)) → (q : ℝ) ≤ C * (p : ℝ)

private theorem prime_mersenne_list {p : ℕ} (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31) :
    (mersenne p).Prime := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [mersenne]
  all_goals exact lucas_lehmer_sufficiency _ (by decide) (by norm_num)

private theorem classify_mersenne {p : ℕ} (hl : 2 ≤ p) (hu : p ≤ 31)
    (hp : (mersenne p).Prime) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31 := by
  have hExp := hp.of_mersenne
  have h11 : ¬ (mersenne 11).Prime := by norm_num [mersenne]
  have h23 : ¬ (mersenne 23).Prime :=
    Nat.not_prime_of_dvd_of_lt (m := 47) (by decide) (by decide) (by decide)
  have h29 : ¬ (mersenne 29).Prime :=
    Nat.not_prime_of_dvd_of_lt (m := 233) (by decide) (by decide) (by decide)
  interval_cases p <;> norm_num at hExp <;> norm_num
  all_goals first | exact False.elim (h11 hp) | exact False.elim (h23 hp) | exact False.elim (h29 hp)

theorem target_bound : target_pred (13/7) := by
  intro p q ⟨hp2,hpq,hq31,hpp,hqp,hgap⟩
  have hpSet := classify_mersenne hp2 (by omega) hpp
  have hqSet := classify_mersenne (by omega) hq31 hqp
  have hgap3 : ¬ (p < 3 ∧ 3 < q) :=
    fun hh => hgap 3 hh (prime_mersenne_list (by decide))
  have hgap5 : ¬ (p < 5 ∧ 5 < q) :=
    fun hh => hgap 5 hh (prime_mersenne_list (by decide))
  have hgap7 : ¬ (p < 7 ∧ 7 < q) :=
    fun hh => hgap 7 hh (prime_mersenne_list (by decide))
  have hgap13 : ¬ (p < 13 ∧ 13 < q) :=
    fun hh => hgap 13 hh (prime_mersenne_list (by decide))
  have hgap17 : ¬ (p < 17 ∧ 17 < q) :=
    fun hh => hgap 17 hh (prime_mersenne_list (by decide))
  have hgap19 : ¬ (p < 19 ∧ 19 < q) :=
    fun hh => hgap 19 hh (prime_mersenne_list (by decide))
  have hineq : 7 * q ≤ 13 * p := by omega
  have hreal : (7 : ℝ) * q ≤ 13 * p := by exact_mod_cast hineq
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
