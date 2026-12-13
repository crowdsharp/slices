import KurepaLeftFactorialDag.Specs
import Mathlib.Tactic.IntervalCases

namespace KurepaLeftFactorialDag.KurepaPrimeShard1

open Specs

private def loop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, s, _ => s
  | fuel + 1, k, s, f => loop p fuel (k + 1) ((s + f) % p) ((f * (k + 1)) % p)

private theorem loop_correct (p fuel k s f : ℕ)
    (hs : s = leftFact k % p) (hf : f = k.factorial % p) :
    loop p fuel k s f = leftFact (k + fuel) % p := by
  induction fuel generalizing k s f with
  | zero => simpa [loop] using hs
  | succ fuel ih =>
    rw [loop, ih]
    · congr 2
      omega
    · rw [hs, hf, ← Nat.add_mod]
      simp only [leftFact, Finset.sum_range_succ]
    · rw [hf, Nat.mod_mul_mod]
      rw [Nat.factorial_succ, Nat.mul_comm]

private def residue (p : ℕ) : ℕ := loop p p 0 0 (1 % p)

private theorem residue_correct (p : ℕ) : residue p = leftFact p % p := by
  simpa only [residue, zero_add] using loop_correct p p 0 0 (1 % p) (by simp [leftFact]) rfl

private def hasSmallDivisor (p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => (decide (fuel + 2 < p) && decide (p % (fuel + 2) = 0)) ||
      hasSmallDivisor p fuel

private theorem hasSmallDivisor_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    hasSmallDivisor p n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hasSmallDivisor, ih, Bool.or_false, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases h : n + 2 < p
    · exact Or.inr fun hmod => (Nat.ne_of_lt h)
        ((Nat.dvd_prime_two_le hp (by omega)).mp (Nat.dvd_of_mod_eq_zero hmod))
    · exact Or.inl h

private def check (p : ℕ) : Bool := hasSmallDivisor p 31 || decide (residue p ≠ 0)

private def all (p : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => check p && all (p + 1) n

private theorem check_of_all {p n q : ℕ} (hall : all p n = true)
    (hp : p ≤ q) (hq : q < p + n) : check q = true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp hall
    by_cases he : q = p
    · simpa [he] using hc
    · exact ih hr (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem verified_block (j : ℕ) (hj : j ≤ 31) :
    all (3 + 32 * j) 32 = true := by
  interval_cases j <;> rfl

theorem kurepa_prime_shard1_ok : KurepaPrimeShard1Spec := by
  intro p hp hp2 hp1000
  have hj : (p - 3) / 32 ≤ 31 := by omega
  have hc := check_of_all (verified_block ((p - 3) / 32) hj) (q := p) (by omega) (by omega)
  simp only [check, hasSmallDivisor_prime hp, Bool.false_or, decide_eq_true_eq, residue_correct] at hc
  exact fun hd => hc (Nat.mod_eq_zero_of_dvd hd)

#print axioms kurepa_prime_shard1_ok

end KurepaLeftFactorialDag.KurepaPrimeShard1
