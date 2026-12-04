import Subcubic.BTJBaseConstant
import BrunTitchmarsh.JPrimeLogMoment

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset Filter Topology
noncomputable alias jBaseJet := BrunTitchmarsh.jBaseJet
noncomputable alias oneJet := BrunTitchmarsh.oneJet
theorem jBaseJet_zero : jBaseJet 0 = 0 := by
  apply BrunTitchmarsh.jBaseJet_zero <;> assumption

theorem jBaseJet_one : jBaseJet 1 = 1 := by
  apply BrunTitchmarsh.jBaseJet_one <;> assumption

theorem jBaseJet_mul {m n : ℕ} (hc : m.Coprime n) :
    jBaseJet (m * n) = jBaseJet m * jBaseJet n := by
  apply BrunTitchmarsh.jBaseJet_mul <;> assumption

theorem jBaseJet_norm_summable : Summable (fun n : ℕ => ‖jBaseJet n‖) := by
  apply BrunTitchmarsh.jBaseJet_norm_summable <;> assumption

theorem jBaseWeight_log_hasSum_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseWeight (p ^ k) / (p ^ k : ℕ) * Real.log (p ^ k : ℕ))
      (-Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  apply BrunTitchmarsh.jBaseWeight_log_hasSum_prime <;> assumption

theorem jBaseJet_hasSum_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseJet (p ^ k))
      (oneJet (-Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))) := by
  apply BrunTitchmarsh.jBaseJet_hasSum_prime <;> assumption

theorem jBaseJet_eulerProduct :
    HasProd (fun p : Nat.Primes =>
      oneJet (-Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))))
      (∑' n : ℕ, jBaseJet n) := by
  apply BrunTitchmarsh.jBaseJet_eulerProduct <;> assumption

theorem prod_one_jet {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ s, oneJet (b i)) = oneJet (∑ i ∈ s, b i) := by
  apply BrunTitchmarsh.prod_one_jet <;> assumption

theorem jBaseJet_tsum_snd :
    (∑' n : ℕ, jBaseJet n).snd = ∑' n : ℕ, jBaseWeight n / (n : ℝ) * Real.log n := by
  apply BrunTitchmarsh.jBaseJet_tsum_snd <;> assumption

theorem prime_log_hasSum_neg_moment :
    HasSum (fun p : Nat.Primes => -Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)))
      (∑' n : ℕ, jBaseWeight n / (n : ℝ) * Real.log n) := by
  apply BrunTitchmarsh.prime_log_hasSum_neg_moment <;> assumption

theorem prime_log_hasSum_jConstant_one :
    HasSum (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) (jConstant 1) := by
  apply BrunTitchmarsh.prime_log_hasSum_jConstant_one <;> assumption

theorem jConstant_one_eq_prime_log_sum :
    jConstant 1 = ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  apply BrunTitchmarsh.jConstant_one_eq_prime_log_sum <;> assumption

end Subcubic.Wheel210.BT
