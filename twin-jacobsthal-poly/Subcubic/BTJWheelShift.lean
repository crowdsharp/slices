import Subcubic.BTJAsymptotics
import Subcubic.BTJPrimeLogMoment
import BrunTitchmarsh.JPrimeDeletion
import BrunTitchmarsh.JWheelConstant
import BrunTitchmarsh.JWheelShift
import BrunTitchmarsh.SelbergEta

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem sieveSupport_delete_prime (M W : ℕ) {p : ℕ} (hp : p.Prime) :
    sieveSupport (M * p) W = (sieveSupport M W).filter (fun n => ¬p ∣ n) := by
  apply BrunTitchmarsh.sieveSupport_delete_prime <;> assumption

theorem sieveSupport_prime_multiples (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    (sieveSupport M W).filter (fun n => p ∣ n) =
      (sieveSupport (M * p) (W / p)).image (fun n => p * n) := by
  apply BrunTitchmarsh.sieveSupport_prime_multiples <;> assumption

theorem selbergJ_prime_multiples (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    selbergJ ((sieveSupport M W).filter (fun n => p ∣ n)) =
      (1 / ((p : ℝ) - 1)) * selbergJ (sieveSupport (M * p) (W / p)) := by
  apply BrunTitchmarsh.selbergJ_prime_multiples <;> assumption

theorem selbergJ_prime_decomposition (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    selbergJ (sieveSupport M W) = selbergJ (sieveSupport (M * p) W) +
      (1 / ((p : ℝ) - 1)) * selbergJ (sieveSupport (M * p) (W / p)) := by
  apply BrunTitchmarsh.selbergJ_prime_decomposition <;> assumption

theorem jSum_prime_decomposition (M : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) (X : ℝ) :
    jSum M X = jSum (M * p) X + (1 / ((p : ℝ) - 1)) * jSum (M * p) (X / p) := by
  apply BrunTitchmarsh.jSum_prime_decomposition <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Filter Topology
theorem density_pos {M : ℕ} (hM : 0 < M) : 0 < density M := by
  apply BrunTitchmarsh.density_pos <;> assumption

noncomputable alias jLogShift := BrunTitchmarsh.jLogShift
theorem jLogConstant_prime_relation {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : ¬p ∣ M) :
    jLogConstant M = jLogConstant (M * p) +
      (1 / ((p : ℝ) - 1)) * jLogConstant (M * p) -
      (1 / ((p : ℝ) - 1)) * density (M * p) * Real.log p := by
  apply BrunTitchmarsh.jLogConstant_prime_relation <;> assumption

theorem jLogShift_delete_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : ¬p ∣ M) :
    jLogShift (M * p) = jLogShift M + Real.log p / (p : ℝ) := by
  apply BrunTitchmarsh.jLogShift_delete_prime <;> assumption

theorem jLogShift_210 :
    jLogShift 210 = jLogShift 1 + Real.log 2 / 2 + Real.log 3 / 3 +
      Real.log 5 / 5 + Real.log 7 / 7 := by
  apply BrunTitchmarsh.jLogShift_210 <;> assumption

theorem jLogShift_one : jLogShift 1 = jConstant 1 + Real.eulerMascheroniConstant := by
  apply BrunTitchmarsh.jLogShift_one <;> assumption

theorem jLogConstant_210_from_one :
    jLogConstant 210 = (8 / 35 : ℝ) * (jConstant 1 + Real.eulerMascheroniConstant +
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7) := by
  apply BrunTitchmarsh.jLogConstant_210_from_one <;> assumption

theorem jSum_210_log_lower_from_one {X : ℝ} (hX : 4 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + jConstant 1 + Real.eulerMascheroniConstant +
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7) -
      (87 / 20 : ℝ) / Real.sqrt X ≤ jSum 210 X := by
  apply BrunTitchmarsh.jSum_210_log_lower_from_one <;> assumption

theorem jConstant_210_from_one :
    jConstant 210 = (8 / 35 : ℝ) * (jConstant 1 + Real.log 2 / 2 +
      Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7) := by
  apply BrunTitchmarsh.jConstant_210_from_one <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset Filter Topology
theorem sieveSupport_mul_prime_of_dvd (M W : ℕ) {p : ℕ} (hc : p ∣ M) :
    sieveSupport (M * p) W = sieveSupport M W := by
  apply BrunTitchmarsh.sieveSupport_mul_prime_of_dvd <;> assumption

theorem jSum_mul_prime_of_dvd (M : ℕ) {p : ℕ} (hc : p ∣ M) (X : ℝ) :
    jSum (M * p) X = jSum M X := by
  apply BrunTitchmarsh.jSum_mul_prime_of_dvd <;> assumption

theorem primeFactors_mul_of_dvd {M p : ℕ} (hM : M ≠ 0) (hp : p ≠ 0) (hc : p ∣ M) :
    (M * p).primeFactors = M.primeFactors := by
  apply BrunTitchmarsh.primeFactors_mul_of_dvd <;> assumption

theorem density_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    density (M * p) = density M := by
  apply BrunTitchmarsh.density_mul_prime_of_dvd <;> assumption

theorem jLogConstant_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    jLogConstant (M * p) = jLogConstant M := by
  apply BrunTitchmarsh.jLogConstant_mul_prime_of_dvd <;> assumption

theorem jLogShift_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    jLogShift (M * p) = jLogShift M := by
  apply BrunTitchmarsh.jLogShift_mul_prime_of_dvd <;> assumption

theorem jLogShift_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jLogShift M = jLogShift 1 + ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ) := by
  apply BrunTitchmarsh.jLogShift_eq_prime_sum <;> assumption

theorem jLogConstant_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jLogConstant M = density M * (jConstant 1 + Real.eulerMascheroniConstant +
      ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)) := by
  apply BrunTitchmarsh.jLogConstant_eq_prime_sum <;> assumption

theorem jConstant_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jConstant M = density M * (jConstant 1 + ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)) := by
  apply BrunTitchmarsh.jConstant_eq_prime_sum <;> assumption

theorem jLogShift_mono_dvd {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N) :
    jLogShift M ≤ jLogShift N := by
  apply BrunTitchmarsh.jLogShift_mono_dvd <;> assumption

theorem jLogShift_lcm_210 {k : ℕ} (hk : 0 < k) :
    jLogShift 210 ≤ jLogShift (Nat.lcm k 210) := by
  apply BrunTitchmarsh.jLogShift_lcm_210 <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset Filter Topology
theorem prime_log_summable :
    Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  apply BrunTitchmarsh.prime_log_summable <;> assumption

theorem jLogShift_eq_selbergEta {M : ℕ} (hM : 0 < M) : jLogShift M = selbergEta M := by
  apply BrunTitchmarsh.jLogShift_eq_selbergEta <;> assumption

theorem jLogConstant_eq_density_eta {M : ℕ} (hM : 0 < M) :
    jLogConstant M = density M * selbergEta M := by
  apply BrunTitchmarsh.jLogConstant_eq_density_eta <;> assumption

theorem jConstant_eq_density_eta_sub_gamma {M : ℕ} (hM : 0 < M) :
    jConstant M = density M * (selbergEta M - Real.eulerMascheroniConstant) := by
  apply BrunTitchmarsh.jConstant_eq_density_eta_sub_gamma <;> assumption

theorem selbergEta_mono_dvd {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hd : M ∣ N) :
    selbergEta M ≤ selbergEta N := by
  apply BrunTitchmarsh.selbergEta_mono_dvd <;> assumption

theorem selbergEta_lcm_210 {k : ℕ} (hk : 0 < k) : selbergEta 210 ≤ selbergEta (Nat.lcm k 210) := by
  apply BrunTitchmarsh.selbergEta_lcm_210 <;> assumption

theorem tendsto_jSum_sub_log_eta {M : ℕ} (hM : 0 < M) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X) atTop
      (𝓝 (density M * selbergEta M)) := by
  apply BrunTitchmarsh.tendsto_jSum_sub_log_eta <;> assumption

theorem jSum_210_eta_error_ge_four {X : ℝ} (hX : 4 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_eta_error_ge_four <;> assumption

theorem jSum_210_small {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) : jSum 210 X = 1 := by
  apply BrunTitchmarsh.jSum_210_small <;> assumption

theorem jSum_210_eta_error_le_four {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_eta_error_le_four <;> assumption

theorem jSum_210_eta_error {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_eta_error <;> assumption

theorem jSum_210_eta_lower {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + selbergEta 210) - (87 / 20 : ℝ) / Real.sqrt X ≤ jSum 210 X := by
  apply BrunTitchmarsh.jSum_210_eta_lower <;> assumption

theorem jSum_210_eta_error_manuscript {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (49611 / 10000 : ℝ) / Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_eta_error_manuscript <;> assumption

end Subcubic.Wheel210.BT
