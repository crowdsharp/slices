import Subcubic.LowerGuardCertificates
import Subcubic.Upgraded225Primes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_base_row_9 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (80205005112644289 : ℝ) ≤ x) (hhi : x ≤ (83773097482625274 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1755805390306368719 ∧ InPowerInterval (9/4) x (1755805390306368719*q) ∧
      OddSquarefreeAlmostPrime 2 (1755805390306368719*q) ∧ Oppermann.omega (1755805390306368719*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 80205005112644289) (hi := 83773097482625274)
    (m := 9) (n := 4) hgap prime_1755805390306368719 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_10 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (83773097482625274 : ℝ) ≤ x) (hhi : x ≤ (85939142283436634 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1859605708972390517 ∧ InPowerInterval (9/4) x (1859605708972390517*q) ∧
      OddSquarefreeAlmostPrime 2 (1859605708972390517*q) ∧ Oppermann.omega (1859605708972390517*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 83773097482625274) (hi := 85939142283436634)
    (m := 9) (n := 4) hgap prime_1859605708972390517 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

end Subcubic.Upgraded225
