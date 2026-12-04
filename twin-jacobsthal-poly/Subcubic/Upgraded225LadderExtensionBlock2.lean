import Subcubic.LowerGuardCertificates
import Subcubic.Upgraded225Primes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_extension_row_5 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hlo : (125106552519095002 : ℝ) ≤ x) (hhi : x ≤ (127451549925576716 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3069209422444644533 ∧ InPowerInterval (9/4) x (3069209422444644533*q) ∧
      OddSquarefreeAlmostPrime 2 (3069209422444644533*q) ∧ Oppermann.omega (3069209422444644533*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 125106552519095002) (hi := 127451549925576716)
    (m := 9) (n := 4) hgap prime_3069209422444644533 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

end Subcubic.Upgraded225
