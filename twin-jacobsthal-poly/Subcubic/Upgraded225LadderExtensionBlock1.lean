import Subcubic.LowerGuardCertificates
import Subcubic.Upgraded225Primes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_extension_row_1 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hlo : (85939142283436634 : ℝ) ≤ x) (hhi : x ≤ (103385356540056257 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1916605883962402487 ∧ InPowerInterval (9/4) x (1916605883962402487*q) ∧
      OddSquarefreeAlmostPrime 2 (1916605883962402487*q) ∧ Oppermann.omega (1916605883962402487*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 85939142283436634) (hi := 103385356540056257)
    (m := 9) (n := 4) hgap prime_1916605883962402487 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_extension_row_2 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hlo : (103385356540056257 : ℝ) ≤ x) (hhi : x ≤ (114638492573312485 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2418207423874507823 ∧ InPowerInterval (9/4) x (2418207423874507823*q) ∧
      OddSquarefreeAlmostPrime 2 (2418207423874507823*q) ∧ Oppermann.omega (2418207423874507823*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 103385356540056257) (hi := 114638492573312485)
    (m := 9) (n := 4) hgap prime_2418207423874507823 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_extension_row_3 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hlo : (114638492573312485 : ℝ) ≤ x) (hhi : x ≤ (121262596265603743 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2744008424080576241 ∧ InPowerInterval (9/4) x (2744008424080576241*q) ∧
      OddSquarefreeAlmostPrime 2 (2744008424080576241*q) ∧ Oppermann.omega (2744008424080576241*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 114638492573312485) (hi := 121262596265603743)
    (m := 9) (n := 4) hgap prime_2744008424080576241 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_extension_row_4 (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hlo : (121262596265603743 : ℝ) ≤ x) (hhi : x ≤ (125106552519095002 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2943609036852618157 ∧ InPowerInterval (9/4) x (2943609036852618157*q) ∧
      OddSquarefreeAlmostPrime 2 (2943609036852618157*q) ∧ Oppermann.omega (2943609036852618157*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 121262596265603743) (hi := 125106552519095002)
    (m := 9) (n := 4) hgap prime_2943609036852618157 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

end Subcubic.Upgraded225
