import Subcubic.LowerGuardCertificates
import Subcubic.Upgraded225Primes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_base_row_1 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (2026533621420 : ℝ) ≤ x) (hhi : x ≤ (234086098362038 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3152000220641 ∧ InPowerInterval (9/4) x (3152000220641*q) ∧
      OddSquarefreeAlmostPrime 2 (3152000220641*q) ∧ Oppermann.omega (3152000220641*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 2026533621420) (hi := 234086098362038)
    (m := 9) (n := 4) hgap prime_3152000220641 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_2 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (234086098362038 : ℝ) ≤ x) (hhi : x ≤ (3277169828431820 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1194988483649189 ∧ InPowerInterval (9/4) x (1194988483649189*q) ∧
      OddSquarefreeAlmostPrime 2 (1194988483649189*q) ∧ Oppermann.omega (1194988483649189*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 234086098362038) (hi := 3277169828431820)
    (m := 9) (n := 4) hgap prime_1194988483649189 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_3 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (3277169828431820 : ℝ) ≤ x) (hhi : x ≤ (13969612945628685 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 31200095784006553 ∧ InPowerInterval (9/4) x (31200095784006553*q) ∧
      OddSquarefreeAlmostPrime 2 (31200095784006553*q) ∧ Oppermann.omega (31200095784006553*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 3277169828431820) (hi := 13969612945628685)
    (m := 9) (n := 4) hgap prime_31200095784006553 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_4 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (13969612945628685 : ℝ) ≤ x) (hhi : x ≤ (31600873073553063 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 195800601106041119 ∧ InPowerInterval (9/4) x (195800601106041119*q) ∧
      OddSquarefreeAlmostPrime 2 (195800601106041119*q) ∧ Oppermann.omega (195800601106041119*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 13969612945628685) (hi := 31600873073553063)
    (m := 9) (n := 4) hgap prime_195800601106041119 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

end Subcubic.Upgraded225
