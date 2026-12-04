import Subcubic.LowerGuardCertificates
import Subcubic.Upgraded225Primes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann

theorem ladder_base_row_5 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (31600873073553063 : ℝ) ≤ x) (hhi : x ≤ (49603565135613833 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 540001657800113401 ∧ InPowerInterval (9/4) x (540001657800113401*q) ∧
      OddSquarefreeAlmostPrime 2 (540001657800113401*q) ∧ Oppermann.omega (540001657800113401*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 31600873073553063) (hi := 49603565135613833)
    (m := 9) (n := 4) hgap prime_540001657800113401 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_6 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (49603565135613833 : ℝ) ≤ x) (hhi : x ≤ (64164086641960974 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 963602958252202357 ∧ InPowerInterval (9/4) x (963602958252202357*q) ∧
      OddSquarefreeAlmostPrime 2 (963602958252202357*q) ∧ Oppermann.omega (963602958252202357*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 49603565135613833) (hi := 64164086641960974)
    (m := 9) (n := 4) hgap prime_963602958252202357 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_7 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (64164086641960974 : ℝ) ≤ x) (hhi : x ≤ (73995225534353522 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1328004076960278881 ∧ InPowerInterval (9/4) x (1328004076960278881*q) ∧
      OddSquarefreeAlmostPrime 2 (1328004076960278881*q) ∧ Oppermann.omega (1328004076960278881*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 64164086641960974) (hi := 73995225534353522)
    (m := 9) (n := 4) hgap prime_1328004076960278881 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

theorem ladder_base_row_8 (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hlo : (73995225534353522 : ℝ) ≤ x) (hhi : x ≤ (80205005112644289 : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 1592004887440334321 ∧ InPowerInterval (9/4) x (1592004887440334321*q) ∧
      OddSquarefreeAlmostPrime 2 (1592004887440334321*q) ∧ Oppermann.omega (1592004887440334321*q) = 2 := by
  apply continuous_semiprime_block_lower_guard_of_certificates (lo := 73995225534353522) (hi := 80205005112644289)
    (m := 9) (n := 4) hgap prime_1592004887440334321 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi

end Subcubic.Upgraded225
