import Oppermann.Bridge
import Oppermann.Primes

namespace Oppermann

theorem row_1_arithmetic :
    70000000000000 - 1724 * 40603248251 = (15276 : ℕ) ∧
    10^20 * 40603248251 - (2015024770344026+1)^2 = (1246784065423271 : ℕ) ∧
    1724 * 40603248251 < (70000000000000 : ℕ) ∧
    (2015024770344026+1)^2 < (10^20 * 40603248251 : ℕ) := by norm_num

theorem block_1 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 70000000000000 ≤ n) (hhi : n ≤ 2015024770344026) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_40603248251
    (by norm_num) (by norm_num) hlo hhi

theorem row_2_arithmetic :
    2015024770344027 - 1724 * 1168807871423 = (10775 : ℕ) ∧
    10^20 * 1168807871423 - (10811141805669740+1)^2 = (12127306436992919 : ℕ) ∧
    1724 * 1168807871423 < (2015024770344027 : ℕ) ∧
    (10811141805669740+1)^2 < (10^20 * 1168807871423 : ℕ) := by norm_num

theorem block_2 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 2015024770344027 ≤ n) (hhi : n ≤ 10811141805669740) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_1168807871423
    (by norm_num) (by norm_num) hlo hhi

theorem row_3_arithmetic :
    10811141805669741 - 1724 * 6270963924371 = (54137 : ℕ) ∧
    10^20 * 6270963924371 - (25041892748694135+1)^2 = (49966466719213504 : ℕ) ∧
    1724 * 6270963924371 < (10811141805669741 : ℕ) ∧
    (25041892748694135+1)^2 < (10^20 * 6270963924371 : ℕ) := by norm_num

theorem block_3 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 10811141805669741 ≤ n) (hhi : n ≤ 25041892748694135) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_6270963924371
    (by norm_num) (by norm_num) hlo hhi

theorem row_4_arithmetic :
    25041892748694136 - 1724 * 14525459831027 = (3588 : ℕ) ∧
    10^20 * 14525459831027 - (38112281263428720+1)^2 = (54160106952304159 : ℕ) ∧
    1724 * 14525459831027 < (25041892748694136 : ℕ) ∧
    (38112281263428720+1)^2 < (10^20 * 14525459831027 : ℕ) := by norm_num

theorem block_4 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 25041892748694136 ≤ n) (hhi : n ≤ 38112281263428720) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_14525459831027
    (by norm_num) (by norm_num) hlo hhi

theorem row_5_arithmetic :
    38112281263428721 - 1724 * 22106891684081 = (73077 : ℕ) ∧
    10^20 * 22106891684081 - (47017966442713150+1)^2 = (41063333931651199 : ℕ) ∧
    1724 * 22106891684081 < (38112281263428721 : ℕ) ∧
    (47017966442713150+1)^2 < (10^20 * 22106891684081 : ℕ) := by norm_num

theorem block_5 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 38112281263428721 ≤ n) (hhi : n ≤ 47017966442713150) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_22106891684081
    (by norm_num) (by norm_num) hlo hhi

theorem row_6_arithmetic :
    47017966442713151 - 1724 * 27272602344937 = (41763 : ℕ) ∧
    10^20 * 27272602344937 - (52223177177319457+1)^2 = (87201677814586236 : ℕ) ∧
    1724 * 27272602344937 < (47017966442713151 : ℕ) ∧
    (52223177177319457+1)^2 < (10^20 * 27272602344937 : ℕ) := by norm_num

theorem block_6 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 47017966442713151 ≤ n) (hhi : n ≤ 52223177177319457) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_27272602344937
    (by norm_num) (by norm_num) hlo hhi

theorem row_7_arithmetic :
    52223177177319458 - 1724 * 30291866112121 = (22854 : ℕ) ∧
    10^20 * 30291866112121 - (55038046942202626+1)^2 = (59960525674298871 : ℕ) ∧
    1724 * 30291866112121 < (52223177177319458 : ℕ) ∧
    (55038046942202626+1)^2 < (10^20 * 30291866112121 : ℕ) := by norm_num

theorem block_7 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 52223177177319458 ≤ n) (hhi : n ≤ 55038046942202626) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_30291866112121
    (by norm_num) (by norm_num) hlo hhi

theorem row_8_arithmetic :
    55038046942202627 - 1724 * 31924621196161 = (21063 : ℕ) ∧
    10^20 * 31924621196161 - (56501877133561676+1)^2 = (90625820436947671 : ℕ) ∧
    1724 * 31924621196161 < (55038046942202627 : ℕ) ∧
    (56501877133561676+1)^2 < (10^20 * 31924621196161 : ℕ) := by norm_num

theorem block_8 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 55038046942202627 ≤ n) (hhi : n ≤ 56501877133561676) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_31924621196161
    (by norm_num) (by norm_num) hlo hhi

theorem row_9_arithmetic :
    56501877133561677 - 1724 * 32773710634297 = (33649 : ℕ) ∧
    10^20 * 32773710634297 - (57248328040473809+1)^2 = (97782510704083900 : ℕ) ∧
    1724 * 32773710634297 < (56501877133561677 : ℕ) ∧
    (57248328040473809+1)^2 < (10^20 * 32773710634297 : ℕ) := by norm_num

theorem block_9 (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 56501877133561677 ≤ n) (hhi : n ≤ 57248328040473809) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_32773710634297
    (by norm_num) (by norm_num) hlo hhi

/-! The only unproved input to this theorem is the published global gap bound. -/
theorem nine_prime_bridge (hgap : GapBound 1724 (10^20)) {n : ℕ}
    (hlo : 70000000000000 ≤ n) (hhi : n ≤ 57248328040473809) : BothAlmostPrime 2 n := by
  by_cases h1 : n ≤ 2015024770344026
  · exact block_1 hgap (by omega) h1
  by_cases h2 : n ≤ 10811141805669740
  · exact block_2 hgap (by omega) h2
  by_cases h3 : n ≤ 25041892748694135
  · exact block_3 hgap (by omega) h3
  by_cases h4 : n ≤ 38112281263428720
  · exact block_4 hgap (by omega) h4
  by_cases h5 : n ≤ 47017966442713150
  · exact block_5 hgap (by omega) h5
  by_cases h6 : n ≤ 52223177177319457
  · exact block_6 hgap (by omega) h6
  by_cases h7 : n ≤ 55038046942202626
  · exact block_7 hgap (by omega) h7
  by_cases h8 : n ≤ 56501877133561676
  · exact block_8 hgap (by omega) h8
  exact block_9 hgap (by omega) hhi

/-- Proposition 1.2 with the two external computational inputs explicit. -/
theorem proposition_1_2
    (hgap : GapBound 1724 (10^20))
    (hsmall : ∀ n, 2 ≤ n → n ≤ 70500000000000 → BothAlmostPrime 1 n)
    {n : ℕ} (hn : 2 ≤ n) (hhi : n ≤ 57248328040473809) : BothAlmostPrime 2 n := by
  by_cases h : n < 70000000000000
  · exact bothAlmostPrime_mono (by norm_num) (hsmall n hn (by omega))
  · exact nine_prime_bridge hgap (by omega) hhi

theorem bridge_analytic_overlap :
    (57248328040473810 : ℕ)^2 = 3277371063429699902217489295916100 ∧
    32 * 10^32 < (57248328040473810 : ℕ)^2 ∧
    3277 * 10^30 < (57248328040473810 : ℕ)^2 := by norm_num

/-- Assembly only: the analytic part is still a visible hypothesis. -/
theorem main_from_external_inputs
    (hgap : GapBound 1724 (10^20))
    (hsmall : ∀ n, 2 ≤ n → n ≤ 70500000000000 → BothAlmostPrime 1 n)
    (hanalytic : ∀ n, 2 ≤ n → 32 * 10^32 ≤ n^2 → BothAlmostPrime 3 n)
    {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n := by
  by_cases h : n ≤ 57248328040473809
  · exact bothAlmostPrime_mono (by norm_num) (proposition_1_2 hgap hsmall hn h)
  · apply hanalytic n hn
    have hmin : 57248328040473810 ≤ n := by omega
    have hsq : (57248328040473810 : ℕ)^2 ≤ n^2 := by nlinarith
    have hnum := bridge_analytic_overlap.2.1
    omega

theorem upper_at_one : ∃ a, Upper 1 a ∧ omega a = 1 := by
  exact ⟨3, by norm_num [Upper], omega_prime Nat.prime_three⟩

end Oppermann
