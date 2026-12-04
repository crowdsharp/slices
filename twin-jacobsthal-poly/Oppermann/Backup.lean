import Oppermann.Bridge
import Oppermann.Primes

/-! Remark 2.3: the seven-prime backup bridge, conditional on external inputs. -/
namespace Oppermann.Backup

theorem row_1_arithmetic :
    70000000000000 - 1724 * 40603248251 = (15276 : ℕ) ∧
    68000000000000000000 * 40603248251 - (1661631993272877+1)^2 = (2320953829597116 : ℕ) ∧
    1724 * 40603248251 < (70000000000000 : ℕ) ∧
    (1661631993272877+1)^2 < (68000000000000000000 * 40603248251 : ℕ) := by norm_num

theorem block_1 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 70000000000000 ≤ n) (hhi : n ≤ 1661631993272877) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_40603248251
    (by norm_num) (by norm_num) hlo hhi

theorem row_2_arithmetic :
    1661631993272878 - 1724 * 963823661947 = (76250 : ℕ) ∧
    68000000000000000000 * 963823661947 - (8095678415821368+1)^2 = (9206225082965839 : ℕ) ∧
    1724 * 963823661947 < (1661631993272878 : ℕ) ∧
    (8095678415821368+1)^2 < (68000000000000000000 * 963823661947 : ℕ) := by norm_num

theorem block_2 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 1661631993272878 ≤ n) (hhi : n ≤ 8095678415821368) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_963823661947
    (by norm_num) (by norm_num) hlo hhi

theorem row_3_arithmetic :
    8095678415821369 - 1724 * 4695869150701 = (12845 : ℕ) ∧
    68000000000000000000 * 4695869150701 - (17869502014540527+1)^2 = (11434461045481216 : ℕ) ∧
    1724 * 4695869150701 < (8095678415821369 : ℕ) ∧
    (17869502014540527+1)^2 < (68000000000000000000 * 4695869150701 : ℕ) := by norm_num

theorem block_3 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 8095678415821369 ≤ n) (hhi : n ≤ 17869502014540527) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_4695869150701
    (by norm_num) (by norm_num) hlo hhi

theorem row_4_arithmetic :
    17869502014540528 - 1724 * 10365140379617 = (80820 : ℕ) ∧
    68000000000000000000 * 10365140379617 - (26548626062641282+1)^2 = (7021753664113911 : ℕ) ∧
    1724 * 10365140379617 < (17869502014540528 : ℕ) ∧
    (26548626062641282+1)^2 < (68000000000000000000 * 10365140379617 : ℕ) := by norm_num

theorem block_4 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 17869502014540528 ≤ n) (hhi : n ≤ 26548626062641282) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_10365140379617
    (by norm_num) (by norm_num) hlo hhi

theorem row_5_arithmetic :
    26548626062641283 - 1724 * 15399435071117 = (35575 : ℕ) ∧
    68000000000000000000 * 15399435071117 - (32359876156066418+1)^2 = (42435184860516439 : ℕ) ∧
    1724 * 15399435071117 < (26548626062641283 : ℕ) ∧
    (32359876156066418+1)^2 < (68000000000000000000 * 15399435071117 : ℕ) := by norm_num

theorem block_5 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 26548626062641283 ≤ n) (hhi : n ≤ 32359876156066418) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_15399435071117
    (by norm_num) (by norm_num) hlo hhi

theorem row_6_arithmetic :
    32359876156066419 - 1724 * 18770229788897 = (7991 : ℕ) ∧
    68000000000000000000 * 18770229788897 - (35726399561738598+1)^2 = (41299744393517199 : ℕ) ∧
    1724 * 18770229788897 < (32359876156066419 : ℕ) ∧
    (35726399561738598+1)^2 < (68000000000000000000 * 18770229788897 : ℕ) := by norm_num

theorem block_6 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 32359876156066419 ≤ n) (hhi : n ≤ 35726399561738598) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_18770229788897
    (by norm_num) (by norm_num) hlo hhi

theorem row_7_arithmetic :
    35726399561738599 - 1724 * 20722969583359 = (27683 : ℕ) ∧
    68000000000000000000 * 20722969583359 - (37538805677171082+1)^2 = (68687694348607111 : ℕ) ∧
    1724 * 20722969583359 < (35726399561738599 : ℕ) ∧
    (37538805677171082+1)^2 < (68000000000000000000 * 20722969583359 : ℕ) := by norm_num

theorem block_7 (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 35726399561738599 ≤ n) (hhi : n ≤ 37538805677171082) : BothAlmostPrime 2 n := by
  exact block_bothAlmostPrime hgap (by norm_num) prime_20722969583359
    (by norm_num) (by norm_num) hlo hhi

theorem seven_prime_bridge (hgap : GapBound 1724 68000000000000000000) {n : ℕ}
    (hlo : 70000000000000 ≤ n) (hhi : n ≤ 37538805677171082) : BothAlmostPrime 2 n := by
  by_cases h1 : n ≤ 1661631993272877
  · exact block_1 hgap (by omega) h1
  by_cases h2 : n ≤ 8095678415821368
  · exact block_2 hgap (by omega) h2
  by_cases h3 : n ≤ 17869502014540527
  · exact block_3 hgap (by omega) h3
  by_cases h4 : n ≤ 26548626062641282
  · exact block_4 hgap (by omega) h4
  by_cases h5 : n ≤ 32359876156066418
  · exact block_5 hgap (by omega) h5
  by_cases h6 : n ≤ 35726399561738598
  · exact block_6 hgap (by omega) h6
  exact block_7 hgap (by omega) hhi

theorem semiprimes_through_endpoint (hgap : GapBound 1724 68000000000000000000)
    (hsmall : ∀ n, 2 ≤ n → n ≤ 70500000000000 → BothAlmostPrime 1 n)
    {n : ℕ} (hn : 2 ≤ n) (hhi : n ≤ 37538805677171082) : BothAlmostPrime 2 n := by
  by_cases h : n < 70000000000000
  · exact bothAlmostPrime_mono (by norm_num) (hsmall n hn (by omega))
  · exact seven_prime_bridge hgap (by omega) hhi

theorem analytic_overlap :
    (37538805677171083 : ℕ)^2 = 1409161931668411931312305651392889 ∧
    135 * 10^31 < (37538805677171083 : ℕ)^2 ∧
    140916 * 10^28 < (37538805677171083 : ℕ)^2 := by norm_num

/-- Assembly only; the analytic backup result is still a visible hypothesis. -/
theorem main_from_external_inputs (hgap : GapBound 1724 68000000000000000000)
    (hsmall : ∀ n, 2 ≤ n → n ≤ 70500000000000 → BothAlmostPrime 1 n)
    (hanalytic : ∀ n, 2 ≤ n → 135 * 10^31 ≤ n^2 → BothAlmostPrime 3 n)
    {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n := by
  by_cases h : n ≤ 37538805677171082
  · exact bothAlmostPrime_mono (by norm_num) (semiprimes_through_endpoint hgap hsmall hn h)
  · apply hanalytic n hn
    have hmin : 37538805677171083 ≤ n := by omega
    have hsq : (37538805677171083 : ℕ)^2 ≤ n^2 := by nlinarith
    have hnum := analytic_overlap.2.1
    omega

end Oppermann.Backup
