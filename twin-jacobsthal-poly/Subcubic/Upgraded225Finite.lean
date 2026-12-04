import Subcubic.Upgraded225Square
import Subcubic.Upgraded225LadderBase
import Subcubic.Upgraded225LadderExtension

/-! Full finite beta=9/4 bridge. The gap and finite Legendre inputs are
explicit hypotheses; the larger range genuinely uses a larger gap input. -/
namespace Subcubic.Upgraded225

theorem gap_68e18_of_gap_1e20 (hgap : Oppermann.GapBound 1724 (10^20)) :
    Oppermann.GapBound 1724 (68*10^18) := by
  intro q q' hq hq' hlt hcon hmax
  apply hgap q q' hq hq' hlt hcon
  omega

theorem finite_base_P2 (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 85939142283436634) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  by_cases h : x ≤ 2026533621420
  · exact finite_P2 hleg hx h
  · exact ladder_base_P2 hgap (le_of_not_ge h) hhi

theorem finite_extended_P2 (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 127451549925576716) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  by_cases h : x ≤ 85939142283436634
  · exact finite_base_P2 hleg (gap_68e18_of_gap_1e20 hgap) hx h
  · exact ladder_extension_P2 hgap (le_of_not_ge h) hhi

end Subcubic.Upgraded225
