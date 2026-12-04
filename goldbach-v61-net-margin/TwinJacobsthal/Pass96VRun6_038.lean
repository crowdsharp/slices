import TwinJacobsthal.Pass96VRun6_037
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket175301 : Bracket 175301 (17126540456,17126553668) := by
  have hr : runFast 175045 256 (17129278413,17129291614) = (17126540456,17126553668) := by decide +kernel
  have h := run_sound 256 vBracket175045
  change Bracket 175301 (run 175045 256 (17129278413,17129291614)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket175557 : Bracket 175557 (17122635641,17122648873) := by
  have hr : runFast 175301 256 (17126540456,17126553668) = (17122635641,17122648873) := by decide +kernel
  have h := run_sound 256 vBracket175301
  change Bracket 175557 (run 175301 256 (17126540456,17126553668)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket175813 : Bracket 175813 (17118737814,17118751065) := by
  have hr : runFast 175557 256 (17122635641,17122648873) = (17118737814,17118751065) := by decide +kernel
  have h := run_sound 256 vBracket175557
  change Bracket 175813 (run 175557 256 (17122635641,17122648873)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket176069 : Bracket 176069 (17113679313,17113692587) := by
  have hr : runFast 175813 256 (17118737814,17118751065) = (17113679313,17113692587) := by decide +kernel
  have h := run_sound 256 vBracket175813
  change Bracket 176069 (run 175813 256 (17118737814,17118751065)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket176325 : Bracket 176325 (17109406248,17109419539) := by
  have hr : runFast 176069 256 (17113679313,17113692587) = (17109406248,17109419539) := by decide +kernel
  have h := run_sound 256 vBracket176069
  change Bracket 176325 (run 176069 256 (17113679313,17113692587)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket176581 : Bracket 176581 (17103783098,17103796413) := by
  have hr : runFast 176325 256 (17109406248,17109419539) = (17103783098,17103796413) := by decide +kernel
  have h := run_sound 256 vBracket176325
  change Bracket 176581 (run 176325 256 (17109406248,17109419539)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket176837 : Bracket 176837 (17099331302,17099344635) := by
  have hr : runFast 176581 256 (17103783098,17103796413) = (17099331302,17099344635) := by decide +kernel
  have h := run_sound 256 vBracket176581
  change Bracket 176837 (run 176581 256 (17103783098,17103796413)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket177093 : Bracket 177093 (17095659731,17095673082) := by
  have hr : runFast 176837 256 (17099331302,17099344635) = (17095659731,17095673082) := by decide +kernel
  have h := run_sound 256 vBracket176837
  change Bracket 177093 (run 176837 256 (17099331302,17099344635)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket177349 : Bracket 177349 (17091801565,17091814931) := by
  have hr : runFast 177093 256 (17095659731,17095673082) = (17091801565,17091814931) := by decide +kernel
  have h := run_sound 256 vBracket177093
  change Bracket 177349 (run 177093 256 (17095659731,17095673082)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket177605 : Bracket 177605 (17088334958,17088348340) := by
  have hr : runFast 177349 256 (17091801565,17091814931) = (17088334958,17088348340) := by decide +kernel
  have h := run_sound 256 vBracket177349
  change Bracket 177605 (run 177349 256 (17091801565,17091814931)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket177861 : Bracket 177861 (17085258842,17085272236) := by
  have hr : runFast 177605 256 (17088334958,17088348340) = (17085258842,17085272236) := by decide +kernel
  have h := run_sound 256 vBracket177605
  change Bracket 177861 (run 177605 256 (17088334958,17088348340)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket177862 : Bracket 177862 (17085258842,17085272236) := by
  have hr : runFast 177861 1 (17085258842,17085272236) = (17085258842,17085272236) := by decide +kernel
  have h := run_sound 1 vBracket177861
  change Bracket 177862 (run 177861 1 (17085258842,17085272236)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
