import TwinJacobsthal.Pass96VRun5_010
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket43295 : Bracket 43295 (21885984540,21885988185) := by
  have hr : runFast 43039 256 (21906275105,21906278735) = (21885984540,21885988185) := by decide +kernel
  have h := run_sound 256 vBracket43039
  change Bracket 43295 (run 43039 256 (21906275105,21906278735)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket43551 : Bracket 43551 (21866841858,21866845519) := by
  have hr : runFast 43295 256 (21885984540,21885988185) = (21866841858,21866845519) := by decide +kernel
  have h := run_sound 256 vBracket43295
  change Bracket 43551 (run 43295 256 (21885984540,21885988185)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket43807 : Bracket 43807 (21839827840,21839831526) := by
  have hr : runFast 43551 256 (21866841858,21866845519) = (21839827840,21839831526) := by decide +kernel
  have h := run_sound 256 vBracket43551
  change Bracket 43807 (run 43551 256 (21866841858,21866845519)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44063 : Bracket 44063 (21817983224,21817986929) := by
  have hr : runFast 43807 256 (21839827840,21839831526) = (21817983224,21817986929) := by decide +kernel
  have h := run_sound 256 vBracket43807
  change Bracket 44063 (run 43807 256 (21839827840,21839831526)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44201 : Bracket 44201 (21805131546,21805135262) := by
  have hr : runFast 44063 138 (21817983224,21817986929) = (21805131546,21805135262) := by decide +kernel
  have h := run_sound 138 vBracket44063
  change Bracket 44201 (run 44063 138 (21817983224,21817986929)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44202 : Bracket 44202 (21804144910,21804148627) := by
  have hr : runFast 44201 1 (21805131546,21805135262) = (21804144910,21804148627) := by decide +kernel
  have h := run_sound 1 vBracket44201
  change Bracket 44202 (run 44201 1 (21805131546,21805135262)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44458 : Bracket 44458 (21783489014,21783492747) := by
  have hr : runFast 44202 256 (21804144910,21804148627) = (21783489014,21783492747) := by decide +kernel
  have h := run_sound 256 vBracket44202
  change Bracket 44458 (run 44202 256 (21804144910,21804148627)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44714 : Bracket 44714 (21757125098,21757128854) := by
  have hr : runFast 44458 256 (21783489014,21783492747) = (21757125098,21757128854) := by decide +kernel
  have h := run_sound 256 vBracket44458
  change Bracket 44714 (run 44458 256 (21783489014,21783492747)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket44970 : Bracket 44970 (21733851399,21733855173) := by
  have hr : runFast 44714 256 (21757125098,21757128854) = (21733851399,21733855173) := by decide +kernel
  have h := run_sound 256 vBracket44714
  change Bracket 44970 (run 44714 256 (21757125098,21757128854)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket45226 : Bracket 45226 (21714581563,21714585352) := by
  have hr : runFast 44970 256 (21733851399,21733855173) = (21714581563,21714585352) := by decide +kernel
  have h := run_sound 256 vBracket44970
  change Bracket 45226 (run 44970 256 (21733851399,21733855173)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket45482 : Bracket 45482 (21692562805,21692566615) := by
  have hr : runFast 45226 256 (21714581563,21714585352) = (21692562805,21692566615) := by decide +kernel
  have h := run_sound 256 vBracket45226
  change Bracket 45482 (run 45226 256 (21714581563,21714585352)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket45738 : Bracket 45738 (21670693259,21670697086) := by
  have hr : runFast 45482 256 (21692562805,21692566615) = (21670693259,21670697086) := by decide +kernel
  have h := run_sound 256 vBracket45482
  change Bracket 45738 (run 45482 256 (21692562805,21692566615)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
