import TwinJacobsthal.Pass96VRun6_038
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket177863 : Bracket 177863 (17085258842,17085272236) := by
  have hr : runFast 177862 1 (17085258842,17085272236) = (17085258842,17085272236) := by decide +kernel
  have h := run_sound 1 vBracket177862
  change Bracket 177863 (run 177862 1 (17085258842,17085272236)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket178119 : Bracket 178119 (17080843705,17080857116) := by
  have hr : runFast 177863 256 (17085258842,17085272236) = (17080843705,17080857116) := by decide +kernel
  have h := run_sound 256 vBracket177863
  change Bracket 178119 (run 177863 256 (17085258842,17085272236)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket178375 : Bracket 178375 (17076819490,17076832919) := by
  have hr : runFast 178119 256 (17080843705,17080857116) = (17076819490,17076832919) := by decide +kernel
  have h := run_sound 256 vBracket178119
  change Bracket 178375 (run 178119 256 (17080843705,17080857116)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket178631 : Bracket 178631 (17071845920,17071859372) := by
  have hr : runFast 178375 256 (17076819490,17076832919) = (17071845920,17071859372) := by decide +kernel
  have h := run_sound 256 vBracket178375
  change Bracket 178631 (run 178375 256 (17076819490,17076832919)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket178887 : Bracket 178887 (17068026550,17068040018) := by
  have hr : runFast 178631 256 (17071845920,17071859372) = (17068026550,17068040018) := by decide +kernel
  have h := run_sound 256 vBracket178631
  change Bracket 178887 (run 178631 256 (17071845920,17071859372)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket179143 : Bracket 179143 (17063450204,17063463692) := by
  have hr : runFast 178887 256 (17068026550,17068040018) = (17063450204,17063463692) := by decide +kernel
  have h := run_sound 256 vBracket178887
  change Bracket 179143 (run 178887 256 (17068026550,17068040018)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket179399 : Bracket 179399 (17059262742,17059276249) := by
  have hr : runFast 179143 256 (17063450204,17063463692) = (17059262742,17059276249) := by decide +kernel
  have h := run_sound 256 vBracket179143
  change Bracket 179399 (run 179143 256 (17063450204,17063463692)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket179655 : Bracket 179655 (17054512105,17054525630) := by
  have hr : runFast 179399 256 (17059262742,17059276249) = (17054512105,17054525630) := by decide +kernel
  have h := run_sound 256 vBracket179399
  change Bracket 179655 (run 179399 256 (17059262742,17059276249)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket179911 : Bracket 179911 (17049959194,17049972739) := by
  have hr : runFast 179655 256 (17054512105,17054525630) = (17049959194,17049972739) := by decide +kernel
  have h := run_sound 256 vBracket179655
  change Bracket 179911 (run 179655 256 (17054512105,17054525630)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket180000 : Bracket 180000 (17047874921,17047888473) := by
  have hr : runFast 179911 89 (17049959194,17049972739) = (17047874921,17047888473) := by decide +kernel
  have h := run_sound 89 vBracket179911
  change Bracket 180000 (run 179911 89 (17049959194,17049972739)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket180001 : Bracket 180001 (17047874921,17047888473) := by
  have hr : runFast 180000 1 (17047874921,17047888473) = (17047874921,17047888473) := by decide +kernel
  have h := run_sound 1 vBracket180000
  change Bracket 180001 (run 180000 1 (17047874921,17047888473)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
