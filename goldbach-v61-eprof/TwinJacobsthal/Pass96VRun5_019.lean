import TwinJacobsthal.Pass96VRun5_018
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket64682 : Bracket 64682 (20339227675,20339232928) := by
  have hr : runFast 64426 256 (20353723931,20353729164) = (20339227675,20339232928) := by decide +kernel
  have h := run_sound 256 vBracket64426
  change Bracket 64682 (run 64426 256 (20353723931,20353729164)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket64938 : Bracket 64938 (20326055066,20326060335) := by
  have hr : runFast 64682 256 (20339227675,20339232928) = (20326055066,20326060335) := by decide +kernel
  have h := run_sound 256 vBracket64682
  change Bracket 64938 (run 64682 256 (20339227675,20339232928)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket65194 : Bracket 65194 (20310445919,20310451211) := by
  have hr : runFast 64938 256 (20326055066,20326060335) = (20310445919,20310451211) := by decide +kernel
  have h := run_sound 256 vBracket64938
  change Bracket 65194 (run 64938 256 (20326055066,20326060335)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket65450 : Bracket 65450 (20296152111,20296157423) := by
  have hr : runFast 65194 256 (20310445919,20310451211) = (20296152111,20296157423) := by decide +kernel
  have h := run_sound 256 vBracket65194
  change Bracket 65450 (run 65194 256 (20310445919,20310451211)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket65536 : Bracket 65536 (20293673454,20293678770) := by
  have hr : runFast 65450 86 (20296152111,20296157423) = (20293673454,20293678770) := by decide +kernel
  have h := run_sound 86 vBracket65450
  change Bracket 65536 (run 65450 86 (20296152111,20296157423)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket65537 : Bracket 65537 (20293673454,20293678770) := by
  have hr : runFast 65536 1 (20293673454,20293678770) = (20293673454,20293678770) := by decide +kernel
  have h := run_sound 1 vBracket65536
  change Bracket 65537 (run 65536 1 (20293673454,20293678770)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
