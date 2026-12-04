import TwinJacobsthal.Pass96VRun2_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket897 : Bracket 897 (53491005091,53491005207) := by
  have hr : runFast 847 50 (54485211465,54485211574) = (53491005091,53491005207) := by decide +kernel
  have h := run_sound 50 vBracket847
  change Bracket 897 (run 847 50 (54485211465,54485211574)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket898 : Bracket 898 (53491005091,53491005207) := by
  have hr : runFast 897 1 (53491005091,53491005207) = (53491005091,53491005207) := by decide +kernel
  have h := run_sound 1 vBracket897
  change Bracket 898 (run 897 1 (53491005091,53491005207)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket955 : Bracket 955 (52577851536,52577851656) := by
  have hr : runFast 898 57 (53491005091,53491005207) = (52577851536,52577851656) := by decide +kernel
  have h := run_sound 57 vBracket898
  change Bracket 955 (run 898 57 (53491005091,53491005207)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket956 : Bracket 956 (52577851536,52577851656) := by
  have hr : runFast 955 1 (52577851536,52577851656) = (52577851536,52577851656) := by decide +kernel
  have h := run_sound 1 vBracket955
  change Bracket 956 (run 955 1 (52577851536,52577851656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1013 : Bracket 1013 (51834943266,51834943390) := by
  have hr : runFast 956 57 (52577851536,52577851656) = (51834943266,51834943390) := by decide +kernel
  have h := run_sound 57 vBracket956
  change Bracket 1013 (run 956 57 (52577851536,52577851656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1014 : Bracket 1014 (51732603792,51732603917) := by
  have hr : runFast 1013 1 (51834943266,51834943390) = (51732603792,51732603917) := by decide +kernel
  have h := run_sound 1 vBracket1013
  change Bracket 1014 (run 1013 1 (51834943266,51834943390)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1024 : Bracket 1024 (51529929535,51529929662) := by
  have hr : runFast 1014 10 (51732603792,51732603917) = (51529929535,51529929662) := by decide +kernel
  have h := run_sound 10 vBracket1014
  change Bracket 1024 (run 1014 10 (51732603792,51732603917)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1025 : Bracket 1025 (51529929535,51529929662) := by
  have hr : runFast 1024 1 (51529929535,51529929662) = (51529929535,51529929662) := by decide +kernel
  have h := run_sound 1 vBracket1024
  change Bracket 1025 (run 1024 1 (51529929535,51529929662)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
