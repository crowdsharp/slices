import TwinJacobsthal.Pass96VRun6_026
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket142918 : Bracket 142918 (17714627718,17714638661) := by
  have hr : runFast 142662 256 (17719590573,17719601499) = (17714627718,17714638661) := by decide +kernel
  have h := run_sound 256 vBracket142662
  change Bracket 142918 (run 142662 256 (17719590573,17719601499)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143174 : Bracket 143174 (17710417562,17710428519) := by
  have hr : runFast 142918 256 (17714627718,17714638661) = (17710417562,17710428519) := by decide +kernel
  have h := run_sound 256 vBracket142918
  change Bracket 143174 (run 142918 256 (17714627718,17714638661)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143430 : Bracket 143430 (17705968822,17705979792) := by
  have hr : runFast 143174 256 (17710417562,17710428519) = (17705968822,17705979792) := by decide +kernel
  have h := run_sound 256 vBracket143174
  change Bracket 143430 (run 143174 256 (17710417562,17710428519)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143440 : Bracket 143440 (17705968822,17705979792) := by
  have hr : runFast 143430 10 (17705968822,17705979792) = (17705968822,17705979792) := by decide +kernel
  have h := run_sound 10 vBracket143430
  change Bracket 143440 (run 143430 10 (17705968822,17705979792)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143441 : Bracket 143441 (17705968822,17705979792) := by
  have hr : runFast 143440 1 (17705968822,17705979792) = (17705968822,17705979792) := by decide +kernel
  have h := run_sound 1 vBracket143440
  change Bracket 143441 (run 143440 1 (17705968822,17705979792)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143697 : Bracket 143697 (17699556361,17699567353) := by
  have hr : runFast 143441 256 (17705968822,17705979792) = (17699556361,17699567353) := by decide +kernel
  have h := run_sound 256 vBracket143441
  change Bracket 143697 (run 143441 256 (17705968822,17705979792)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket143953 : Bracket 143953 (17694880047,17694891052) := by
  have hr : runFast 143697 256 (17699556361,17699567353) = (17694880047,17694891052) := by decide +kernel
  have h := run_sound 256 vBracket143697
  change Bracket 143953 (run 143697 256 (17699556361,17699567353)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket144209 : Bracket 144209 (17690213602,17690224622) := by
  have hr : runFast 143953 256 (17694880047,17694891052) = (17690213602,17690224622) := by decide +kernel
  have h := run_sound 256 vBracket143953
  change Bracket 144209 (run 143953 256 (17694880047,17694891052)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket144465 : Bracket 144465 (17684821767,17684832804) := by
  have hr : runFast 144209 256 (17690213602,17690224622) = (17684821767,17684832804) := by decide +kernel
  have h := run_sound 256 vBracket144209
  change Bracket 144465 (run 144209 256 (17690213602,17690224622)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket144721 : Bracket 144721 (17679930140,17679941194) := by
  have hr : runFast 144465 256 (17684821767,17684832804) = (17679930140,17679941194) := by decide +kernel
  have h := run_sound 256 vBracket144465
  change Bracket 144721 (run 144465 256 (17684821767,17684832804)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket144977 : Bracket 144977 (17674560344,17674571418) := by
  have hr : runFast 144721 256 (17679930140,17679941194) = (17674560344,17674571418) := by decide +kernel
  have h := run_sound 256 vBracket144721
  change Bracket 144977 (run 144721 256 (17679930140,17679941194)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket145233 : Bracket 145233 (17669932088,17669943178) := by
  have hr : runFast 144977 256 (17674560344,17674571418) = (17669932088,17669943178) := by decide +kernel
  have h := run_sound 256 vBracket144977
  change Bracket 145233 (run 144977 256 (17674560344,17674571418)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
