import TwinJacobsthal.Pass96VRun7_004
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket195208 : Bracket 195208 (16821943793,16821958410) := by
  have hr : runFast 194952 256 (16826083279,16826097874) = (16821943793,16821958410) := by decide +kernel
  have h := run_sound 256 vBracket194952
  change Bracket 195208 (run 194952 256 (16826083279,16826097874)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket195464 : Bracket 195464 (16818327237,16818341872) := by
  have hr : runFast 195208 256 (16821943793,16821958410) = (16818327237,16818341872) := by decide +kernel
  have h := run_sound 256 vBracket195208
  change Bracket 195464 (run 195208 256 (16821943793,16821958410)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket195720 : Bracket 195720 (16815575679,16815590327) := by
  have hr : runFast 195464 256 (16818327237,16818341872) = (16815575679,16815590327) := by decide +kernel
  have h := run_sound 256 vBracket195464
  change Bracket 195720 (run 195464 256 (16818327237,16818341872)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket195976 : Bracket 195976 (16811283072,16811297743) := by
  have hr : runFast 195720 256 (16815575679,16815590327) = (16811283072,16811297743) := by decide +kernel
  have h := run_sound 256 vBracket195720
  change Bracket 195976 (run 195720 256 (16815575679,16815590327)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket196232 : Bracket 196232 (16807511412,16807526102) := by
  have hr : runFast 195976 256 (16811283072,16811297743) = (16807511412,16807526102) := by decide +kernel
  have h := run_sound 256 vBracket195976
  change Bracket 196232 (run 195976 256 (16811283072,16811297743)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket196488 : Bracket 196488 (16804772479,16804787182) := by
  have hr : runFast 196232 256 (16807511412,16807526102) = (16804772479,16804787182) := by decide +kernel
  have h := run_sound 256 vBracket196232
  change Bracket 196488 (run 196232 256 (16807511412,16807526102)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket196744 : Bracket 196744 (16800841307,16800856030) := by
  have hr : runFast 196488 256 (16804772479,16804787182) = (16800841307,16800856030) := by decide +kernel
  have h := run_sound 256 vBracket196488
  change Bracket 196744 (run 196488 256 (16804772479,16804787182)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket197000 : Bracket 197000 (16797769325,16797784062) := by
  have hr : runFast 196744 256 (16800841307,16800856030) = (16797769325,16797784062) := by decide +kernel
  have h := run_sound 256 vBracket196744
  change Bracket 197000 (run 196744 256 (16800841307,16800856030)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket197256 : Bracket 197256 (16794190582,16794205337) := by
  have hr : runFast 197000 256 (16797769325,16797784062) = (16794190582,16794205337) := by decide +kernel
  have h := run_sound 256 vBracket197000
  change Bracket 197256 (run 197000 256 (16797769325,16797784062)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket197512 : Bracket 197512 (16790106437,16790121211) := by
  have hr : runFast 197256 256 (16794190582,16794205337) = (16790106437,16790121211) := by decide +kernel
  have h := run_sound 256 vBracket197256
  change Bracket 197512 (run 197256 256 (16794190582,16794205337)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket197768 : Bracket 197768 (16786199158,16786213951) := by
  have hr : runFast 197512 256 (16790106437,16790121211) = (16786199158,16786213951) := by decide +kernel
  have h := run_sound 256 vBracket197512
  change Bracket 197768 (run 197512 256 (16790106437,16790121211)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket198024 : Bracket 198024 (16782637074,16782651883) := by
  have hr : runFast 197768 256 (16786199158,16786213951) = (16782637074,16782651883) := by decide +kernel
  have h := run_sound 256 vBracket197768
  change Bracket 198024 (run 197768 256 (16786199158,16786213951)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
