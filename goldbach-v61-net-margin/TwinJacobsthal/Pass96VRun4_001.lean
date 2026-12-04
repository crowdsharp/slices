import TwinJacobsthal.Pass96VRun4_000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket5556 : Bracket 5556 (33506110317,33506110876) := by
  have hr : runFast 5555 1 (33506110317,33506110876) = (33506110317,33506110876) := by decide +kernel
  have h := run_sound 1 vBracket5555
  change Bracket 5556 (run 5555 1 (33506110317,33506110876)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5812 : Bracket 5812 (33153910630,33153911213) := by
  have hr : runFast 5556 256 (33506110317,33506110876) = (33153910630,33153911213) := by decide +kernel
  have h := run_sound 256 vBracket5556
  change Bracket 5812 (run 5556 256 (33506110317,33506110876)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5827 : Bracket 5827 (33131116593,33131117177) := by
  have hr : runFast 5812 15 (33153910630,33153911213) = (33131116593,33131117177) := by decide +kernel
  have h := run_sound 15 vBracket5812
  change Bracket 5827 (run 5812 15 (33153910630,33153911213)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5828 : Bracket 5828 (33119745006,33119745591) := by
  have hr : runFast 5827 1 (33131116593,33131117177) = (33119745006,33119745591) := by decide +kernel
  have h := run_sound 1 vBracket5827
  change Bracket 5828 (run 5827 1 (33131116593,33131117177)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6084 : Bracket 6084 (32809292869,32809293473) := by
  have hr : runFast 5828 256 (33119745006,33119745591) = (32809292869,32809293473) := by decide +kernel
  have h := run_sound 256 vBracket5828
  change Bracket 6084 (run 5828 256 (33119745006,33119745591)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6119 : Bracket 6119 (32766274765,32766275372) := by
  have hr : runFast 6084 35 (32809292869,32809293473) = (32766274765,32766275372) := by decide +kernel
  have h := run_sound 35 vBracket6084
  change Bracket 6119 (run 6084 35 (32809292869,32809293473)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6120 : Bracket 6120 (32766274765,32766275372) := by
  have hr : runFast 6119 1 (32766274765,32766275372) = (32766274765,32766275372) := by decide +kernel
  have h := run_sound 1 vBracket6119
  change Bracket 6120 (run 6119 1 (32766274765,32766275372)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6376 : Bracket 6376 (32411992643,32411993277) := by
  have hr : runFast 6120 256 (32766274765,32766275372) = (32411992643,32411993277) := by decide +kernel
  have h := run_sound 256 vBracket6120
  change Bracket 6376 (run 6120 256 (32766274765,32766275372)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6423 : Bracket 6423 (32371474251,32371474889) := by
  have hr : runFast 6376 47 (32411992643,32411993277) = (32371474251,32371474889) := by decide +kernel
  have h := run_sound 47 vBracket6376
  change Bracket 6423 (run 6376 47 (32411992643,32411993277)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6424 : Bracket 6424 (32371474251,32371474889) := by
  have hr : runFast 6423 1 (32371474251,32371474889) = (32371474251,32371474889) := by decide +kernel
  have h := run_sound 1 vBracket6423
  change Bracket 6424 (run 6423 1 (32371474251,32371474889)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6680 : Bracket 6680 (32115859241,32115859899) := by
  have hr : runFast 6424 256 (32371474251,32371474889) = (32115859241,32115859899) := by decide +kernel
  have h := run_sound 256 vBracket6424
  change Bracket 6680 (run 6424 256 (32371474251,32371474889)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket6775 : Bracket 6775 (32020411362,32020412027) := by
  have hr : runFast 6680 95 (32115859241,32115859899) = (32020411362,32020412027) := by decide +kernel
  have h := run_sound 95 vBracket6680
  change Bracket 6775 (run 6680 95 (32115859241,32115859899)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
