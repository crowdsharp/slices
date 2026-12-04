import TwinJacobsthal.Pass96VRun3_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket2882 : Bracket 2882 (39125893523,39125893838) := by
  have hr : runFast 2725 157 (39689114236,39689114534) = (39125893523,39125893838) := by decide +kernel
  have h := run_sound 157 vBracket2725
  change Bracket 2882 (run 2725 157 (39689114236,39689114534)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2883 : Bracket 2883 (39125893523,39125893838) := by
  have hr : runFast 2882 1 (39125893523,39125893838) = (39125893523,39125893838) := by decide +kernel
  have h := run_sound 1 vBracket2882
  change Bracket 2883 (run 2882 1 (39125893523,39125893838)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3052 : Bracket 3052 (38601906893,38601907222) := by
  have hr : runFast 2883 169 (39125893523,39125893838) = (38601906893,38601907222) := by decide +kernel
  have h := run_sound 169 vBracket2883
  change Bracket 3052 (run 2883 169 (39125893523,39125893838)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3053 : Bracket 3053 (38601906893,38601907222) := by
  have hr : runFast 3052 1 (38601906893,38601907222) = (38601906893,38601907222) := by decide +kernel
  have h := run_sound 1 vBracket3052
  change Bracket 3053 (run 3052 1 (38601906893,38601907222)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3222 : Bracket 3222 (38138163398,38138163743) := by
  have hr : runFast 3053 169 (38601906893,38601907222) = (38138163398,38138163743) := by decide +kernel
  have h := run_sound 169 vBracket3053
  change Bracket 3222 (run 3053 169 (38601906893,38601907222)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3223 : Bracket 3223 (38138163398,38138163743) := by
  have hr : runFast 3222 1 (38138163398,38138163743) = (38138163398,38138163743) := by decide +kernel
  have h := run_sound 1 vBracket3222
  change Bracket 3223 (run 3222 1 (38138163398,38138163743)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3383 : Bracket 3383 (37679811186,37679811547) := by
  have hr : runFast 3223 160 (38138163398,38138163743) = (37679811186,37679811547) := by decide +kernel
  have h := run_sound 160 vBracket3223
  change Bracket 3383 (run 3223 160 (38138163398,38138163743)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3384 : Bracket 3384 (37679811186,37679811547) := by
  have hr : runFast 3383 1 (37679811186,37679811547) = (37679811186,37679811547) := by decide +kernel
  have h := run_sound 1 vBracket3383
  change Bracket 3384 (run 3383 1 (37679811186,37679811547)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3554 : Bracket 3554 (37227276187,37227276566) := by
  have hr : runFast 3384 170 (37679811186,37679811547) = (37227276187,37227276566) := by decide +kernel
  have h := run_sound 170 vBracket3384
  change Bracket 3554 (run 3384 170 (37679811186,37679811547)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3555 : Bracket 3555 (37227276187,37227276566) := by
  have hr : runFast 3554 1 (37227276187,37227276566) = (37227276187,37227276566) := by decide +kernel
  have h := run_sound 1 vBracket3554
  change Bracket 3555 (run 3554 1 (37227276187,37227276566)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3735 : Bracket 3735 (36739970867,36739971265) := by
  have hr : runFast 3555 180 (37227276187,37227276566) = (36739970867,36739971265) := by decide +kernel
  have h := run_sound 180 vBracket3555
  change Bracket 3735 (run 3555 180 (37227276187,37227276566)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3736 : Bracket 3736 (36739970867,36739971265) := by
  have hr : runFast 3735 1 (36739970867,36739971265) = (36739970867,36739971265) := by decide +kernel
  have h := run_sound 1 vBracket3735
  change Bracket 3736 (run 3735 1 (36739970867,36739971265)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
