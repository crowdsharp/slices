import TwinJacobsthal.Pass96VRun6_035
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket169157 : Bracket 169157 (17228129647,17228142420) := by
  have hr : runFast 168901 256 (17232207095,17232219852) = (17228129647,17228142420) := by decide +kernel
  have h := run_sound 256 vBracket168901
  change Bracket 169157 (run 168901 256 (17232207095,17232219852)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket169413 : Bracket 169413 (17223448884,17223461679) := by
  have hr : runFast 169157 256 (17228129647,17228142420) = (17223448884,17223461679) := by decide +kernel
  have h := run_sound 256 vBracket169157
  change Bracket 169413 (run 169157 256 (17228129647,17228142420)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket169669 : Bracket 169669 (17219183187,17219196001) := by
  have hr : runFast 169413 256 (17223448884,17223461679) = (17219183187,17219196001) := by decide +kernel
  have h := run_sound 256 vBracket169413
  change Bracket 169669 (run 169413 256 (17223448884,17223461679)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket169925 : Bracket 169925 (17214721818,17214734654) := by
  have hr : runFast 169669 256 (17219183187,17219196001) = (17214721818,17214734654) := by decide +kernel
  have h := run_sound 256 vBracket169669
  change Bracket 169925 (run 169669 256 (17219183187,17219196001)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket170181 : Bracket 170181 (17210470355,17210483208) := by
  have hr : runFast 169925 256 (17214721818,17214734654) = (17210470355,17210483208) := by decide +kernel
  have h := run_sound 256 vBracket169925
  change Bracket 170181 (run 169925 256 (17214721818,17214734654)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket170437 : Bracket 170437 (17205216002,17205228878) := by
  have hr : runFast 170181 256 (17210470355,17210483208) = (17205216002,17205228878) := by decide +kernel
  have h := run_sound 256 vBracket170181
  change Bracket 170437 (run 170181 256 (17210470355,17210483208)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket170693 : Bracket 170693 (17201181486,17201194379) := by
  have hr : runFast 170437 256 (17205216002,17205228878) = (17201181486,17201194379) := by decide +kernel
  have h := run_sound 256 vBracket170437
  change Bracket 170693 (run 170437 256 (17205216002,17205228878)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket170949 : Bracket 170949 (17196348390,17196361304) := by
  have hr : runFast 170693 256 (17201181486,17201194379) = (17196348390,17196361304) := by decide +kernel
  have h := run_sound 256 vBracket170693
  change Bracket 170949 (run 170693 256 (17201181486,17201194379)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket171205 : Bracket 171205 (17192127151,17192140085) := by
  have hr : runFast 170949 256 (17196348390,17196361304) = (17192127151,17192140085) := by decide +kernel
  have h := run_sound 256 vBracket170949
  change Bracket 171205 (run 170949 256 (17196348390,17196361304)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket171461 : Bracket 171461 (17188916466,17188929414) := by
  have hr : runFast 171205 256 (17192127151,17192140085) = (17188916466,17188929414) := by decide +kernel
  have h := run_sound 256 vBracket171205
  change Bracket 171461 (run 171205 256 (17192127151,17192140085)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket171717 : Bracket 171717 (17183908435,17183921405) := by
  have hr : runFast 171461 256 (17188916466,17188929414) = (17183908435,17183921405) := by decide +kernel
  have h := run_sound 256 vBracket171461
  change Bracket 171717 (run 171461 256 (17188916466,17188929414)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket171973 : Bracket 171973 (17179508976,17179521964) := by
  have hr : runFast 171717 256 (17183908435,17183921405) = (17179508976,17179521964) := by decide +kernel
  have h := run_sound 256 vBracket171717
  change Bracket 171973 (run 171717 256 (17183908435,17183921405)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
