import TwinJacobsthal.Pass96VRun5_015
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket56577 : Bracket 56577 (20837714542,20837719193) := by
  have hr : runFast 56321 256 (20856915996,20856920627) = (20837714542,20837719193) := by decide +kernel
  have h := run_sound 256 vBracket56321
  change Bracket 56577 (run 56321 256 (20856915996,20856920627)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket56833 : Bracket 56833 (20818616898,20818621568) := by
  have hr : runFast 56577 256 (20837714542,20837719193) = (20818616898,20818621568) := by decide +kernel
  have h := run_sound 256 vBracket56577
  change Bracket 56833 (run 56577 256 (20837714542,20837719193)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket56842 : Bracket 56842 (20818616898,20818621568) := by
  have hr : runFast 56833 9 (20818616898,20818621568) = (20818616898,20818621568) := by decide +kernel
  have h := run_sound 9 vBracket56833
  change Bracket 56842 (run 56833 9 (20818616898,20818621568)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket56843 : Bracket 56843 (20818616898,20818621568) := by
  have hr : runFast 56842 1 (20818616898,20818621568) = (20818616898,20818621568) := by decide +kernel
  have h := run_sound 1 vBracket56842
  change Bracket 56843 (run 56842 1 (20818616898,20818621568)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket57099 : Bracket 57099 (20798891966,20798896660) := by
  have hr : runFast 56843 256 (20818616898,20818621568) = (20798891966,20798896660) := by decide +kernel
  have h := run_sound 256 vBracket56843
  change Bracket 57099 (run 56843 256 (20818616898,20818621568)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket57355 : Bracket 57355 (20780000380,20780005092) := by
  have hr : runFast 57099 256 (20798891966,20798896660) = (20780000380,20780005092) := by decide +kernel
  have h := run_sound 256 vBracket57099
  change Bracket 57355 (run 57099 256 (20798891966,20798896660)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket57611 : Bracket 57611 (20765545446,20765550175) := by
  have hr : runFast 57355 256 (20780000380,20780005092) = (20765545446,20765550175) := by decide +kernel
  have h := run_sound 256 vBracket57355
  change Bracket 57611 (run 57355 256 (20780000380,20780005092)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket57867 : Bracket 57867 (20746135928,20746140679) := by
  have hr : runFast 57611 256 (20765545446,20765550175) = (20746135928,20746140679) := by decide +kernel
  have h := run_sound 256 vBracket57611
  change Bracket 57867 (run 57611 256 (20765545446,20765550175)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket58123 : Bracket 58123 (20730404277,20730409046) := by
  have hr : runFast 57867 256 (20746135928,20746140679) = (20730404277,20730409046) := by decide +kernel
  have h := run_sound 256 vBracket57867
  change Bracket 58123 (run 57867 256 (20746135928,20746140679)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket58379 : Bracket 58379 (20713325070,20713329858) := by
  have hr : runFast 58123 256 (20730404277,20730409046) = (20713325070,20713329858) := by decide +kernel
  have h := run_sound 256 vBracket58123
  change Bracket 58379 (run 58123 256 (20730404277,20730409046)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket58635 : Bracket 58635 (20696334587,20696339393) := by
  have hr : runFast 58379 256 (20713325070,20713329858) = (20696334587,20696339393) := by decide +kernel
  have h := run_sound 256 vBracket58379
  change Bracket 58635 (run 58379 256 (20713325070,20713329858)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket58891 : Bracket 58891 (20684358276,20684363093) := by
  have hr : runFast 58635 256 (20696334587,20696339393) = (20684358276,20684363093) := by decide +kernel
  have h := run_sound 256 vBracket58635
  change Bracket 58891 (run 58635 256 (20696334587,20696339393)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
