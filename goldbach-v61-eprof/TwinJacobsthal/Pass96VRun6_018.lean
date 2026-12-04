import TwinJacobsthal.Pass96VRun6_017
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket116503 : Bracket 116503 (18343426124,18343435184) := by
  have hr : runFast 116247 256 (18350047351,18350056392) = (18343426124,18343435184) := by decide +kernel
  have h := run_sound 256 vBracket116247
  change Bracket 116503 (run 116247 256 (18350047351,18350056392)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket116759 : Bracket 116759 (18337450599,18337459676) := by
  have hr : runFast 116503 256 (18343426124,18343435184) = (18337450599,18337459676) := by decide +kernel
  have h := run_sound 256 vBracket116503
  change Bracket 116759 (run 116503 256 (18343426124,18343435184)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket117015 : Bracket 117015 (18330549325,18330558420) := by
  have hr : runFast 116759 256 (18337450599,18337459676) = (18330549325,18330558420) := by decide +kernel
  have h := run_sound 256 vBracket116759
  change Bracket 117015 (run 116759 256 (18337450599,18337459676)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket117271 : Bracket 117271 (18323039871,18323048987) := by
  have hr : runFast 117015 256 (18330549325,18330558420) = (18323039871,18323048987) := by decide +kernel
  have h := run_sound 256 vBracket117015
  change Bracket 117271 (run 117015 256 (18330549325,18330558420)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket117527 : Bracket 117527 (18316798170,18316807302) := by
  have hr : runFast 117271 256 (18323039871,18323048987) = (18316798170,18316807302) := by decide +kernel
  have h := run_sound 256 vBracket117271
  change Bracket 117527 (run 117271 256 (18323039871,18323048987)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket117783 : Bracket 117783 (18309327595,18309336748) := by
  have hr : runFast 117527 256 (18316798170,18316807302) = (18309327595,18309336748) := by decide +kernel
  have h := run_sound 256 vBracket117527
  change Bracket 117783 (run 117527 256 (18316798170,18316807302)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket118039 : Bracket 118039 (18301875115,18301884291) := by
  have hr : runFast 117783 256 (18309327595,18309336748) = (18301875115,18301884291) := by decide +kernel
  have h := run_sound 256 vBracket117783
  change Bracket 118039 (run 117783 256 (18309327595,18309336748)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket118295 : Bracket 118295 (18295371302,18295380497) := by
  have hr : runFast 118039 256 (18301875115,18301884291) = (18295371302,18295380497) := by decide +kernel
  have h := run_sound 256 vBracket118039
  change Bracket 118295 (run 118039 256 (18301875115,18301884291)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket118551 : Bracket 118551 (18289501815,18289511028) := by
  have hr : runFast 118295 256 (18295371302,18295380497) = (18289501815,18289511028) := by decide +kernel
  have h := run_sound 256 vBracket118295
  change Bracket 118551 (run 118295 256 (18295371302,18295380497)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket118807 : Bracket 118807 (18282722595,18282731827) := by
  have hr : runFast 118551 256 (18289501815,18289511028) = (18282722595,18282731827) := by decide +kernel
  have h := run_sound 256 vBracket118551
  change Bracket 118807 (run 118551 256 (18289501815,18289511028)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket119063 : Bracket 119063 (18276574598,18276583848) := by
  have hr : runFast 118807 256 (18282722595,18282731827) = (18276574598,18276583848) := by decide +kernel
  have h := run_sound 256 vBracket118807
  change Bracket 119063 (run 118807 256 (18282722595,18282731827)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket119319 : Bracket 119319 (18269215478,18269224748) := by
  have hr : runFast 119063 256 (18276574598,18276583848) = (18269215478,18269224748) := by decide +kernel
  have h := run_sound 256 vBracket119063
  change Bracket 119319 (run 119063 256 (18276574598,18276583848)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
