import TwinJacobsthal.Pass96VRun6_025
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket139846 : Bracket 139846 (17780669781,17780680497) := by
  have hr : runFast 139590 256 (17786270426,17786281124) = (17780669781,17780680497) := by decide +kernel
  have h := run_sound 256 vBracket139590
  change Bracket 139846 (run 139590 256 (17786270426,17786281124)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket140102 : Bracket 140102 (17775588944,17775599677) := by
  have hr : runFast 139846 256 (17780669781,17780680497) = (17775588944,17775599677) := by decide +kernel
  have h := run_sound 256 vBracket139846
  change Bracket 140102 (run 139846 256 (17780669781,17780680497)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket140358 : Bracket 140358 (17769758984,17769769738) := by
  have hr : runFast 140102 256 (17775588944,17775599677) = (17769758984,17769769738) := by decide +kernel
  have h := run_sound 256 vBracket140102
  change Bracket 140358 (run 140102 256 (17775588944,17775599677)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket140614 : Bracket 140614 (17763941392,17763952166) := by
  have hr : runFast 140358 256 (17769758984,17769769738) = (17763941392,17763952166) := by decide +kernel
  have h := run_sound 256 vBracket140358
  change Bracket 140614 (run 140358 256 (17769758984,17769769738)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket140870 : Bracket 140870 (17757127067,17757137864) := by
  have hr : runFast 140614 256 (17763941392,17763952166) = (17757127067,17757137864) := by decide +kernel
  have h := run_sound 256 vBracket140614
  change Bracket 140870 (run 140614 256 (17763941392,17763952166)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket141126 : Bracket 141126 (17752594010,17752604822) := by
  have hr : runFast 140870 256 (17757127067,17757137864) = (17752594010,17752604822) := by decide +kernel
  have h := run_sound 256 vBracket140870
  change Bracket 141126 (run 140870 256 (17757127067,17757137864)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket141382 : Bracket 141382 (17746813620,17746824452) := by
  have hr : runFast 141126 256 (17752594010,17752604822) = (17746813620,17746824452) := by decide +kernel
  have h := run_sound 256 vBracket141126
  change Bracket 141382 (run 141126 256 (17752594010,17752604822)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket141638 : Bracket 141638 (17741547602,17741558450) := by
  have hr : runFast 141382 256 (17746813620,17746824452) = (17741547602,17741558450) := by decide +kernel
  have h := run_sound 256 vBracket141382
  change Bracket 141638 (run 141382 256 (17746813620,17746824452)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket141894 : Bracket 141894 (17735290735,17735301608) := by
  have hr : runFast 141638 256 (17741547602,17741558450) = (17735290735,17735301608) := by decide +kernel
  have h := run_sound 256 vBracket141638
  change Bracket 141894 (run 141638 256 (17741547602,17741558450)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket142150 : Bracket 142150 (17730046296,17730057188) := by
  have hr : runFast 141894 256 (17735290735,17735301608) = (17730046296,17730057188) := by decide +kernel
  have h := run_sound 256 vBracket141894
  change Bracket 142150 (run 141894 256 (17735290735,17735301608)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket142406 : Bracket 142406 (17724812463,17724823372) := by
  have hr : runFast 142150 256 (17730046296,17730057188) = (17724812463,17724823372) := by decide +kernel
  have h := run_sound 256 vBracket142150
  change Bracket 142406 (run 142150 256 (17730046296,17730057188)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket142662 : Bracket 142662 (17719590573,17719601499) := by
  have hr : runFast 142406 256 (17724812463,17724823372) = (17719590573,17719601499) := by decide +kernel
  have h := run_sound 256 vBracket142406
  change Bracket 142662 (run 142406 256 (17724812463,17724823372)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
