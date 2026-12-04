import TwinJacobsthal.Pass96VRun6_007
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket88273 : Bracket 88273 (19246927479,19246934476) := by
  have hr : runFast 88017 256 (19253478617,19253485601) = (19246927479,19246934476) := by decide +kernel
  have h := run_sound 256 vBracket88017
  change Bracket 88273 (run 88017 256 (19253478617,19253485601)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket88529 : Bracket 88529 (19239091751,19239098764) := by
  have hr : runFast 88273 256 (19246927479,19246934476) = (19239091751,19239098764) := by decide +kernel
  have h := run_sound 256 vBracket88273
  change Bracket 88529 (run 88273 256 (19246927479,19246934476)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket88785 : Bracket 88785 (19231715388,19231722414) := by
  have hr : runFast 88529 256 (19239091751,19239098764) = (19231715388,19231722414) := by decide +kernel
  have h := run_sound 256 vBracket88529
  change Bracket 88785 (run 88529 256 (19239091751,19239098764)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89041 : Bracket 89041 (19220035731,19220042782) := by
  have hr : runFast 88785 256 (19231715388,19231722414) = (19220035731,19220042782) := by decide +kernel
  have h := run_sound 256 vBracket88785
  change Bracket 89041 (run 88785 256 (19231715388,19231722414)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89218 : Bracket 89218 (19212273107,19212280170) := by
  have hr : runFast 89041 177 (19220035731,19220042782) = (19212273107,19212280170) := by decide +kernel
  have h := run_sound 177 vBracket89041
  change Bracket 89218 (run 89041 177 (19220035731,19220042782)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89219 : Bracket 89219 (19212273107,19212280170) := by
  have hr : runFast 89218 1 (19212273107,19212280170) = (19212273107,19212280170) := by decide +kernel
  have h := run_sound 1 vBracket89218
  change Bracket 89219 (run 89218 1 (19212273107,19212280170)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89475 : Bracket 89475 (19202814055,19202821137) := by
  have hr : runFast 89219 256 (19212273107,19212280170) = (19202814055,19202821137) := by decide +kernel
  have h := run_sound 256 vBracket89219
  change Bracket 89475 (run 89219 256 (19212273107,19212280170)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89731 : Bracket 89731 (19192099678,19192106781) := by
  have hr : runFast 89475 256 (19202814055,19202821137) = (19192099678,19192106781) := by decide +kernel
  have h := run_sound 256 vBracket89475
  change Bracket 89731 (run 89475 256 (19202814055,19202821137)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket89987 : Bracket 89987 (19181850986,19181858110) := by
  have hr : runFast 89731 256 (19192099678,19192106781) = (19181850986,19181858110) := by decide +kernel
  have h := run_sound 256 vBracket89731
  change Bracket 89987 (run 89731 256 (19192099678,19192106781)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket90243 : Bracket 90243 (19169933399,19169940548) := by
  have hr : runFast 89987 256 (19181850986,19181858110) = (19169933399,19169940548) := by decide +kernel
  have h := run_sound 256 vBracket89987
  change Bracket 90243 (run 89987 256 (19181850986,19181858110)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket90499 : Bracket 90499 (19161450108,19161457276) := by
  have hr : runFast 90243 256 (19169933399,19169940548) = (19161450108,19161457276) := by decide +kernel
  have h := run_sound 256 vBracket90243
  change Bracket 90499 (run 90243 256 (19169933399,19169940548)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket90755 : Bracket 90755 (19152148379,19152155563) := by
  have hr : runFast 90499 256 (19161450108,19161457276) = (19152148379,19152155563) := by decide +kernel
  have h := run_sound 256 vBracket90499
  change Bracket 90755 (run 90499 256 (19161450108,19161457276)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
