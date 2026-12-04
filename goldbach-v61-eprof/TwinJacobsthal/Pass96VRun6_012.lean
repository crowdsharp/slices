import TwinJacobsthal.Pass96VRun6_011
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket99478 : Bracket 99478 (18847009777,18847017603) := by
  have hr : runFast 99222 256 (18854980064,18854987871) = (18847009777,18847017603) := by decide +kernel
  have h := run_sound 256 vBracket99222
  change Bracket 99478 (run 99222 256 (18854980064,18854987871)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket99734 : Bracket 99734 (18837552386,18837560233) := by
  have hr : runFast 99478 256 (18847009777,18847017603) = (18837552386,18837560233) := by decide +kernel
  have h := run_sound 256 vBracket99478
  change Bracket 99734 (run 99478 256 (18847009777,18847017603)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket99990 : Bracket 99990 (18829631349,18829639215) := by
  have hr : runFast 99734 256 (18837552386,18837560233) = (18829631349,18829639215) := by decide +kernel
  have h := run_sound 256 vBracket99734
  change Bracket 99990 (run 99734 256 (18837552386,18837560233)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket100246 : Bracket 100246 (18822485886,18822493771) := by
  have hr : runFast 99990 256 (18829631349,18829639215) = (18822485886,18822493771) := by decide +kernel
  have h := run_sound 256 vBracket99990
  change Bracket 100246 (run 99990 256 (18829631349,18829639215)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket100502 : Bracket 100502 (18813862124,18813870027) := by
  have hr : runFast 100246 256 (18822485886,18822493771) = (18813862124,18813870027) := by decide +kernel
  have h := run_sound 256 vBracket100246
  change Bracket 100502 (run 100246 256 (18822485886,18822493771)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket100758 : Bracket 100758 (18806010473,18806018395) := by
  have hr : runFast 100502 256 (18813862124,18813870027) = (18806010473,18806018395) := by decide +kernel
  have h := run_sound 256 vBracket100502
  change Bracket 100758 (run 100502 256 (18813862124,18813870027)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket101014 : Bracket 101014 (18798555854,18798563791) := by
  have hr : runFast 100758 256 (18806010473,18806018395) = (18798555854,18798563791) := by decide +kernel
  have h := run_sound 256 vBracket100758
  change Bracket 101014 (run 100758 256 (18806010473,18806018395)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket101270 : Bracket 101270 (18790007645,18790015601) := by
  have hr : runFast 101014 256 (18798555854,18798563791) = (18790007645,18790015601) := by decide +kernel
  have h := run_sound 256 vBracket101014
  change Bracket 101270 (run 101014 256 (18798555854,18798563791)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket101526 : Bracket 101526 (18780743721,18780751701) := by
  have hr : runFast 101270 256 (18790007645,18790015601) = (18780743721,18780751701) := by decide +kernel
  have h := run_sound 256 vBracket101270
  change Bracket 101526 (run 101270 256 (18790007645,18790015601)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket101782 : Bracket 101782 (18771876924,18771884927) := by
  have hr : runFast 101526 256 (18780743721,18780751701) = (18771876924,18771884927) := by decide +kernel
  have h := run_sound 256 vBracket101526
  change Bracket 101782 (run 101526 256 (18780743721,18780751701)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket102038 : Bracket 102038 (18762669783,18762677804) := by
  have hr : runFast 101782 256 (18771876924,18771884927) = (18762669783,18762677804) := by decide +kernel
  have h := run_sound 256 vBracket101782
  change Bracket 102038 (run 101782 256 (18771876924,18771884927)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket102294 : Bracket 102294 (18753122008,18753130051) := by
  have hr : runFast 102038 256 (18762669783,18762677804) = (18753122008,18753130051) := by decide +kernel
  have h := run_sound 256 vBracket102038
  change Bracket 102294 (run 102038 256 (18762669783,18762677804)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
