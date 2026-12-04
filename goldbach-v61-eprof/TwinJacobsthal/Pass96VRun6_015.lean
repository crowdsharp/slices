import TwinJacobsthal.Pass96VRun6_014
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket108192 : Bracket 108192 (18577536550,18577545007) := by
  have hr : runFast 107936 256 (18585446088,18585454525) = (18577536550,18577545007) := by decide +kernel
  have h := run_sound 256 vBracket107936
  change Bracket 108192 (run 107936 256 (18585446088,18585454525)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket108448 : Bracket 108448 (18569990689,18569999161) := by
  have hr : runFast 108192 256 (18577536550,18577545007) = (18569990689,18569999161) := by decide +kernel
  have h := run_sound 256 vBracket108192
  change Bracket 108448 (run 108192 256 (18577536550,18577545007)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket108704 : Bracket 108704 (18563491151,18563499637) := by
  have hr : runFast 108448 256 (18569990689,18569999161) = (18563491151,18563499637) := by decide +kernel
  have h := run_sound 256 vBracket108448
  change Bracket 108704 (run 108448 256 (18569990689,18569999161)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket108960 : Bracket 108960 (18553942599,18553951111) := by
  have hr : runFast 108704 256 (18563491151,18563499637) = (18553942599,18553951111) := by decide +kernel
  have h := run_sound 256 vBracket108704
  change Bracket 108960 (run 108704 256 (18563491151,18563499637)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket109216 : Bracket 109216 (18545780711,18545789246) := by
  have hr : runFast 108960 256 (18553942599,18553951111) = (18545780711,18545789246) := by decide +kernel
  have h := run_sound 256 vBracket108960
  change Bracket 109216 (run 108960 256 (18553942599,18553951111)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket109472 : Bracket 109472 (18537981665,18537990218) := by
  have hr : runFast 109216 256 (18545780711,18545789246) = (18537981665,18537990218) := by decide +kernel
  have h := run_sound 256 vBracket109216
  change Bracket 109472 (run 109216 256 (18545780711,18545789246)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket109728 : Bracket 109728 (18530878628,18530887198) := by
  have hr : runFast 109472 256 (18537981665,18537990218) = (18530878628,18530887198) := by decide +kernel
  have h := run_sound 256 vBracket109472
  change Bracket 109728 (run 109472 256 (18537981665,18537990218)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket109984 : Bracket 109984 (18523120830,18523129421) := by
  have hr : runFast 109728 256 (18530878628,18530887198) = (18523120830,18523129421) := by decide +kernel
  have h := run_sound 256 vBracket109728
  change Bracket 109984 (run 109728 256 (18530878628,18530887198)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket110005 : Bracket 110005 (18522784006,18522792598) := by
  have hr : runFast 109984 21 (18523120830,18523129421) = (18522784006,18522792598) := by decide +kernel
  have h := run_sound 21 vBracket109984
  change Bracket 110005 (run 109984 21 (18523120830,18523129421)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket110006 : Bracket 110006 (18522784006,18522792598) := by
  have hr : runFast 110005 1 (18522784006,18522792598) = (18522784006,18522792598) := by decide +kernel
  have h := run_sound 1 vBracket110005
  change Bracket 110006 (run 110005 1 (18522784006,18522792598)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket110262 : Bracket 110262 (18517066324,18517074931) := by
  have hr : runFast 110006 256 (18522784006,18522792598) = (18517066324,18517074931) := by decide +kernel
  have h := run_sound 256 vBracket110006
  change Bracket 110262 (run 110006 256 (18522784006,18522792598)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket110518 : Bracket 110518 (18510693130,18510701751) := by
  have hr : runFast 110262 256 (18517066324,18517074931) = (18510693130,18510701751) := by decide +kernel
  have h := run_sound 256 vBracket110262
  change Bracket 110518 (run 110262 256 (18517066324,18517074931)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
