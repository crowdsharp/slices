import TwinJacobsthal.Pass96VRun6_033
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket163327 : Bracket 163327 (17325020884,17325033265) := by
  have hr : runFast 163071 256 (17329055381,17329067745) = (17325020884,17325033265) := by decide +kernel
  have h := run_sound 256 vBracket163071
  change Bracket 163327 (run 163071 256 (17329055381,17329067745)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket163583 : Bracket 163583 (17320569487,17320581888) := by
  have hr : runFast 163327 256 (17325020884,17325033265) = (17320569487,17320581888) := by decide +kernel
  have h := run_sound 256 vBracket163327
  change Bracket 163583 (run 163327 256 (17325020884,17325033265)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket163839 : Bracket 163839 (17316337714,17316350130) := by
  have hr : runFast 163583 256 (17320569487,17320581888) = (17316337714,17316350130) := by decide +kernel
  have h := run_sound 256 vBracket163583
  change Bracket 163839 (run 163583 256 (17320569487,17320581888)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket164095 : Bracket 164095 (17311057926,17311070365) := by
  have hr : runFast 163839 256 (17316337714,17316350130) = (17311057926,17311070365) := by decide +kernel
  have h := run_sound 256 vBracket163839
  change Bracket 164095 (run 163839 256 (17316337714,17316350130)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket164351 : Bracket 164351 (17306631292,17306643752) := by
  have hr : runFast 164095 256 (17311057926,17311070365) = (17306631292,17306643752) := by decide +kernel
  have h := run_sound 256 vBracket164095
  change Bracket 164351 (run 164095 256 (17311057926,17311070365)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket164607 : Bracket 164607 (17302212101,17302224578) := by
  have hr : runFast 164351 256 (17306631292,17306643752) = (17302212101,17302224578) := by decide +kernel
  have h := run_sound 256 vBracket164351
  change Bracket 164607 (run 164351 256 (17306631292,17306643752)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket164863 : Bracket 164863 (17298011107,17298023601) := by
  have hr : runFast 164607 256 (17302212101,17302224578) = (17298011107,17298023601) := by decide +kernel
  have h := run_sound 256 vBracket164607
  change Bracket 164863 (run 164607 256 (17302212101,17302224578)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket165119 : Bracket 165119 (17294447230,17294459736) := by
  have hr : runFast 164863 256 (17298011107,17298023601) = (17294447230,17294459736) := by decide +kernel
  have h := run_sound 256 vBracket164863
  change Bracket 165119 (run 164863 256 (17298011107,17298023601)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket165375 : Bracket 165375 (17290680214,17290692735) := by
  have hr : runFast 165119 256 (17294447230,17294459736) = (17290680214,17290692735) := by decide +kernel
  have h := run_sound 256 vBracket165119
  change Bracket 165375 (run 165119 256 (17294447230,17294459736)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket165631 : Bracket 165631 (17285457336,17285469879) := by
  have hr : runFast 165375 256 (17290680214,17290692735) = (17285457336,17285469879) := by decide +kernel
  have h := run_sound 256 vBracket165375
  change Bracket 165631 (run 165375 256 (17290680214,17290692735)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket165887 : Bracket 165887 (17281286603,17281299165) := by
  have hr : runFast 165631 256 (17285457336,17285469879) = (17281286603,17281299165) := by decide +kernel
  have h := run_sound 256 vBracket165631
  change Bracket 165887 (run 165631 256 (17285457336,17285469879)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket166143 : Bracket 166143 (17278163645,17278176221) := by
  have hr : runFast 165887 256 (17281286603,17281299165) = (17278163645,17278176221) := by decide +kernel
  have h := run_sound 256 vBracket165887
  change Bracket 166143 (run 165887 256 (17281286603,17281299165)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
