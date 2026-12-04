import TwinJacobsthal.Pass96VRun6_020
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket125357 : Bracket 125357 (18113936122,18113945818) := by
  have hr : runFast 125101 256 (18121170645,18121180320) = (18113936122,18113945818) := by decide +kernel
  have h := run_sound 256 vBracket125101
  change Bracket 125357 (run 125101 256 (18121170645,18121180320)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket125613 : Bracket 125613 (18108739593,18108749305) := by
  have hr : runFast 125357 256 (18113936122,18113945818) = (18108739593,18108749305) := by decide +kernel
  have h := run_sound 256 vBracket125357
  change Bracket 125613 (run 125357 256 (18113936122,18113945818)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket125869 : Bracket 125869 (18101538812,18101548545) := by
  have hr : runFast 125613 256 (18108739593,18108749305) = (18101538812,18101548545) := by decide +kernel
  have h := run_sound 256 vBracket125613
  change Bracket 125869 (run 125613 256 (18108739593,18108749305)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket126125 : Bracket 126125 (18094931065,18094940818) := by
  have hr : runFast 125869 256 (18101538812,18101548545) = (18094931065,18094940818) := by decide +kernel
  have h := run_sound 256 vBracket125869
  change Bracket 126125 (run 125869 256 (18101538812,18101548545)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket126381 : Bracket 126381 (18088625659,18088635431) := by
  have hr : runFast 126125 256 (18094931065,18094940818) = (18088625659,18088635431) := by decide +kernel
  have h := run_sound 256 vBracket126125
  change Bracket 126381 (run 126125 256 (18094931065,18094940818)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket126637 : Bracket 126637 (18082621407,18082631200) := by
  have hr : runFast 126381 256 (18088625659,18088635431) = (18082621407,18082631200) := by decide +kernel
  have h := run_sound 256 vBracket126381
  change Bracket 126637 (run 126381 256 (18088625659,18088635431)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket126893 : Bracket 126893 (18076915980,18076925792) := by
  have hr : runFast 126637 256 (18082621407,18082631200) = (18076915980,18076925792) := by decide +kernel
  have h := run_sound 256 vBracket126637
  change Bracket 126893 (run 126637 256 (18082621407,18082631200)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket127149 : Bracket 127149 (18072078112,18072087936) := by
  have hr : runFast 126893 256 (18076915980,18076925792) = (18072078112,18072087936) := by decide +kernel
  have h := run_sound 256 vBracket126893
  change Bracket 127149 (run 126893 256 (18076915980,18076925792)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket127405 : Bracket 127405 (18065547766,18065557610) := by
  have hr : runFast 127149 256 (18072078112,18072087936) = (18065547766,18065557610) := by decide +kernel
  have h := run_sound 256 vBracket127149
  change Bracket 127405 (run 127149 256 (18072078112,18072087936)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket127661 : Bracket 127661 (18059600267,18059610127) := by
  have hr : runFast 127405 256 (18065547766,18065557610) = (18059600267,18059610127) := by decide +kernel
  have h := run_sound 256 vBracket127405
  change Bracket 127661 (run 127405 256 (18065547766,18065557610)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket127917 : Bracket 127917 (18052251891,18052261773) := by
  have hr : runFast 127661 256 (18059600267,18059610127) = (18052251891,18052261773) := by decide +kernel
  have h := run_sound 256 vBracket127661
  change Bracket 127917 (run 127661 256 (18059600267,18059610127)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket128173 : Bracket 128173 (18047459127,18047469025) := by
  have hr : runFast 127917 256 (18052251891,18052261773) = (18047459127,18047469025) := by decide +kernel
  have h := run_sound 256 vBracket127917
  change Bracket 128173 (run 127917 256 (18052251891,18052261773)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
