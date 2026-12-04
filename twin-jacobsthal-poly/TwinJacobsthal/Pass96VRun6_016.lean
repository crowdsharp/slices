import TwinJacobsthal.Pass96VRun6_015
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket110774 : Bracket 110774 (18502328816,18502337458) := by
  have hr : runFast 110518 256 (18510693130,18510701751) = (18502328816,18502337458) := by decide +kernel
  have h := run_sound 256 vBracket110518
  change Bracket 110774 (run 110518 256 (18510693130,18510701751)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket111030 : Bracket 111030 (18494655895,18494664557) := by
  have hr : runFast 110774 256 (18502328816,18502337458) = (18494655895,18494664557) := by decide +kernel
  have h := run_sound 256 vBracket110774
  change Bracket 111030 (run 110774 256 (18502328816,18502337458)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket111286 : Bracket 111286 (18487336406,18487345088) := by
  have hr : runFast 111030 256 (18494655895,18494664557) = (18487336406,18487345088) := by decide +kernel
  have h := run_sound 256 vBracket111030
  change Bracket 111286 (run 111030 256 (18494655895,18494664557)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket111542 : Bracket 111542 (18480369413,18480378113) := by
  have hr : runFast 111286 256 (18487336406,18487345088) = (18480369413,18480378113) := by decide +kernel
  have h := run_sound 256 vBracket111286
  change Bracket 111542 (run 111286 256 (18487336406,18487345088)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket111798 : Bracket 111798 (18473420898,18473429618) := by
  have hr : runFast 111542 256 (18480369413,18480378113) = (18473420898,18473429618) := by decide +kernel
  have h := run_sound 256 vBracket111542
  change Bracket 111798 (run 111542 256 (18480369413,18480378113)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket112054 : Bracket 112054 (18466488691,18466497431) := by
  have hr : runFast 111798 256 (18473420898,18473429618) = (18466488691,18466497431) := by decide +kernel
  have h := run_sound 256 vBracket111798
  change Bracket 112054 (run 111798 256 (18473420898,18473429618)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket112310 : Bracket 112310 (18457273136,18457281899) := by
  have hr : runFast 112054 256 (18466488691,18466497431) = (18457273136,18457281899) := by decide +kernel
  have h := run_sound 256 vBracket112054
  change Bracket 112310 (run 112054 256 (18466488691,18466497431)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket112566 : Bracket 112566 (18452019923,18452028698) := by
  have hr : runFast 112310 256 (18457273136,18457281899) = (18452019923,18452028698) := by decide +kernel
  have h := run_sound 256 vBracket112310
  change Bracket 112566 (run 112310 256 (18457273136,18457281899)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket112822 : Bracket 112822 (18445470428,18445479217) := by
  have hr : runFast 112566 256 (18452019923,18452028698) = (18445470428,18445479217) := by decide +kernel
  have h := run_sound 256 vBracket112566
  change Bracket 112822 (run 112566 256 (18452019923,18452028698)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket113078 : Bracket 113078 (18437633951,18437642759) := by
  have hr : runFast 112822 256 (18445470428,18445479217) = (18437633951,18437642759) := by decide +kernel
  have h := run_sound 256 vBracket112822
  change Bracket 113078 (run 112822 256 (18445470428,18445479217)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket113334 : Bracket 113334 (18428838663,18428847495) := by
  have hr : runFast 113078 256 (18437633951,18437642759) = (18428838663,18428847495) := by decide +kernel
  have h := run_sound 256 vBracket113078
  change Bracket 113334 (run 113078 256 (18437633951,18437642759)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket113590 : Bracket 113590 (18422666845,18422675692) := by
  have hr : runFast 113334 256 (18428838663,18428847495) = (18422666845,18422675692) := by decide +kernel
  have h := run_sound 256 vBracket113334
  change Bracket 113590 (run 113334 256 (18428838663,18428847495)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
