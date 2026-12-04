import TwinJacobsthal.Pass96VRun6_000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket68865 : Bracket 68865 (20113133073,20113138646) := by
  have hr : runFast 68609 256 (20126013352,20126018905) = (20113133073,20113138646) := by decide +kernel
  have h := run_sound 256 vBracket68609
  change Bracket 68865 (run 68609 256 (20126013352,20126018905)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket68930 : Bracket 68930 (20107879184,20107884764) := by
  have hr : runFast 68865 65 (20113133073,20113138646) = (20107879184,20107884764) := by decide +kernel
  have h := run_sound 65 vBracket68865
  change Bracket 68930 (run 68865 65 (20113133073,20113138646)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket68931 : Bracket 68931 (20107879184,20107884764) := by
  have hr : runFast 68930 1 (20107879184,20107884764) = (20107879184,20107884764) := by decide +kernel
  have h := run_sound 1 vBracket68930
  change Bracket 68931 (run 68930 1 (20107879184,20107884764)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket69187 : Bracket 69187 (20097400433,20097406027) := by
  have hr : runFast 68931 256 (20107879184,20107884764) = (20097400433,20097406027) := by decide +kernel
  have h := run_sound 256 vBracket68931
  change Bracket 69187 (run 68931 256 (20107879184,20107884764)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket69443 : Bracket 69443 (20083486700,20083492314) := by
  have hr : runFast 69187 256 (20097400433,20097406027) = (20083486700,20083492314) := by decide +kernel
  have h := run_sound 256 vBracket69187
  change Bracket 69443 (run 69187 256 (20097400433,20097406027)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket69699 : Bracket 69699 (20073094667,20073100295) := by
  have hr : runFast 69443 256 (20083486700,20083492314) = (20073094667,20073100295) := by decide +kernel
  have h := run_sound 256 vBracket69443
  change Bracket 69699 (run 69443 256 (20083486700,20083492314)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket69955 : Bracket 69955 (20061024883,20061030530) := by
  have hr : runFast 69699 256 (20073094667,20073100295) = (20061024883,20061030530) := by decide +kernel
  have h := run_sound 256 vBracket69699
  change Bracket 69955 (run 69699 256 (20073094667,20073100295)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket70211 : Bracket 70211 (20045576154,20045581822) := by
  have hr : runFast 69955 256 (20061024883,20061030530) = (20045576154,20045581822) := by decide +kernel
  have h := run_sound 256 vBracket69955
  change Bracket 70211 (run 69955 256 (20061024883,20061030530)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket70467 : Bracket 70467 (20032471263,20032476950) := by
  have hr : runFast 70211 256 (20045576154,20045581822) = (20032471263,20032476950) := by decide +kernel
  have h := run_sound 256 vBracket70211
  change Bracket 70467 (run 70211 256 (20045576154,20045581822)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket70723 : Bracket 70723 (20019421452,20019427159) := by
  have hr : runFast 70467 256 (20032471263,20032476950) = (20019421452,20019427159) := by decide +kernel
  have h := run_sound 256 vBracket70467
  change Bracket 70723 (run 70467 256 (20032471263,20032476950)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket70979 : Bracket 70979 (20006430995,20006436724) := by
  have hr : runFast 70723 256 (20019421452,20019427159) = (20006430995,20006436724) := by decide +kernel
  have h := run_sound 256 vBracket70723
  change Bracket 70979 (run 70723 256 (20019421452,20019427159)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket71235 : Bracket 71235 (19993490032,19993495781) := by
  have hr : runFast 70979 256 (20006430995,20006436724) = (19993490032,19993495781) := by decide +kernel
  have h := run_sound 256 vBracket70979
  change Bracket 71235 (run 70979 256 (20006430995,20006436724)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
