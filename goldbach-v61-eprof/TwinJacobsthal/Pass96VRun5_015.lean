import TwinJacobsthal.Pass96VRun5_014
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket53970 : Bracket 53970 (21018648533,21018652991) := by
  have hr : runFast 53714 256 (21038175367,21038179804) = (21018648533,21018652991) := by decide +kernel
  have h := run_sound 256 vBracket53714
  change Bracket 53970 (run 53714 256 (21038175367,21038179804)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket54016 : Bracket 54016 (21014756549,21014761011) := by
  have hr : runFast 53970 46 (21018648533,21018652991) = (21014756549,21014761011) := by decide +kernel
  have h := run_sound 46 vBracket53970
  change Bracket 54016 (run 53970 46 (21018648533,21018652991)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket54017 : Bracket 54017 (21014756549,21014761011) := by
  have hr : runFast 54016 1 (21014756549,21014761011) = (21014756549,21014761011) := by decide +kernel
  have h := run_sound 1 vBracket54016
  change Bracket 54017 (run 54016 1 (21014756549,21014761011)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket54273 : Bracket 54273 (21001563481,21001567955) := by
  have hr : runFast 54017 256 (21014756549,21014761011) = (21001563481,21001567955) := by decide +kernel
  have h := run_sound 256 vBracket54017
  change Bracket 54273 (run 54017 256 (21014756549,21014761011)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket54529 : Bracket 54529 (20979955720,20979960217) := by
  have hr : runFast 54273 256 (21001563481,21001567955) = (20979955720,20979960217) := by decide +kernel
  have h := run_sound 256 vBracket54273
  change Bracket 54529 (run 54273 256 (21001563481,21001567955)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket54785 : Bracket 54785 (20960768520,20960773034) := by
  have hr : runFast 54529 256 (20979955720,20979960217) = (20960768520,20960773034) := by decide +kernel
  have h := run_sound 256 vBracket54529
  change Bracket 54785 (run 54529 256 (20979955720,20979960217)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket55041 : Bracket 55041 (20945505752,20945510284) := by
  have hr : runFast 54785 256 (20960768520,20960773034) = (20945505752,20945510284) := by decide +kernel
  have h := run_sound 256 vBracket54785
  change Bracket 55041 (run 54785 256 (20960768520,20960773034)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket55297 : Bracket 55297 (20928044809,20928049360) := by
  have hr : runFast 55041 256 (20945505752,20945510284) = (20928044809,20928049360) := by decide +kernel
  have h := run_sound 256 vBracket55041
  change Bracket 55297 (run 55041 256 (20945505752,20945510284)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket55553 : Bracket 55553 (20912190367,20912194935) := by
  have hr : runFast 55297 256 (20928044809,20928049360) = (20912190367,20912194935) := by decide +kernel
  have h := run_sound 256 vBracket55297
  change Bracket 55553 (run 55297 256 (20928044809,20928049360)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket55809 : Bracket 55809 (20893420685,20893425275) := by
  have hr : runFast 55553 256 (20912190367,20912194935) = (20893420685,20893425275) := by decide +kernel
  have h := run_sound 256 vBracket55553
  change Bracket 55809 (run 55553 256 (20912190367,20912194935)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket56065 : Bracket 56065 (20873999571,20874004183) := by
  have hr : runFast 55809 256 (20893420685,20893425275) = (20873999571,20874004183) := by decide +kernel
  have h := run_sound 256 vBracket55809
  change Bracket 56065 (run 55809 256 (20893420685,20893425275)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket56321 : Bracket 56321 (20856915996,20856920627) := by
  have hr : runFast 56065 256 (20873999571,20874004183) = (20856915996,20856920627) := by decide +kernel
  have h := run_sound 256 vBracket56065
  change Bracket 56321 (run 56065 256 (20873999571,20874004183)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
