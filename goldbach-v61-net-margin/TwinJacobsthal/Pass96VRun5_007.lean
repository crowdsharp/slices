import TwinJacobsthal.Pass96VRun5_006
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket33166 : Bracket 33166 (23024945817,23024948680) := by
  have hr : runFast 32910 256 (23064018223,23064021067) = (23024945817,23024948680) := by decide +kernel
  have h := run_sound 256 vBracket32910
  change Bracket 33166 (run 32910 256 (23064018223,23064021067)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket33422 : Bracket 33422 (22990400326,22990403209) := by
  have hr : runFast 33166 256 (23024945817,23024948680) = (22990400326,22990403209) := by decide +kernel
  have h := run_sound 256 vBracket33166
  change Bracket 33422 (run 33166 256 (23024945817,23024948680)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket33678 : Bracket 33678 (22952064676,22952067581) := by
  have hr : runFast 33422 256 (22990400326,22990403209) = (22952064676,22952067581) := by decide +kernel
  have h := run_sound 256 vBracket33422
  change Bracket 33678 (run 33422 256 (22990400326,22990403209)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket33934 : Bracket 33934 (22916786726,22916789654) := by
  have hr : runFast 33678 256 (22952064676,22952067581) = (22916786726,22916789654) := by decide +kernel
  have h := run_sound 256 vBracket33678
  change Bracket 33934 (run 33678 256 (22952064676,22952067581)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket34190 : Bracket 34190 (22889895246,22889898193) := by
  have hr : runFast 33934 256 (22916786726,22916789654) = (22889895246,22889898193) := by decide +kernel
  have h := run_sound 256 vBracket33934
  change Bracket 34190 (run 33934 256 (22916786726,22916789654)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket34315 : Bracket 34315 (22871196512,22871199467) := by
  have hr : runFast 34190 125 (22889895246,22889898193) = (22871196512,22871199467) := by decide +kernel
  have h := run_sound 125 vBracket34190
  change Bracket 34315 (run 34190 125 (22889895246,22889898193)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket34316 : Bracket 34316 (22871196512,22871199467) := by
  have hr : runFast 34315 1 (22871196512,22871199467) = (22871196512,22871199467) := by decide +kernel
  have h := run_sound 1 vBracket34315
  change Bracket 34316 (run 34315 1 (22871196512,22871199467)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket34572 : Bracket 34572 (22838016732,22838019708) := by
  have hr : runFast 34316 256 (22871196512,22871199467) = (22838016732,22838019708) := by decide +kernel
  have h := run_sound 256 vBracket34316
  change Bracket 34572 (run 34316 256 (22871196512,22871199467)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket34828 : Bracket 34828 (22805121717,22805124715) := by
  have hr : runFast 34572 256 (22838016732,22838019708) = (22805121717,22805124715) := by decide +kernel
  have h := run_sound 256 vBracket34572
  change Bracket 34828 (run 34572 256 (22838016732,22838019708)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket35084 : Bracket 35084 (22775129906,22775132923) := by
  have hr : runFast 34828 256 (22805121717,22805124715) = (22775129906,22775132923) := by decide +kernel
  have h := run_sound 256 vBracket34828
  change Bracket 35084 (run 34828 256 (22805121717,22805124715)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket35340 : Bracket 35340 (22742812362,22742815402) := by
  have hr : runFast 35084 256 (22775129906,22775132923) = (22742812362,22742815402) := by decide +kernel
  have h := run_sound 256 vBracket35084
  change Bracket 35340 (run 35084 256 (22775129906,22775132923)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket35596 : Bracket 35596 (22710782225,22710785284) := by
  have hr : runFast 35340 256 (22742812362,22742815402) = (22710782225,22710785284) := by decide +kernel
  have h := run_sound 256 vBracket35340
  change Bracket 35596 (run 35340 256 (22742812362,22742815402)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
