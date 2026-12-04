import TwinJacobsthal.Pass96VRun6_030
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket154402 : Bracket 154402 (17485895306,17485907065) := by
  have hr : runFast 154146 256 (17491110093,17491121834) = (17485895306,17485907065) := by decide +kernel
  have h := run_sound 256 vBracket154146
  change Bracket 154402 (run 154146 256 (17491110093,17491121834)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket154658 : Bracket 154658 (17481595926,17481607703) := by
  have hr : runFast 154402 256 (17485895306,17485907065) = (17481595926,17481607703) := by decide +kernel
  have h := run_sound 256 vBracket154402
  change Bracket 154658 (run 154402 256 (17485895306,17485907065)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket154914 : Bracket 154914 (17476401213,17476413011) := by
  have hr : runFast 154658 256 (17481595926,17481607703) = (17476401213,17476413011) := by decide +kernel
  have h := run_sound 256 vBracket154658
  change Bracket 154914 (run 154658 256 (17481595926,17481607703)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket155170 : Bracket 155170 (17471892983,17471904799) := by
  have hr : runFast 154914 256 (17476401213,17476413011) = (17471892983,17471904799) := by decide +kernel
  have h := run_sound 256 vBracket154914
  change Bracket 155170 (run 154914 256 (17476401213,17476413011)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket155426 : Bracket 155426 (17466718583,17466730416) := by
  have hr : runFast 155170 256 (17471892983,17471904799) = (17466718583,17466730416) := by decide +kernel
  have h := run_sound 256 vBracket155170
  change Bracket 155426 (run 155170 256 (17471892983,17471904799)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket155682 : Bracket 155682 (17461778935,17461790783) := by
  have hr : runFast 155426 256 (17466718583,17466730416) = (17461778935,17461790783) := by decide +kernel
  have h := run_sound 256 vBracket155426
  change Bracket 155682 (run 155426 256 (17466718583,17466730416)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket155938 : Bracket 155938 (17455951468,17455963338) := by
  have hr : runFast 155682 256 (17461778935,17461790783) = (17455951468,17455963338) := by decide +kernel
  have h := run_sound 256 vBracket155682
  change Bracket 155938 (run 155682 256 (17461778935,17461790783)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket156194 : Bracket 156194 (17452596698,17452608581) := by
  have hr : runFast 155938 256 (17455951468,17455963338) = (17452596698,17452608581) := by decide +kernel
  have h := run_sound 256 vBracket155938
  change Bracket 156194 (run 155938 256 (17455951468,17455963338)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket156450 : Bracket 156450 (17448577642,17448589540) := by
  have hr : runFast 156194 256 (17452596698,17452608581) = (17448577642,17448589540) := by decide +kernel
  have h := run_sound 256 vBracket156194
  change Bracket 156450 (run 156194 256 (17452596698,17452608581)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket156706 : Bracket 156706 (17443675672,17443687589) := by
  have hr : runFast 156450 256 (17448577642,17448589540) = (17443675672,17443687589) := by decide +kernel
  have h := run_sound 256 vBracket156450
  change Bracket 156706 (run 156450 256 (17448577642,17448589540)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket156962 : Bracket 156962 (17439671753,17439683684) := by
  have hr : runFast 156706 256 (17443675672,17443687589) = (17439671753,17439683684) := by decide +kernel
  have h := run_sound 256 vBracket156706
  change Bracket 156962 (run 156706 256 (17443675672,17443687589)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket157218 : Bracket 157218 (17434343829,17434355779) := by
  have hr : runFast 156962 256 (17439671753,17439683684) = (17434343829,17434355779) := by decide +kernel
  have h := run_sound 256 vBracket156962
  change Bracket 157218 (run 156962 256 (17439671753,17439683684)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
