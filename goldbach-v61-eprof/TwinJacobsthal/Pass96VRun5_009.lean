import TwinJacobsthal.Pass96VRun5_008
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket37970 : Bracket 37970 (22437115419,22437118661) := by
  have hr : runFast 37969 1 (22437115419,22437118661) = (22437115419,22437118661) := by decide +kernel
  have h := run_sound 1 vBracket37969
  change Bracket 37970 (run 37969 1 (22437115419,22437118661)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket38226 : Bracket 38226 (22412395599,22412398859) := by
  have hr : runFast 37970 256 (22437115419,22437118661) = (22412395599,22412398859) := by decide +kernel
  have h := run_sound 256 vBracket37970
  change Bracket 38226 (run 37970 256 (22437115419,22437118661)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket38482 : Bracket 38482 (22384355101,22384358384) := by
  have hr : runFast 38226 256 (22412395599,22412398859) = (22384355101,22384358384) := by decide +kernel
  have h := run_sound 256 vBracket38226
  change Bracket 38482 (run 38226 256 (22412395599,22412398859)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket38738 : Bracket 38738 (22355408178,22355411478) := by
  have hr : runFast 38482 256 (22384355101,22384358384) = (22355408178,22355411478) := by decide +kernel
  have h := run_sound 256 vBracket38482
  change Bracket 38738 (run 38482 256 (22384355101,22384358384)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket38994 : Bracket 38994 (22327819389,22327822707) := by
  have hr : runFast 38738 256 (22355408178,22355411478) = (22327819389,22327822707) := by decide +kernel
  have h := run_sound 256 vBracket38738
  change Bracket 38994 (run 38738 256 (22355408178,22355411478)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket39250 : Bracket 39250 (22297035424,22297038766) := by
  have hr : runFast 38994 256 (22327819389,22327822707) = (22297035424,22297038766) := by decide +kernel
  have h := run_sound 256 vBracket38994
  change Bracket 39250 (run 38994 256 (22327819389,22327822707)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket39506 : Bracket 39506 (22272135622,22272138981) := by
  have hr : runFast 39250 256 (22297035424,22297038766) = (22272135622,22272138981) := by decide +kernel
  have h := run_sound 256 vBracket39250
  change Bracket 39506 (run 39250 256 (22297035424,22297038766)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket39762 : Bracket 39762 (22246300969,22246304345) := by
  have hr : runFast 39506 256 (22272135622,22272138981) = (22246300969,22246304345) := by decide +kernel
  have h := run_sound 256 vBracket39506
  change Bracket 39762 (run 39506 256 (22272135622,22272138981)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket39948 : Bracket 39948 (22225096834,22225100226) := by
  have hr : runFast 39762 186 (22246300969,22246304345) = (22225096834,22225100226) := by decide +kernel
  have h := run_sound 186 vBracket39762
  change Bracket 39948 (run 39762 186 (22246300969,22246304345)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket39949 : Bracket 39949 (22225096834,22225100226) := by
  have hr : runFast 39948 1 (22225096834,22225100226) = (22225096834,22225100226) := by decide +kernel
  have h := run_sound 1 vBracket39948
  change Bracket 39949 (run 39948 1 (22225096834,22225100226)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket40205 : Bracket 40205 (22197388260,22197391671) := by
  have hr : runFast 39949 256 (22225096834,22225100226) = (22197388260,22197391671) := by decide +kernel
  have h := run_sound 256 vBracket39949
  change Bracket 40205 (run 39949 256 (22225096834,22225100226)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket40461 : Bracket 40461 (22177583816,22177587240) := by
  have hr : runFast 40205 256 (22197388260,22197391671) = (22177583816,22177587240) := by decide +kernel
  have h := run_sound 256 vBracket40205
  change Bracket 40461 (run 40205 256 (22197388260,22197391671)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
