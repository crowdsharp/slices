import TwinJacobsthal.Pass96VRun6_003
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket76667 : Bracket 76667 (19731053652,19731059805) := by
  have hr : runFast 76411 256 (19742400833,19742406972) = (19731053652,19731059805) := by decide +kernel
  have h := run_sound 256 vBracket76411
  change Bracket 76667 (run 76411 256 (19742400833,19742406972)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket76923 : Bracket 76923 (19719238501,19719244673) := by
  have hr : runFast 76667 256 (19731053652,19731059805) = (19719238501,19719244673) := by decide +kernel
  have h := run_sound 256 vBracket76667
  change Bracket 76923 (run 76667 256 (19731053652,19731059805)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket77179 : Bracket 77179 (19709004424,19709010614) := by
  have hr : runFast 76923 256 (19719238501,19719244673) = (19709004424,19709010614) := by decide +kernel
  have h := run_sound 256 vBracket76923
  change Bracket 77179 (run 76923 256 (19719238501,19719244673)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket77435 : Bracket 77435 (19696260863,19696267075) := by
  have hr : runFast 77179 256 (19709004424,19709010614) = (19696260863,19696267075) := by decide +kernel
  have h := run_sound 256 vBracket77179
  change Bracket 77435 (run 77179 256 (19709004424,19709010614)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket77691 : Bracket 77691 (19682045838,19682052073) := by
  have hr : runFast 77435 256 (19696260863,19696267075) = (19682045838,19682052073) := by decide +kernel
  have h := run_sound 256 vBracket77435
  change Bracket 77691 (run 77435 256 (19696260863,19696267075)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket77947 : Bracket 77947 (19670917498,19670923750) := by
  have hr : runFast 77691 256 (19682045838,19682052073) = (19670917498,19670923750) := by decide +kernel
  have h := run_sound 256 vBracket77691
  change Bracket 77947 (run 77691 256 (19682045838,19682052073)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket78203 : Bracket 78203 (19659332105,19659338377) := by
  have hr : runFast 77947 256 (19670917498,19670923750) = (19659332105,19659338377) := by decide +kernel
  have h := run_sound 256 vBracket77947
  change Bracket 78203 (run 77947 256 (19670917498,19670923750)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket78459 : Bracket 78459 (19650297329,19650303615) := by
  have hr : runFast 78203 256 (19659332105,19659338377) = (19650297329,19650303615) := by decide +kernel
  have h := run_sound 256 vBracket78203
  change Bracket 78459 (run 78203 256 (19659332105,19659338377)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket78715 : Bracket 78715 (19638297938,19638304244) := by
  have hr : runFast 78459 256 (19650297329,19650303615) = (19638297938,19638304244) := by decide +kernel
  have h := run_sound 256 vBracket78459
  change Bracket 78715 (run 78459 256 (19650297329,19650303615)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket78971 : Bracket 78971 (19627838601,19627844924) := by
  have hr : runFast 78715 256 (19638297938,19638304244) = (19627838601,19627844924) := by decide +kernel
  have h := run_sound 256 vBracket78715
  change Bracket 78971 (run 78715 256 (19638297938,19638304244)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket79227 : Bracket 79227 (19617915799,19617922138) := by
  have hr : runFast 78971 256 (19627838601,19627844924) = (19617915799,19617922138) := by decide +kernel
  have h := run_sound 256 vBracket78971
  change Bracket 79227 (run 78971 256 (19627838601,19627844924)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket79483 : Bracket 79483 (19605557328,19605563685) := by
  have hr : runFast 79227 256 (19617915799,19617922138) = (19605557328,19605563685) := by decide +kernel
  have h := run_sound 256 vBracket79227
  change Bracket 79483 (run 79227 256 (19617915799,19617922138)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
