import TwinJacobsthal.Pass96VRun6_021
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket128429 : Bracket 128429 (18040427130,18040437048) := by
  have hr : runFast 128173 256 (18047459127,18047469025) = (18040427130,18040437048) := by decide +kernel
  have h := run_sound 256 vBracket128173
  change Bracket 128429 (run 128173 256 (18047459127,18047469025)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket128685 : Bracket 128685 (18033131252,18033141189) := by
  have hr : runFast 128429 256 (18040427130,18040437048) = (18033131252,18033141189) := by decide +kernel
  have h := run_sound 256 vBracket128429
  change Bracket 128685 (run 128429 256 (18040427130,18040437048)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket128941 : Bracket 128941 (18028092466,18028102416) := by
  have hr : runFast 128685 256 (18033131252,18033141189) = (18028092466,18028102416) := by decide +kernel
  have h := run_sound 256 vBracket128685
  change Bracket 128941 (run 128685 256 (18033131252,18033141189)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket128965 : Bracket 128965 (18027253638,18027263591) := by
  have hr : runFast 128941 24 (18028092466,18028102416) = (18027253638,18027263591) := by decide +kernel
  have h := run_sound 24 vBracket128941
  change Bracket 128965 (run 128941 24 (18028092466,18028102416)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket128966 : Bracket 128966 (18027253638,18027263591) := by
  have hr : runFast 128965 1 (18027253638,18027263591) = (18027253638,18027263591) := by decide +kernel
  have h := run_sound 1 vBracket128965
  change Bracket 128966 (run 128965 1 (18027253638,18027263591)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket129222 : Bracket 129222 (18020271925,18020281901) := by
  have hr : runFast 128966 256 (18027253638,18027263591) = (18020271925,18020281901) := by decide +kernel
  have h := run_sound 256 vBracket128966
  change Bracket 129222 (run 128966 256 (18027253638,18027263591)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket129478 : Bracket 129478 (18014143358,18014153351) := by
  have hr : runFast 129222 256 (18020271925,18020281901) = (18014143358,18014153351) := by decide +kernel
  have h := run_sound 256 vBracket129222
  change Bracket 129478 (run 129222 256 (18020271925,18020281901)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket129734 : Bracket 129734 (18007749931,18007759942) := by
  have hr : runFast 129478 256 (18014143358,18014153351) = (18007749931,18007759942) := by decide +kernel
  have h := run_sound 256 vBracket129478
  change Bracket 129734 (run 129478 256 (18014143358,18014153351)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket129990 : Bracket 129990 (18002481234,18002491260) := by
  have hr : runFast 129734 256 (18007749931,18007759942) = (18002481234,18002491260) := by decide +kernel
  have h := run_sound 256 vBracket129734
  change Bracket 129990 (run 129734 256 (18007749931,18007759942)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket130246 : Bracket 130246 (17996671110,17996681148) := by
  have hr : runFast 129990 256 (18002481234,18002491260) = (17996671110,17996681148) := by decide +kernel
  have h := run_sound 256 vBracket129990
  change Bracket 130246 (run 129990 256 (18002481234,18002491260)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket130502 : Bracket 130502 (17989770404,17989780463) := by
  have hr : runFast 130246 256 (17996671110,17996681148) = (17989770404,17989780463) := by decide +kernel
  have h := run_sound 256 vBracket130246
  change Bracket 130502 (run 130246 256 (17996671110,17996681148)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket130758 : Bracket 130758 (17983711303,17983721381) := by
  have hr : runFast 130502 256 (17989770404,17989780463) = (17983711303,17983721381) := by decide +kernel
  have h := run_sound 256 vBracket130502
  change Bracket 130758 (run 130502 256 (17989770404,17989780463)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
