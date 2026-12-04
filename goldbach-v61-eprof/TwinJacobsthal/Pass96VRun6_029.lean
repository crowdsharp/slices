import TwinJacobsthal.Pass96VRun6_028
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket148561 : Bracket 148561 (17602921979,17602933311) := by
  have hr : runFast 148305 256 (17607903289,17607914605) = (17602921979,17602933311) := by decide +kernel
  have h := run_sound 256 vBracket148305
  change Bracket 148561 (run 148305 256 (17607903289,17607914605)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket148817 : Bracket 148817 (17598187092,17598198439) := by
  have hr : runFast 148561 256 (17602921979,17602933311) = (17598187092,17598198439) := by decide +kernel
  have h := run_sound 256 vBracket148561
  change Bracket 148817 (run 148561 256 (17602921979,17602933311)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket149073 : Bracket 149073 (17592044334,17592055704) := by
  have hr : runFast 148817 256 (17598187092,17598198439) = (17592044334,17592055704) := by decide +kernel
  have h := run_sound 256 vBracket148817
  change Bracket 149073 (run 148817 256 (17598187092,17598198439)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket149329 : Bracket 149329 (17586385190,17586396580) := by
  have hr : runFast 149073 256 (17592044334,17592055704) = (17586385190,17586396580) := by decide +kernel
  have h := run_sound 256 vBracket149073
  change Bracket 149329 (run 149073 256 (17592044334,17592055704)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket149585 : Bracket 149585 (17580032272,17580043685) := by
  have hr : runFast 149329 256 (17586385190,17586396580) = (17580032272,17580043685) := by decide +kernel
  have h := run_sound 256 vBracket149329
  change Bracket 149585 (run 149329 256 (17586385190,17586396580)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket149841 : Bracket 149841 (17575571230,17575582656) := by
  have hr : runFast 149585 256 (17580032272,17580043685) = (17575571230,17575582656) := by decide +kernel
  have h := run_sound 256 vBracket149585
  change Bracket 149841 (run 149585 256 (17580032272,17580043685)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket150097 : Bracket 150097 (17570181434,17570192881) := by
  have hr : runFast 149841 256 (17575571230,17575582656) = (17570181434,17570192881) := by decide +kernel
  have h := run_sound 256 vBracket149841
  change Bracket 150097 (run 149841 256 (17575571230,17575582656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket150353 : Bracket 150353 (17565269750,17565281213) := by
  have hr : runFast 150097 256 (17570181434,17570192881) = (17565269750,17565281213) := by decide +kernel
  have h := run_sound 256 vBracket150097
  change Bracket 150353 (run 150097 256 (17570181434,17570192881)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket150609 : Bracket 150609 (17559901151,17559912635) := by
  have hr : runFast 150353 256 (17565269750,17565281213) = (17559901151,17559912635) := by decide +kernel
  have h := run_sound 256 vBracket150353
  change Bracket 150609 (run 150353 256 (17565269750,17565281213)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket150865 : Bracket 150865 (17556173750,17556185249) := by
  have hr : runFast 150609 256 (17559901151,17559912635) = (17556173750,17556185249) := by decide +kernel
  have h := run_sound 256 vBracket150609
  change Bracket 150865 (run 150609 256 (17559901151,17559912635)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket151121 : Bracket 151121 (17550825078,17550836596) := by
  have hr : runFast 150865 256 (17556173750,17556185249) = (17550825078,17550836596) := by decide +kernel
  have h := run_sound 256 vBracket150865
  change Bracket 151121 (run 150865 256 (17556173750,17556185249)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket151329 : Bracket 151329 (17546415043,17546426578) := by
  have hr : runFast 151121 208 (17550825078,17550836596) = (17546415043,17546426578) := by decide +kernel
  have h := run_sound 208 vBracket151121
  change Bracket 151329 (run 151121 208 (17550825078,17550836596)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
