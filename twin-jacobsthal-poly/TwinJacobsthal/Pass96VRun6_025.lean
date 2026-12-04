import TwinJacobsthal.Pass96VRun6_024
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket136774 : Bracket 136774 (17846356981,17846367479) := by
  have hr : runFast 136518 256 (17852888675,17852899155) = (17846356981,17846367479) := by decide +kernel
  have h := run_sound 256 vBracket136518
  change Bracket 136774 (run 136518 256 (17852888675,17852899155)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket137030 : Bracket 137030 (17840622587,17840633104) := by
  have hr : runFast 136774 256 (17846356981,17846367479) = (17840622587,17840633104) := by decide +kernel
  have h := run_sound 256 vBracket136774
  change Bracket 137030 (run 136774 256 (17846356981,17846367479)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket137286 : Bracket 137286 (17835420968,17835431503) := by
  have hr : runFast 137030 256 (17840622587,17840633104) = (17835420968,17835431503) := by decide +kernel
  have h := run_sound 256 vBracket137030
  change Bracket 137286 (run 137030 256 (17840622587,17840633104)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket137542 : Bracket 137542 (17829451409,17829461964) := by
  have hr : runFast 137286 256 (17835420968,17835431503) = (17829451409,17829461964) := by decide +kernel
  have h := run_sound 256 vBracket137286
  change Bracket 137542 (run 137286 256 (17835420968,17835431503)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket137798 : Bracket 137798 (17824530815,17824541386) := by
  have hr : runFast 137542 256 (17829451409,17829461964) = (17824530815,17824541386) := by decide +kernel
  have h := run_sound 256 vBracket137542
  change Bracket 137798 (run 137542 256 (17829451409,17829461964)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket138054 : Bracket 138054 (17819362214,17819372803) := by
  have hr : runFast 137798 256 (17824530815,17824541386) = (17819362214,17819372803) := by decide +kernel
  have h := run_sound 256 vBracket137798
  change Bracket 138054 (run 137798 256 (17824530815,17824541386)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket138310 : Bracket 138310 (17813688473,17813699080) := by
  have hr : runFast 138054 256 (17819362214,17819372803) = (17813688473,17813699080) := by decide +kernel
  have h := run_sound 256 vBracket138054
  change Bracket 138310 (run 138054 256 (17819362214,17819372803)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket138566 : Bracket 138566 (17807512737,17807523366) := by
  have hr : runFast 138310 256 (17813688473,17813699080) = (17807512737,17807523366) := by decide +kernel
  have h := run_sound 256 vBracket138310
  change Bracket 138566 (run 138310 256 (17813688473,17813699080)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket138822 : Bracket 138822 (17801863459,17801874101) := by
  have hr : runFast 138566 256 (17807512737,17807523366) = (17801863459,17801874101) := by decide +kernel
  have h := run_sound 256 vBracket138566
  change Bracket 138822 (run 138566 256 (17807512737,17807523366)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket139078 : Bracket 139078 (17797507265,17797517922) := by
  have hr : runFast 138822 256 (17801863459,17801874101) = (17797507265,17797517922) := by decide +kernel
  have h := run_sound 256 vBracket138822
  change Bracket 139078 (run 138822 256 (17801863459,17801874101)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket139334 : Bracket 139334 (17792138667,17792149345) := by
  have hr : runFast 139078 256 (17797507265,17797517922) = (17792138667,17792149345) := by decide +kernel
  have h := run_sound 256 vBracket139078
  change Bracket 139334 (run 139078 256 (17797507265,17797517922)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket139590 : Bracket 139590 (17786270426,17786281124) := by
  have hr : runFast 139334 256 (17792138667,17792149345) = (17786270426,17786281124) := by decide +kernel
  have h := run_sound 256 vBracket139334
  change Bracket 139590 (run 139334 256 (17792138667,17792149345)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
