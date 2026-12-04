import TwinJacobsthal.Pass96VRun6_022
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket131014 : Bracket 131014 (17978490815,17978500908) := by
  have hr : runFast 130758 256 (17983711303,17983721381) = (17978490815,17978500908) := by decide +kernel
  have h := run_sound 256 vBracket130758
  change Bracket 131014 (run 130758 256 (17983711303,17983721381)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket131270 : Bracket 131270 (17973282265,17973292370) := by
  have hr : runFast 131014 256 (17978490815,17978500908) = (17973282265,17973292370) := by decide +kernel
  have h := run_sound 256 vBracket131014
  change Bracket 131270 (run 131014 256 (17978490815,17978500908)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket131526 : Bracket 131526 (17966991709,17967001830) := by
  have hr : runFast 131270 256 (17973282265,17973292370) = (17966991709,17967001830) := by decide +kernel
  have h := run_sound 256 vBracket131270
  change Bracket 131526 (run 131270 256 (17973282265,17973292370)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket131782 : Bracket 131782 (17960989000,17960999139) := by
  have hr : runFast 131526 256 (17966991709,17967001830) = (17960989000,17960999139) := by decide +kernel
  have h := run_sound 256 vBracket131526
  change Bracket 131782 (run 131526 256 (17966991709,17967001830)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket132038 : Bracket 132038 (17955815379,17955825535) := by
  have hr : runFast 131782 256 (17960989000,17960999139) = (17955815379,17955825535) := by decide +kernel
  have h := run_sound 256 vBracket131782
  change Bracket 132038 (run 131782 256 (17960989000,17960999139)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket132294 : Bracket 132294 (17950110380,17950120551) := by
  have hr : runFast 132038 256 (17955815379,17955825535) = (17950110380,17950120551) := by decide +kernel
  have h := run_sound 256 vBracket132038
  change Bracket 132294 (run 132038 256 (17955815379,17955825535)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket132550 : Bracket 132550 (17943605501,17943615691) := by
  have hr : runFast 132294 256 (17950110380,17950120551) = (17943605501,17943615691) := by decide +kernel
  have h := run_sound 256 vBracket132294
  change Bracket 132550 (run 132294 256 (17950110380,17950120551)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket132806 : Bracket 132806 (17937385645,17937395854) := by
  have hr : runFast 132550 256 (17943605501,17943615691) = (17937385645,17937395854) := by decide +kernel
  have h := run_sound 256 vBracket132550
  change Bracket 132806 (run 132550 256 (17943605501,17943615691)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket133062 : Bracket 133062 (17931719152,17931729378) := by
  have hr : runFast 132806 256 (17937385645,17937395854) = (17931719152,17931729378) := by decide +kernel
  have h := run_sound 256 vBracket132806
  change Bracket 133062 (run 132806 256 (17937385645,17937395854)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket133318 : Bracket 133318 (17925526731,17925536976) := by
  have hr : runFast 133062 256 (17931719152,17931729378) = (17925526731,17925536976) := by decide +kernel
  have h := run_sound 256 vBracket133062
  change Bracket 133318 (run 133062 256 (17931719152,17931729378)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket133574 : Bracket 133574 (17919616639,17919626903) := by
  have hr : runFast 133318 256 (17925526731,17925536976) = (17919616639,17919626903) := by decide +kernel
  have h := run_sound 256 vBracket133318
  change Bracket 133574 (run 133318 256 (17925526731,17925536976)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket133830 : Bracket 133830 (17914256345,17914266624) := by
  have hr : runFast 133574 256 (17919616639,17919626903) = (17914256345,17914266624) := by decide +kernel
  have h := run_sound 256 vBracket133574
  change Bracket 133830 (run 133574 256 (17919616639,17919626903)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
