import TwinJacobsthal.Pass96VRun2_000

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket427 : Bracket 427 (67334367747,67334367807) := by
  have hr : run 402 25 (68314316301,68314316358) = (67334367747,67334367807) := by decide +kernel
  have h := run_sound 25 vBracket402
  change Bracket 427 (run 402 25 (68314316301,68314316358)) at h
  rwa [hr] at h

theorem vBracket428 : Bracket 428 (67334367747,67334367807) := by
  have hr : run 427 1 (67334367747,67334367807) = (67334367747,67334367807) := by decide +kernel
  have h := run_sound 1 vBracket427
  change Bracket 428 (run 427 1 (67334367747,67334367807)) at h
  rwa [hr] at h

theorem vBracket453 : Bracket 453 (65814129964,65814130027) := by
  have hr : run 428 25 (67334367747,67334367807) = (65814129964,65814130027) := by decide +kernel
  have h := run_sound 25 vBracket428
  change Bracket 453 (run 428 25 (67334367747,67334367807)) at h
  rwa [hr] at h

theorem vBracket454 : Bracket 454 (65814129964,65814130027) := by
  have hr : run 453 1 (65814129964,65814130027) = (65814129964,65814130027) := by decide +kernel
  have h := run_sound 1 vBracket453
  change Bracket 454 (run 453 1 (65814129964,65814130027)) at h
  rwa [hr] at h

theorem vBracket486 : Bracket 486 (64411731442,64411731508) := by
  have hr : run 454 32 (65814129964,65814130027) = (64411731442,64411731508) := by decide +kernel
  have h := run_sound 32 vBracket454
  change Bracket 486 (run 454 32 (65814129964,65814130027)) at h
  rwa [hr] at h

theorem vBracket487 : Bracket 487 (64411731442,64411731508) := by
  have hr : run 486 1 (64411731442,64411731508) = (64411731442,64411731508) := by decide +kernel
  have h := run_sound 1 vBracket486
  change Bracket 487 (run 486 1 (64411731442,64411731508)) at h
  rwa [hr] at h

theorem vBracket519 : Bracket 519 (63127832611,63127832682) := by
  have hr : run 487 32 (64411731442,64411731508) = (63127832611,63127832682) := by decide +kernel
  have h := run_sound 32 vBracket487
  change Bracket 519 (run 487 32 (64411731442,64411731508)) at h
  rwa [hr] at h

theorem vBracket520 : Bracket 520 (63127832611,63127832682) := by
  have hr : run 519 1 (63127832611,63127832682) = (63127832611,63127832682) := by decide +kernel
  have h := run_sound 1 vBracket519
  change Bracket 520 (run 519 1 (63127832611,63127832682)) at h
  rwa [hr] at h

theorem vBracket553 : Bracket 553 (62185226970,62185227043) := by
  have hr : run 520 33 (63127832611,63127832682) = (62185226970,62185227043) := by decide +kernel
  have h := run_sound 33 vBracket520
  change Bracket 553 (run 520 33 (63127832611,63127832682)) at h
  rwa [hr] at h

theorem vBracket554 : Bracket 554 (62185226970,62185227043) := by
  have hr : run 553 1 (62185226970,62185227043) = (62185226970,62185227043) := by decide +kernel
  have h := run_sound 1 vBracket553
  change Bracket 554 (run 553 1 (62185226970,62185227043)) at h
  rwa [hr] at h

theorem vBracket580 : Bracket 580 (61096799444,61096799519) := by
  have hr : run 554 26 (62185226970,62185227043) = (61096799444,61096799519) := by decide +kernel
  have h := run_sound 26 vBracket554
  change Bracket 580 (run 554 26 (62185226970,62185227043)) at h
  rwa [hr] at h

theorem vBracket581 : Bracket 581 (61096799444,61096799519) := by
  have hr : run 580 1 (61096799444,61096799519) = (61096799444,61096799519) := by decide +kernel
  have h := run_sound 1 vBracket580
  change Bracket 581 (run 580 1 (61096799444,61096799519)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
