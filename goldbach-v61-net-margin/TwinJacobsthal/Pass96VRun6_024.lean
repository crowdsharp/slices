import TwinJacobsthal.Pass96VRun6_023
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket134086 : Bracket 134086 (17908908388,17908918684) := by
  have hr : runFast 133830 256 (17914256345,17914266624) = (17908908388,17908918684) := by decide +kernel
  have h := run_sound 256 vBracket133830
  change Bracket 134086 (run 133830 256 (17914256345,17914266624)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket134342 : Bracket 134342 (17902505013,17902515330) := by
  have hr : runFast 134086 256 (17908908388,17908918684) = (17902505013,17902515330) := by decide +kernel
  have h := run_sound 256 vBracket134086
  change Bracket 134342 (run 134086 256 (17908908388,17908918684)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket134598 : Bracket 134598 (17897180291,17897190622) := by
  have hr : runFast 134342 256 (17902505013,17902515330) = (17897180291,17897190622) := by decide +kernel
  have h := run_sound 256 vBracket134342
  change Bracket 134598 (run 134342 256 (17902505013,17902515330)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket134854 : Bracket 134854 (17892664503,17892674849) := by
  have hr : runFast 134598 256 (17897180291,17897190622) = (17892664503,17892674849) := by decide +kernel
  have h := run_sound 256 vBracket134598
  change Bracket 134854 (run 134598 256 (17897180291,17897190622)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket135110 : Bracket 135110 (17886832791,17886843156) := by
  have hr : runFast 134854 256 (17892664503,17892674849) = (17886832791,17886843156) := by decide +kernel
  have h := run_sound 256 vBracket134854
  change Bracket 135110 (run 134854 256 (17892664503,17892674849)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket135366 : Bracket 135366 (17881014468,17881024852) := by
  have hr : runFast 135110 256 (17886832791,17886843156) = (17881014468,17881024852) := by decide +kernel
  have h := run_sound 256 vBracket135110
  change Bracket 135366 (run 135110 256 (17886832791,17886843156)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket135622 : Bracket 135622 (17873889823,17873900233) := by
  have hr : runFast 135366 256 (17881014468,17881024852) = (17873889823,17873900233) := by decide +kernel
  have h := run_sound 256 vBracket135366
  change Bracket 135622 (run 135366 256 (17881014468,17881024852)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket135878 : Bracket 135878 (17868359965,17868370391) := by
  have hr : runFast 135622 256 (17873889823,17873900233) = (17868359965,17868370391) := by decide +kernel
  have h := run_sound 256 vBracket135622
  change Bracket 135878 (run 135622 256 (17873889823,17873900233)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket136005 : Bracket 136005 (17865993865,17866004299) := by
  have hr : runFast 135878 127 (17868359965,17868370391) = (17865993865,17866004299) := by decide +kernel
  have h := run_sound 127 vBracket135878
  change Bracket 136005 (run 135878 127 (17868359965,17868370391)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket136006 : Bracket 136006 (17865993865,17866004299) := by
  have hr : runFast 136005 1 (17865993865,17866004299) = (17865993865,17866004299) := by decide +kernel
  have h := run_sound 1 vBracket136005
  change Bracket 136006 (run 136005 1 (17865993865,17866004299)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket136262 : Bracket 136262 (17860220354,17860230808) := by
  have hr : runFast 136006 256 (17865993865,17866004299) = (17860220354,17860230808) := by decide +kernel
  have h := run_sound 256 vBracket136006
  change Bracket 136262 (run 136006 256 (17865993865,17866004299)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket136518 : Bracket 136518 (17852888675,17852899155) := by
  have hr : runFast 136262 256 (17860220354,17860230808) = (17852888675,17852899155) := by decide +kernel
  have h := run_sound 256 vBracket136262
  change Bracket 136518 (run 136262 256 (17860220354,17860230808)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
