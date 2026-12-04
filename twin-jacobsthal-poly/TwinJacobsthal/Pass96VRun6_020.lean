import TwinJacobsthal.Pass96VRun6_019
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket122285 : Bracket 122285 (18190460168,18190469656) := by
  have hr : runFast 122284 1 (18190460168,18190469656) = (18190460168,18190469656) := by decide +kernel
  have h := run_sound 1 vBracket122284
  change Bracket 122285 (run 122284 1 (18190460168,18190469656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket122541 : Bracket 122541 (18183626557,18183636064) := by
  have hr : runFast 122285 256 (18190460168,18190469656) = (18183626557,18183636064) := by decide +kernel
  have h := run_sound 256 vBracket122285
  change Bracket 122541 (run 122285 256 (18190460168,18190469656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket122797 : Bracket 122797 (18177994618,18178004142) := by
  have hr : runFast 122541 256 (18183626557,18183636064) = (18177994618,18178004142) := by decide +kernel
  have h := run_sound 256 vBracket122541
  change Bracket 122797 (run 122541 256 (18183626557,18183636064)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket123053 : Bracket 123053 (18171488885,18171498424) := by
  have hr : runFast 122797 256 (18177994618,18178004142) = (18171488885,18171498424) := by decide +kernel
  have h := run_sound 256 vBracket122797
  change Bracket 123053 (run 122797 256 (18177994618,18178004142)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket123309 : Bracket 123309 (18165883881,18165893437) := by
  have hr : runFast 123053 256 (18171488885,18171498424) = (18165883881,18165893437) := by decide +kernel
  have h := run_sound 256 vBracket123053
  change Bracket 123309 (run 123053 256 (18171488885,18171498424)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket123565 : Bracket 123565 (18158527338,18158536910) := by
  have hr : runFast 123309 256 (18165883881,18165893437) = (18158527338,18158536910) := by decide +kernel
  have h := run_sound 256 vBracket123309
  change Bracket 123565 (run 123309 256 (18165883881,18165893437)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket123821 : Bracket 123821 (18151775515,18151785104) := by
  have hr : runFast 123565 256 (18158527338,18158536910) = (18151775515,18151785104) := by decide +kernel
  have h := run_sound 256 vBracket123565
  change Bracket 123821 (run 123565 256 (18158527338,18158536910)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket124077 : Bracket 124077 (18146210731,18146220336) := by
  have hr : runFast 123821 256 (18151775515,18151785104) = (18146210731,18146220336) := by decide +kernel
  have h := run_sound 256 vBracket123821
  change Bracket 124077 (run 123821 256 (18151775515,18151785104)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket124333 : Bracket 124333 (18139491194,18139500819) := by
  have hr : runFast 124077 256 (18146210731,18146220336) = (18139491194,18139500819) := by decide +kernel
  have h := run_sound 256 vBracket124077
  change Bracket 124333 (run 124077 256 (18146210731,18146220336)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket124589 : Bracket 124589 (18132787660,18132797302) := by
  have hr : runFast 124333 256 (18139491194,18139500819) = (18132787660,18132797302) := by decide +kernel
  have h := run_sound 256 vBracket124333
  change Bracket 124589 (run 124333 256 (18139491194,18139500819)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket124845 : Bracket 124845 (18126101532,18126111192) := by
  have hr : runFast 124589 256 (18132787660,18132797302) = (18126101532,18126111192) := by decide +kernel
  have h := run_sound 256 vBracket124589
  change Bracket 124845 (run 124589 256 (18132787660,18132797302)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket125101 : Bracket 125101 (18121170645,18121180320) := by
  have hr : runFast 124845 256 (18126101532,18126111192) = (18121170645,18121180320) := by decide +kernel
  have h := run_sound 256 vBracket124845
  change Bracket 125101 (run 124845 256 (18126101532,18126111192)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
