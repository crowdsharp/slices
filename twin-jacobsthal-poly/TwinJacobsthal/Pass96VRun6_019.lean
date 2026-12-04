import TwinJacobsthal.Pass96VRun6_018
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket119575 : Bracket 119575 (18264016875,18264026158) := by
  have hr : runFast 119319 256 (18269215478,18269224748) = (18264016875,18264026158) := by decide +kernel
  have h := run_sound 256 vBracket119319
  change Bracket 119575 (run 119319 256 (18269215478,18269224748)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket119831 : Bracket 119831 (18256389845,18256399151) := by
  have hr : runFast 119575 256 (18264016875,18264026158) = (18256389845,18256399151) := by decide +kernel
  have h := run_sound 256 vBracket119575
  change Bracket 119831 (run 119575 256 (18264016875,18264026158)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket120087 : Bracket 120087 (18249086179,18249095505) := by
  have hr : runFast 119831 256 (18256389845,18256399151) = (18249086179,18249095505) := by decide +kernel
  have h := run_sound 256 vBracket119831
  change Bracket 120087 (run 119831 256 (18256389845,18256399151)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket120343 : Bracket 120343 (18243014690,18243024032) := by
  have hr : runFast 120087 256 (18249086179,18249095505) = (18243014690,18243024032) := by decide +kernel
  have h := run_sound 256 vBracket120087
  change Bracket 120343 (run 120087 256 (18249086179,18249095505)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket120599 : Bracket 120599 (18237261280,18237270638) := by
  have hr : runFast 120343 256 (18243014690,18243024032) = (18237261280,18237270638) := by decide +kernel
  have h := run_sound 256 vBracket120343
  change Bracket 120599 (run 120343 256 (18243014690,18243024032)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket120855 : Bracket 120855 (18229407950,18229417322) := by
  have hr : runFast 120599 256 (18237261280,18237270638) = (18229407950,18229417322) := by decide +kernel
  have h := run_sound 256 vBracket120599
  change Bracket 120855 (run 120599 256 (18237261280,18237270638)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket121111 : Bracket 121111 (18221874584,18221883981) := by
  have hr : runFast 120855 256 (18229407950,18229417322) = (18221874584,18221883981) := by decide +kernel
  have h := run_sound 256 vBracket120855
  change Bracket 121111 (run 120855 256 (18229407950,18229417322)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket121367 : Bracket 121367 (18214963111,18214972530) := by
  have hr : runFast 121111 256 (18221874584,18221883981) = (18214963111,18214972530) := by decide +kernel
  have h := run_sound 256 vBracket121111
  change Bracket 121367 (run 121111 256 (18221874584,18221883981)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket121623 : Bracket 121623 (18207169103,18207178544) := by
  have hr : runFast 121367 256 (18214963111,18214972530) = (18207169103,18207178544) := by decide +kernel
  have h := run_sound 256 vBracket121367
  change Bracket 121623 (run 121367 256 (18214963111,18214972530)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket121879 : Bracket 121879 (18202682646,18202692098) := by
  have hr : runFast 121623 256 (18207169103,18207178544) = (18202682646,18202692098) := by decide +kernel
  have h := run_sound 256 vBracket121623
  change Bracket 121879 (run 121623 256 (18207169103,18207178544)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket122135 : Bracket 122135 (18194925921,18194935397) := by
  have hr : runFast 121879 256 (18202682646,18202692098) = (18194925921,18194935397) := by decide +kernel
  have h := run_sound 256 vBracket121879
  change Bracket 122135 (run 121879 256 (18202682646,18202692098)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket122284 : Bracket 122284 (18190460168,18190469656) := by
  have hr : runFast 122135 149 (18194925921,18194935397) = (18190460168,18190469656) := by decide +kernel
  have h := run_sound 149 vBracket122135
  change Bracket 122284 (run 122135 149 (18194925921,18194935397)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
