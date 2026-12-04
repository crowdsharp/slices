import TwinJacobsthal.Pass96VRun3_003
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket3944 : Bracket 3944 (36246957441,36246957858) := by
  have hr : runFast 3736 208 (36739970867,36739971265) = (36246957441,36246957858) := by decide +kernel
  have h := run_sound 208 vBracket3736
  change Bracket 3944 (run 3736 208 (36739970867,36739971265)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket3945 : Bracket 3945 (36246957441,36246957858) := by
  have hr : runFast 3944 1 (36246957441,36246957858) = (36246957441,36246957858) := by decide +kernel
  have h := run_sound 1 vBracket3944
  change Bracket 3945 (run 3944 1 (36246957441,36246957858)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4096 : Bracket 4096 (35942229574,35942230007) := by
  have hr : runFast 3945 151 (36246957441,36246957858) = (35942229574,35942230007) := by decide +kernel
  have h := run_sound 151 vBracket3945
  change Bracket 4096 (run 3945 151 (36246957441,36246957858)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4097 : Bracket 4097 (35942229574,35942230007) := by
  have hr : runFast 4096 1 (35942229574,35942230007) = (35942229574,35942230007) := by decide +kernel
  have h := run_sound 1 vBracket4096
  change Bracket 4097 (run 4096 1 (35942229574,35942230007)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
