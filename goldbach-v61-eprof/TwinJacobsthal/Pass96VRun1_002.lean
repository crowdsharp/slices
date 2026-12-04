import TwinJacobsthal.Pass96VRun1_001

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket238 : Bracket 238 (81827390139,81827390173) := by
  have hr : run 228 10 (83263040519,83263040552) = (81827390139,81827390173) := by decide +kernel
  have h := run_sound 10 vBracket228
  change Bracket 238 (run 228 10 (83263040519,83263040552)) at h
  rwa [hr] at h

theorem vBracket239 : Bracket 239 (81827390139,81827390173) := by
  have hr : run 238 1 (81827390139,81827390173) = (81827390139,81827390173) := by decide +kernel
  have h := run_sound 1 vBracket238
  change Bracket 239 (run 238 1 (81827390139,81827390173)) at h
  rwa [hr] at h

theorem vBracket256 : Bracket 256 (79828069864,79828069901) := by
  have hr : run 239 17 (81827390139,81827390173) = (79828069864,79828069901) := by decide +kernel
  have h := run_sound 17 vBracket239
  change Bracket 256 (run 239 17 (81827390139,81827390173)) at h
  rwa [hr] at h

theorem vBracket257 : Bracket 257 (79828069864,79828069901) := by
  have hr : run 256 1 (79828069864,79828069901) = (79828069864,79828069901) := by decide +kernel
  have h := run_sound 1 vBracket256
  change Bracket 257 (run 256 1 (79828069864,79828069901)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
