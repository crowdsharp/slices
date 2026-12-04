import TwinJacobsthal.Pass96VRun0_000

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket44 : Bracket 44 (159814444918,159814444926) := by
  have hr : run 43 1 (167610271500,167610271507) = (159814444918,159814444926) := by decide +kernel
  have h := run_sound 1 vBracket43
  change Bracket 44 (run 43 1 (167610271500,167610271507)) at h
  rwa [hr] at h

theorem vBracket48 : Bracket 48 (153013830240,153013830249) := by
  have hr : run 44 4 (159814444918,159814444926) = (153013830240,153013830249) := by decide +kernel
  have h := run_sound 4 vBracket44
  change Bracket 48 (run 44 4 (159814444918,159814444926)) at h
  rwa [hr] at h

theorem vBracket49 : Bracket 49 (153013830240,153013830249) := by
  have hr : run 48 1 (153013830240,153013830249) = (153013830240,153013830249) := by decide +kernel
  have h := run_sound 1 vBracket48
  change Bracket 49 (run 48 1 (153013830240,153013830249)) at h
  rwa [hr] at h

theorem vBracket57 : Bracket 57 (147239723438,147239723448) := by
  have hr : run 49 8 (153013830240,153013830249) = (147239723438,147239723448) := by decide +kernel
  have h := run_sound 8 vBracket49
  change Bracket 57 (run 49 8 (153013830240,153013830249)) at h
  rwa [hr] at h

theorem vBracket58 : Bracket 58 (147239723438,147239723448) := by
  have hr : run 57 1 (147239723438,147239723448) = (147239723438,147239723448) := by decide +kernel
  have h := run_sound 1 vBracket57
  change Bracket 58 (run 57 1 (147239723438,147239723448)) at h
  rwa [hr] at h

theorem vBracket62 : Bracket 62 (137584659605,137584659616) := by
  have hr : run 58 4 (147239723438,147239723448) = (137584659605,137584659616) := by decide +kernel
  have h := run_sound 4 vBracket58
  change Bracket 62 (run 58 4 (147239723438,147239723448)) at h
  rwa [hr] at h

theorem vBracket63 : Bracket 63 (137584659605,137584659616) := by
  have hr : run 62 1 (137584659605,137584659616) = (137584659605,137584659616) := by decide +kernel
  have h := run_sound 1 vBracket62
  change Bracket 63 (run 62 1 (137584659605,137584659616)) at h
  rwa [hr] at h

theorem vBracket64 : Bracket 64 (137584659605,137584659616) := by
  have hr : run 63 1 (137584659605,137584659616) = (137584659605,137584659616) := by decide +kernel
  have h := run_sound 1 vBracket63
  change Bracket 64 (run 63 1 (137584659605,137584659616)) at h
  rwa [hr] at h

theorem vBracket65 : Bracket 65 (137584659605,137584659616) := by
  have hr : run 64 1 (137584659605,137584659616) = (137584659605,137584659616) := by decide +kernel
  have h := run_sound 1 vBracket64
  change Bracket 65 (run 64 1 (137584659605,137584659616)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
