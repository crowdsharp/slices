import TwinJacobsthal.Pass96VRun4_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket8200 : Bracket 8200 (30698371051,30698371846) := by
  have hr : runFast 8199 1 (30698371051,30698371846) = (30698371051,30698371846) := by decide +kernel
  have h := run_sound 1 vBracket8199
  change Bracket 8200 (run 8199 1 (30698371051,30698371846)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8456 : Bracket 8456 (30485133415,30485134232) := by
  have hr : runFast 8200 256 (30698371051,30698371846) = (30485133415,30485134232) := by decide +kernel
  have h := run_sound 256 vBracket8200
  change Bracket 8456 (run 8200 256 (30698371051,30698371846)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8588 : Bracket 8588 (30399441022,30399441850) := by
  have hr : runFast 8456 132 (30485133415,30485134232) = (30399441022,30399441850) := by decide +kernel
  have h := run_sound 132 vBracket8456
  change Bracket 8588 (run 8456 132 (30485133415,30485134232)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8589 : Bracket 8589 (30399441022,30399441850) := by
  have hr : runFast 8588 1 (30399441022,30399441850) = (30399441022,30399441850) := by decide +kernel
  have h := run_sound 1 vBracket8588
  change Bracket 8589 (run 8588 1 (30399441022,30399441850)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8845 : Bracket 8845 (30170109002,30170109859) := by
  have hr : runFast 8589 256 (30399441022,30399441850) = (30170109002,30170109859) := by decide +kernel
  have h := run_sound 256 vBracket8589
  change Bracket 8845 (run 8589 256 (30399441022,30399441850)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8978 : Bracket 8978 (30075479905,30075480773) := by
  have hr : runFast 8845 133 (30170109002,30170109859) = (30075479905,30075480773) := by decide +kernel
  have h := run_sound 133 vBracket8845
  change Bracket 8978 (run 8845 133 (30170109002,30170109859)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8979 : Bracket 8979 (30075479905,30075480773) := by
  have hr : runFast 8978 1 (30075479905,30075480773) = (30075479905,30075480773) := by decide +kernel
  have h := run_sound 1 vBracket8978
  change Bracket 8979 (run 8978 1 (30075479905,30075480773)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket9235 : Bracket 9235 (29891143664,29891144556) := by
  have hr : runFast 8979 256 (30075479905,30075480773) = (29891143664,29891144556) := by decide +kernel
  have h := run_sound 256 vBracket8979
  change Bracket 9235 (run 8979 256 (30075479905,30075480773)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket9428 : Bracket 9428 (29750575619,29750576530) := by
  have hr : runFast 9235 193 (29891143664,29891144556) = (29750575619,29750576530) := by decide +kernel
  have h := run_sound 193 vBracket9235
  change Bracket 9428 (run 9235 193 (29891143664,29891144556)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket9429 : Bracket 9429 (29750575619,29750576530) := by
  have hr : runFast 9428 1 (29750575619,29750576530) = (29750575619,29750576530) := by decide +kernel
  have h := run_sound 1 vBracket9428
  change Bracket 9429 (run 9428 1 (29750575619,29750576530)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket9685 : Bracket 9685 (29570365192,29570366129) := by
  have hr : runFast 9429 256 (29750575619,29750576530) = (29570365192,29570366129) := by decide +kernel
  have h := run_sound 256 vBracket9429
  change Bracket 9685 (run 9429 256 (29750575619,29750576530)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket9910 : Bracket 9910 (29407871519,29407872478) := by
  have hr : runFast 9685 225 (29570365192,29570366129) = (29407871519,29407872478) := by decide +kernel
  have h := run_sound 225 vBracket9685
  change Bracket 9910 (run 9685 225 (29570365192,29570366129)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
