import TwinJacobsthal.Pass96VRun4_005
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket13371 : Bracket 13371 (27614964114,27614965373) := by
  have hr : runFast 13370 1 (27614964114,27614965373) = (27614964114,27614965373) := by decide +kernel
  have h := run_sound 1 vBracket13370
  change Bracket 13371 (run 13370 1 (27614964114,27614965373)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket13627 : Bracket 13627 (27516899546,27516900824) := by
  have hr : runFast 13371 256 (27614964114,27614965373) = (27516899546,27516900824) := by decide +kernel
  have h := run_sound 256 vBracket13371
  change Bracket 13627 (run 13371 256 (27614964114,27614965373)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket13883 : Bracket 13883 (27397073512,27397074813) := by
  have hr : runFast 13627 256 (27516899546,27516900824) = (27397073512,27397074813) := by decide +kernel
  have h := run_sound 256 vBracket13627
  change Bracket 13883 (run 13627 256 (27516899546,27516900824)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14051 : Bracket 14051 (27334322011,27334323326) := by
  have hr : runFast 13883 168 (27397073512,27397074813) = (27334322011,27334323326) := by decide +kernel
  have h := run_sound 168 vBracket13883
  change Bracket 14051 (run 13883 168 (27397073512,27397074813)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14052 : Bracket 14052 (27330431281,27330432597) := by
  have hr : runFast 14051 1 (27334322011,27334323326) = (27330431281,27330432597) := by decide +kernel
  have h := run_sound 1 vBracket14051
  change Bracket 14052 (run 14051 1 (27334322011,27334323326)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14308 : Bracket 14308 (27249566826,27249568160) := by
  have hr : runFast 14052 256 (27330431281,27330432597) = (27249566826,27249568160) := by decide +kernel
  have h := run_sound 256 vBracket14052
  change Bracket 14308 (run 14052 256 (27330431281,27330432597)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14564 : Bracket 14564 (27136636567,27136637923) := by
  have hr : runFast 14308 256 (27249566826,27249568160) = (27136636567,27136637923) := by decide +kernel
  have h := run_sound 256 vBracket14308
  change Bracket 14564 (run 14308 256 (27249566826,27249568160)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14756 : Bracket 14756 (27062778418,27062779791) := by
  have hr : runFast 14564 192 (27136636567,27136637923) = (27062778418,27062779791) := by decide +kernel
  have h := run_sound 192 vBracket14564
  change Bracket 14756 (run 14564 192 (27136636567,27136637923)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket14757 : Bracket 14757 (27062778418,27062779791) := by
  have hr : runFast 14756 1 (27062778418,27062779791) = (27062778418,27062779791) := by decide +kernel
  have h := run_sound 1 vBracket14756
  change Bracket 14757 (run 14756 1 (27062778418,27062779791)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket15013 : Bracket 15013 (26968275601,26968276995) := by
  have hr : runFast 14757 256 (27062778418,27062779791) = (26968275601,26968276995) := by decide +kernel
  have h := run_sound 256 vBracket14757
  change Bracket 15013 (run 14757 256 (27062778418,27062779791)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket15269 : Bracket 15269 (26872240211,26872241625) := by
  have hr : runFast 15013 256 (26968275601,26968276995) = (26872240211,26872241625) := by decide +kernel
  have h := run_sound 256 vBracket15013
  change Bracket 15269 (run 15013 256 (26968275601,26968276995)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket15482 : Bracket 15482 (26777957117,26777958550) := by
  have hr : runFast 15269 213 (26872240211,26872241625) = (26777957117,26777958550) := by decide +kernel
  have h := run_sound 213 vBracket15269
  change Bracket 15482 (run 15269 213 (26872240211,26872241625)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
