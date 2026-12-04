import TwinJacobsthal.Pass96VRun4_006
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket15483 : Bracket 15483 (26777957117,26777958550) := by
  have hr : runFast 15482 1 (26777957117,26777958550) = (26777957117,26777958550) := by decide +kernel
  have h := run_sound 1 vBracket15482
  change Bracket 15483 (run 15482 1 (26777957117,26777958550)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket15739 : Bracket 15739 (26685534179,26685535637) := by
  have hr : runFast 15483 256 (26777957117,26777958550) = (26685534179,26685535637) := by decide +kernel
  have h := run_sound 256 vBracket15483
  change Bracket 15739 (run 15483 256 (26777957117,26777958550)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket15995 : Bracket 15995 (26594818664,26594820146) := by
  have hr : runFast 15739 256 (26685534179,26685535637) = (26594818664,26594820146) := by decide +kernel
  have h := run_sound 256 vBracket15739
  change Bracket 15995 (run 15739 256 (26685534179,26685535637)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16251 : Bracket 16251 (26509182150,26509183653) := by
  have hr : runFast 15995 256 (26594818664,26594820146) = (26509182150,26509183653) := by decide +kernel
  have h := run_sound 256 vBracket15995
  change Bracket 16251 (run 15995 256 (26594818664,26594820146)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16295 : Bracket 16295 (26499403969,26499405474) := by
  have hr : runFast 16251 44 (26509182150,26509183653) = (26499403969,26499405474) := by decide +kernel
  have h := run_sound 44 vBracket16251
  change Bracket 16295 (run 16251 44 (26509182150,26509183653)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16296 : Bracket 16296 (26499403969,26499405474) := by
  have hr : runFast 16295 1 (26499403969,26499405474) = (26499403969,26499405474) := by decide +kernel
  have h := run_sound 1 vBracket16295
  change Bracket 16296 (run 16295 1 (26499403969,26499405474)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16384 : Bracket 16384 (26470237580,26470239094) := by
  have hr : runFast 16296 88 (26499403969,26499405474) = (26470237580,26470239094) := by decide +kernel
  have h := run_sound 88 vBracket16296
  change Bracket 16384 (run 16296 88 (26499403969,26499405474)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16385 : Bracket 16385 (26470237580,26470239094) := by
  have hr : runFast 16384 1 (26470237580,26470239094) = (26470237580,26470239094) := by decide +kernel
  have h := run_sound 1 vBracket16384
  change Bracket 16385 (run 16384 1 (26470237580,26470239094)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
