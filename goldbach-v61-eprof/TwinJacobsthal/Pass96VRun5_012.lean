import TwinJacobsthal.Pass96VRun5_011
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket45994 : Bracket 45994 (21648968965,21648972815) := by
  have hr : runFast 45738 256 (21670693259,21670697086) = (21648968965,21648972815) := by decide +kernel
  have h := run_sound 256 vBracket45738
  change Bracket 45994 (run 45738 256 (21670693259,21670697086)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket46250 : Bracket 46250 (21628328714,21628332581) := by
  have hr : runFast 45994 256 (21648968965,21648972815) = (21628328714,21628332581) := by decide +kernel
  have h := run_sound 256 vBracket45994
  change Bracket 46250 (run 45994 256 (21648968965,21648972815)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket46506 : Bracket 46506 (21606887429,21606891318) := by
  have hr : runFast 46250 256 (21628328714,21628332581) = (21606887429,21606891318) := by decide +kernel
  have h := run_sound 256 vBracket46250
  change Bracket 46506 (run 46250 256 (21628328714,21628332581)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket46527 : Bracket 46527 (21604100381,21604104273) := by
  have hr : runFast 46506 21 (21606887429,21606891318) = (21604100381,21604104273) := by decide +kernel
  have h := run_sound 21 vBracket46506
  change Bracket 46527 (run 46506 21 (21606887429,21606891318)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket46528 : Bracket 46528 (21604100381,21604104273) := by
  have hr : runFast 46527 1 (21604100381,21604104273) = (21604100381,21604104273) := by decide +kernel
  have h := run_sound 1 vBracket46527
  change Bracket 46528 (run 46527 1 (21604100381,21604104273)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket46784 : Bracket 46784 (21580962874,21580966786) := by
  have hr : runFast 46528 256 (21604100381,21604104273) = (21580962874,21580966786) := by decide +kernel
  have h := run_sound 256 vBracket46528
  change Bracket 46784 (run 46528 256 (21604100381,21604104273)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket47040 : Bracket 47040 (21564399136,21564403064) := by
  have hr : runFast 46784 256 (21580962874,21580966786) = (21564399136,21564403064) := by decide +kernel
  have h := run_sound 256 vBracket46784
  change Bracket 47040 (run 46784 256 (21580962874,21580966786)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket47296 : Bracket 47296 (21542461270,21542465217) := by
  have hr : runFast 47040 256 (21564399136,21564403064) = (21542461270,21542465217) := by decide +kernel
  have h := run_sound 256 vBracket47040
  change Bracket 47296 (run 47040 256 (21564399136,21564403064)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket47552 : Bracket 47552 (21518851984,21518855953) := by
  have hr : runFast 47296 256 (21542461270,21542465217) = (21518851984,21518855953) := by decide +kernel
  have h := run_sound 256 vBracket47296
  change Bracket 47552 (run 47296 256 (21542461270,21542465217)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket47808 : Bracket 47808 (21495397298,21495401287) := by
  have hr : runFast 47552 256 (21518851984,21518855953) = (21495397298,21495401287) := by decide +kernel
  have h := run_sound 256 vBracket47552
  change Bracket 47808 (run 47552 256 (21518851984,21518855953)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket48064 : Bracket 48064 (21475672325,21475676331) := by
  have hr : runFast 47808 256 (21495397298,21495401287) = (21475672325,21475676331) := by decide +kernel
  have h := run_sound 256 vBracket47808
  change Bracket 48064 (run 47808 256 (21495397298,21495401287)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket48320 : Bracket 48320 (21456073501,21456077523) := by
  have hr : runFast 48064 256 (21475672325,21475676331) = (21456073501,21456077523) := by decide +kernel
  have h := run_sound 256 vBracket48064
  change Bracket 48320 (run 48064 256 (21475672325,21475676331)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
