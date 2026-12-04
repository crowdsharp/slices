import TwinJacobsthal.Pass96VRun4_001
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket6776 : Bracket 6776 (32020411362,32020412027) := by
  have hr : runFast 6775 1 (32020411362,32020412027) = (32020411362,32020412027) := by decide +kernel
  have h := run_sound 1 vBracket6775
  change Bracket 6776 (run 6775 1 (32020411362,32020412027)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7032 : Bracket 7032 (31715692626,31715693317) := by
  have hr : runFast 6776 256 (32020411362,32020412027) = (31715692626,31715693317) := by decide +kernel
  have h := run_sound 256 vBracket6776
  change Bracket 7032 (run 6776 256 (32020411362,32020412027)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7109 : Bracket 7109 (31661860674,31661861369) := by
  have hr : runFast 7032 77 (31715692626,31715693317) = (31661860674,31661861369) := by decide +kernel
  have h := run_sound 77 vBracket7032
  change Bracket 7109 (run 7032 77 (31715692626,31715693317)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7110 : Bracket 7110 (31652953131,31652953827) := by
  have hr : runFast 7109 1 (31661860674,31661861369) = (31652953131,31652953827) := by decide +kernel
  have h := run_sound 1 vBracket7109
  change Bracket 7110 (run 7109 1 (31661860674,31661861369)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7366 : Bracket 7366 (31426306323,31426307041) := by
  have hr : runFast 7110 256 (31652953131,31652953827) = (31426306323,31426307041) := by decide +kernel
  have h := run_sound 256 vBracket7110
  change Bracket 7366 (run 7110 256 (31652953131,31652953827)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7474 : Bracket 7474 (31358637636,31358638359) := by
  have hr : runFast 7366 108 (31426306323,31426307041) = (31358637636,31358638359) := by decide +kernel
  have h := run_sound 108 vBracket7366
  change Bracket 7474 (run 7366 108 (31426306323,31426307041)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7475 : Bracket 7475 (31358637636,31358638359) := by
  have hr : runFast 7474 1 (31358637636,31358638359) = (31358637636,31358638359) := by decide +kernel
  have h := run_sound 1 vBracket7474
  change Bracket 7475 (run 7474 1 (31358637636,31358638359)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7731 : Bracket 7731 (31062726157,31062726914) := by
  have hr : runFast 7475 256 (31358637636,31358638359) = (31062726157,31062726914) := by decide +kernel
  have h := run_sound 256 vBracket7475
  change Bracket 7731 (run 7475 256 (31358637636,31358638359)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7803 : Bracket 7803 (31014754610,31014755373) := by
  have hr : runFast 7731 72 (31062726157,31062726914) = (31014754610,31014755373) := by decide +kernel
  have h := run_sound 72 vBracket7731
  change Bracket 7803 (run 7731 72 (31062726157,31062726914)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket7804 : Bracket 7804 (31014754610,31014755373) := by
  have hr : runFast 7803 1 (31014754610,31014755373) = (31014754610,31014755373) := by decide +kernel
  have h := run_sound 1 vBracket7803
  change Bracket 7804 (run 7803 1 (31014754610,31014755373)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8060 : Bracket 8060 (30811933801,30811934584) := by
  have hr : runFast 7804 256 (31014754610,31014755373) = (30811933801,30811934584) := by decide +kernel
  have h := run_sound 256 vBracket7804
  change Bracket 8060 (run 7804 256 (31014754610,31014755373)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket8199 : Bracket 8199 (30698371051,30698371846) := by
  have hr : runFast 8060 139 (30811933801,30811934584) = (30698371051,30698371846) := by decide +kernel
  have h := run_sound 139 vBracket8060
  change Bracket 8199 (run 8060 139 (30811933801,30811934584)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
