import TwinJacobsthal.Pass96VRun6_001
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket71491 : Bracket 71491 (19976127693,19976133471) := by
  have hr : runFast 71235 256 (19993490032,19993495781) = (19976127693,19976133471) := by decide +kernel
  have h := run_sound 256 vBracket71235
  change Bracket 71491 (run 71235 256 (19993490032,19993495781)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket71747 : Bracket 71747 (19964975345,19964981142) := by
  have hr : runFast 71491 256 (19976127693,19976133471) = (19964975345,19964981142) := by decide +kernel
  have h := run_sound 256 vBracket71491
  change Bracket 71747 (run 71491 256 (19976127693,19976133471)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72003 : Bracket 72003 (19950538894,19950544715) := by
  have hr : runFast 71747 256 (19964975345,19964981142) = (19950538894,19950544715) := by decide +kernel
  have h := run_sound 256 vBracket71747
  change Bracket 72003 (run 71747 256 (19964975345,19964981142)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72259 : Bracket 72259 (19937267786,19937273626) := by
  have hr : runFast 72003 256 (19950538894,19950544715) = (19937267786,19937273626) := by decide +kernel
  have h := run_sound 256 vBracket72003
  change Bracket 72259 (run 72003 256 (19950538894,19950544715)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72515 : Bracket 72515 (19925702910,19925708767) := by
  have hr : runFast 72259 256 (19937267786,19937273626) = (19925702910,19925708767) := by decide +kernel
  have h := run_sound 256 vBracket72259
  change Bracket 72515 (run 72259 256 (19937267786,19937273626)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72562 : Bracket 72562 (19923505740,19923511600) := by
  have hr : runFast 72515 47 (19925702910,19925708767) = (19923505740,19923511600) := by decide +kernel
  have h := run_sound 47 vBracket72515
  change Bracket 72562 (run 72515 47 (19925702910,19925708767)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72563 : Bracket 72563 (19923505740,19923511600) := by
  have hr : runFast 72562 1 (19923505740,19923511600) = (19923505740,19923511600) := by decide +kernel
  have h := run_sound 1 vBracket72562
  change Bracket 72563 (run 72562 1 (19923505740,19923511600)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket72819 : Bracket 72819 (19911449542,19911455421) := by
  have hr : runFast 72563 256 (19923505740,19923511600) = (19911449542,19911455421) := by decide +kernel
  have h := run_sound 256 vBracket72563
  change Bracket 72819 (run 72563 256 (19923505740,19923511600)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket73075 : Bracket 73075 (19896715948,19896721844) := by
  have hr : runFast 72819 256 (19911449542,19911455421) = (19896715948,19896721844) := by decide +kernel
  have h := run_sound 256 vBracket72819
  change Bracket 73075 (run 72819 256 (19911449542,19911455421)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket73331 : Bracket 73331 (19888020494,19888026405) := by
  have hr : runFast 73075 256 (19896715948,19896721844) = (19888020494,19888026405) := by decide +kernel
  have h := run_sound 256 vBracket73075
  change Bracket 73331 (run 73075 256 (19896715948,19896721844)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket73587 : Bracket 73587 (19875570193,19875576125) := by
  have hr : runFast 73331 256 (19888020494,19888026405) = (19875570193,19875576125) := by decide +kernel
  have h := run_sound 256 vBracket73331
  change Bracket 73587 (run 73331 256 (19888020494,19888026405)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket73843 : Bracket 73843 (19863706312,19863712263) := by
  have hr : runFast 73587 256 (19875570193,19875576125) = (19863706312,19863712263) := by decide +kernel
  have h := run_sound 256 vBracket73587
  change Bracket 73843 (run 73587 256 (19875570193,19875576125)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
