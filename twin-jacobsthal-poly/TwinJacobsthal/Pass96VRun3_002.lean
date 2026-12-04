import TwinJacobsthal.Pass96VRun3_001
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket2116 : Bracket 2116 (42335881469,42335881711) := by
  have hr : runFast 2005 111 (42955960114,42955960344) = (42335881469,42335881711) := by decide +kernel
  have h := run_sound 111 vBracket2005
  change Bracket 2116 (run 2005 111 (42955960114,42955960344)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2117 : Bracket 2117 (42335881469,42335881711) := by
  have hr : runFast 2116 1 (42335881469,42335881711) = (42335881469,42335881711) := by decide +kernel
  have h := run_sound 1 vBracket2116
  change Bracket 2117 (run 2116 1 (42335881469,42335881711)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2238 : Bracket 2238 (41832083335,41832083587) := by
  have hr : runFast 2117 121 (42335881469,42335881711) = (41832083335,41832083587) := by decide +kernel
  have h := run_sound 121 vBracket2117
  change Bracket 2238 (run 2117 121 (42335881469,42335881711)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2239 : Bracket 2239 (41832083335,41832083587) := by
  have hr : runFast 2238 1 (41832083335,41832083587) = (41832083335,41832083587) := by decide +kernel
  have h := run_sound 1 vBracket2238
  change Bracket 2239 (run 2238 1 (41832083335,41832083587)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2344 : Bracket 2344 (41287028597,41287028863) := by
  have hr : runFast 2239 105 (41832083335,41832083587) = (41287028597,41287028863) := by decide +kernel
  have h := run_sound 105 vBracket2239
  change Bracket 2344 (run 2239 105 (41832083335,41832083587)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2345 : Bracket 2345 (41287028597,41287028863) := by
  have hr : runFast 2344 1 (41287028597,41287028863) = (41287028597,41287028863) := by decide +kernel
  have h := run_sound 1 vBracket2344
  change Bracket 2345 (run 2344 1 (41287028597,41287028863)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2466 : Bracket 2466 (40705660140,40705660416) := by
  have hr : runFast 2345 121 (41287028597,41287028863) = (40705660140,40705660416) := by decide +kernel
  have h := run_sound 121 vBracket2345
  change Bracket 2466 (run 2345 121 (41287028597,41287028863)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2467 : Bracket 2467 (40705660140,40705660416) := by
  have hr : runFast 2466 1 (40705660140,40705660416) = (40705660140,40705660416) := by decide +kernel
  have h := run_sound 1 vBracket2466
  change Bracket 2467 (run 2466 1 (40705660140,40705660416)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2607 : Bracket 2607 (40258036962,40258037248) := by
  have hr : runFast 2467 140 (40705660140,40705660416) = (40258036962,40258037248) := by decide +kernel
  have h := run_sound 140 vBracket2467
  change Bracket 2607 (run 2467 140 (40705660140,40705660416)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2608 : Bracket 2608 (40258036962,40258037248) := by
  have hr : runFast 2607 1 (40258036962,40258037248) = (40258036962,40258037248) := by decide +kernel
  have h := run_sound 1 vBracket2607
  change Bracket 2608 (run 2607 1 (40258036962,40258037248)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2724 : Bracket 2724 (39689114236,39689114534) := by
  have hr : runFast 2608 116 (40258036962,40258037248) = (39689114236,39689114534) := by decide +kernel
  have h := run_sound 116 vBracket2608
  change Bracket 2724 (run 2608 116 (40258036962,40258037248)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2725 : Bracket 2725 (39689114236,39689114534) := by
  have hr : runFast 2724 1 (39689114236,39689114534) = (39689114236,39689114534) := by decide +kernel
  have h := run_sound 1 vBracket2724
  change Bracket 2725 (run 2724 1 (39689114236,39689114534)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
