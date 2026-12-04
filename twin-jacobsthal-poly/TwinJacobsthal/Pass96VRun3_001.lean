import TwinJacobsthal.Pass96VRun3_000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket1490 : Bracket 1490 (46410845645,46410845820) := by
  have hr : runFast 1429 61 (47180666419,47180666583) = (46410845645,46410845820) := by decide +kernel
  have h := run_sound 61 vBracket1429
  change Bracket 1490 (run 1429 61 (47180666419,47180666583)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1491 : Bracket 1491 (46410845645,46410845820) := by
  have hr : runFast 1490 1 (46410845645,46410845820) = (46410845645,46410845820) := by decide +kernel
  have h := run_sound 1 vBracket1490
  change Bracket 1491 (run 1490 1 (46410845645,46410845820)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1582 : Bracket 1582 (45692401162,45692401346) := by
  have hr : runFast 1491 91 (46410845645,46410845820) = (45692401162,45692401346) := by decide +kernel
  have h := run_sound 91 vBracket1491
  change Bracket 1582 (run 1491 91 (46410845645,46410845820)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1583 : Bracket 1583 (45692401162,45692401346) := by
  have hr : runFast 1582 1 (45692401162,45692401346) = (45692401162,45692401346) := by decide +kernel
  have h := run_sound 1 vBracket1582
  change Bracket 1583 (run 1582 1 (45692401162,45692401346)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1676 : Bracket 1676 (44911821989,44911822186) := by
  have hr : runFast 1583 93 (45692401162,45692401346) = (44911821989,44911822186) := by decide +kernel
  have h := run_sound 93 vBracket1583
  change Bracket 1676 (run 1583 93 (45692401162,45692401346)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1677 : Bracket 1677 (44911821989,44911822186) := by
  have hr : runFast 1676 1 (44911821989,44911822186) = (44911821989,44911822186) := by decide +kernel
  have h := run_sound 1 vBracket1676
  change Bracket 1677 (run 1676 1 (44911821989,44911822186)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1788 : Bracket 1788 (44193141305,44193141513) := by
  have hr : runFast 1677 111 (44911821989,44911822186) = (44193141305,44193141513) := by decide +kernel
  have h := run_sound 111 vBracket1677
  change Bracket 1788 (run 1677 111 (44911821989,44911822186)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1789 : Bracket 1789 (44193141305,44193141513) := by
  have hr : runFast 1788 1 (44193141305,44193141513) = (44193141305,44193141513) := by decide +kernel
  have h := run_sound 1 vBracket1788
  change Bracket 1789 (run 1788 1 (44193141305,44193141513)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1899 : Bracket 1899 (43575086533,43575086753) := by
  have hr : runFast 1789 110 (44193141305,44193141513) = (43575086533,43575086753) := by decide +kernel
  have h := run_sound 110 vBracket1789
  change Bracket 1899 (run 1789 110 (44193141305,44193141513)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1900 : Bracket 1900 (43575086533,43575086753) := by
  have hr : runFast 1899 1 (43575086533,43575086753) = (43575086533,43575086753) := by decide +kernel
  have h := run_sound 1 vBracket1899
  change Bracket 1900 (run 1899 1 (43575086533,43575086753)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2004 : Bracket 2004 (42955960114,42955960344) := by
  have hr : runFast 1900 104 (43575086533,43575086753) = (42955960114,42955960344) := by decide +kernel
  have h := run_sound 104 vBracket1900
  change Bracket 2004 (run 1900 104 (43575086533,43575086753)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket2005 : Bracket 2005 (42955960114,42955960344) := by
  have hr : runFast 2004 1 (42955960114,42955960344) = (42955960114,42955960344) := by decide +kernel
  have h := run_sound 1 vBracket2004
  change Bracket 2005 (run 2004 1 (42955960114,42955960344)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
