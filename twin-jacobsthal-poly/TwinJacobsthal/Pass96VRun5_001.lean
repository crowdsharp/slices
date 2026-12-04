import TwinJacobsthal.Pass96VRun5_000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket18869 : Bracket 18869 (25734118235,25734119943) := by
  have hr : runFast 18613 256 (25789120998,25789122689) = (25734118235,25734119943) := by decide +kernel
  have h := run_sound 256 vBracket18613
  change Bracket 18869 (run 18613 256 (25789120998,25789122689)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19029 : Bracket 19029 (25698826490,25698828209) := by
  have hr : runFast 18869 160 (25734118235,25734119943) = (25698826490,25698828209) := by decide +kernel
  have h := run_sound 160 vBracket18869
  change Bracket 19029 (run 18869 160 (25734118235,25734119943)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19030 : Bracket 19030 (25698826490,25698828209) := by
  have hr : runFast 19029 1 (25698826490,25698828209) = (25698826490,25698828209) := by decide +kernel
  have h := run_sound 1 vBracket19029
  change Bracket 19030 (run 19029 1 (25698826490,25698828209)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19286 : Bracket 19286 (25631839888,25631841626) := by
  have hr : runFast 19030 256 (25698826490,25698828209) = (25631839888,25631841626) := by decide +kernel
  have h := run_sound 256 vBracket19030
  change Bracket 19286 (run 19030 256 (25698826490,25698828209)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19542 : Bracket 19542 (25552777474,25552779239) := by
  have hr : runFast 19286 256 (25631839888,25631841626) = (25552777474,25552779239) := by decide +kernel
  have h := run_sound 256 vBracket19286
  change Bracket 19542 (run 19286 256 (25631839888,25631841626)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19798 : Bracket 19798 (25490497458,25490499242) := by
  have hr : runFast 19542 256 (25552777474,25552779239) = (25490497458,25490499242) := by decide +kernel
  have h := run_sound 256 vBracket19542
  change Bracket 19798 (run 19542 256 (25552777474,25552779239)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19933 : Bracket 19933 (25457153588,25457155381) := by
  have hr : runFast 19798 135 (25490497458,25490499242) = (25457153588,25457155381) := by decide +kernel
  have h := run_sound 135 vBracket19798
  change Bracket 19933 (run 19798 135 (25490497458,25490499242)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket19934 : Bracket 19934 (25457153588,25457155381) := by
  have hr : runFast 19933 1 (25457153588,25457155381) = (25457153588,25457155381) := by decide +kernel
  have h := run_sound 1 vBracket19933
  change Bracket 19934 (run 19933 1 (25457153588,25457155381)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket20190 : Bracket 20190 (25378602903,25378604723) := by
  have hr : runFast 19934 256 (25457153588,25457155381) = (25378602903,25378604723) := by decide +kernel
  have h := run_sound 256 vBracket19934
  change Bracket 20190 (run 19934 256 (25457153588,25457155381)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket20446 : Bracket 20446 (25313779593,25313781433) := by
  have hr : runFast 20190 256 (25378602903,25378604723) = (25313779593,25313781433) := by decide +kernel
  have h := run_sound 256 vBracket20190
  change Bracket 20446 (run 20190 256 (25378602903,25378604723)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket20702 : Bracket 20702 (25264607253,25264609108) := by
  have hr : runFast 20446 256 (25313779593,25313781433) = (25264607253,25264609108) := by decide +kernel
  have h := run_sound 256 vBracket20446
  change Bracket 20702 (run 20446 256 (25313779593,25313781433)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket20890 : Bracket 20890 (25218457540,25218459409) := by
  have hr : runFast 20702 188 (25264607253,25264609108) = (25218457540,25218459409) := by decide +kernel
  have h := run_sound 188 vBracket20702
  change Bracket 20890 (run 20702 188 (25264607253,25264609108)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
