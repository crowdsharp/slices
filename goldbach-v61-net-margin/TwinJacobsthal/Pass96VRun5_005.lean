import TwinJacobsthal.Pass96VRun5_004
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket28174 : Bracket 28174 (23763054148,23763056616) := by
  have hr : runFast 28080 94 (23778274184,23778276645) = (23763054148,23763056616) := by decide +kernel
  have h := run_sound 94 vBracket28080
  change Bracket 28174 (run 28080 94 (23778274184,23778276645)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket28175 : Bracket 28175 (23763054148,23763056616) := by
  have hr : runFast 28174 1 (23763054148,23763056616) = (23763054148,23763056616) := by decide +kernel
  have h := run_sound 1 vBracket28174
  change Bracket 28175 (run 28174 1 (23763054148,23763056616)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket28431 : Bracket 28431 (23726142045,23726144532) := by
  have hr : runFast 28175 256 (23763054148,23763056616) = (23726142045,23726144532) := by decide +kernel
  have h := run_sound 256 vBracket28175
  change Bracket 28431 (run 28175 256 (23763054148,23763056616)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket28687 : Bracket 28687 (23674701935,23674704444) := by
  have hr : runFast 28431 256 (23726142045,23726144532) = (23674701935,23674704444) := by decide +kernel
  have h := run_sound 256 vBracket28431
  change Bracket 28687 (run 28431 256 (23726142045,23726144532)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket28943 : Bracket 28943 (23632006962,23632009494) := by
  have hr : runFast 28687 256 (23674701935,23674704444) = (23632006962,23632009494) := by decide +kernel
  have h := run_sound 256 vBracket28687
  change Bracket 28943 (run 28687 256 (23674701935,23674704444)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket29199 : Bracket 29199 (23594653355,23594655908) := by
  have hr : runFast 28943 256 (23632006962,23632009494) = (23594653355,23594655908) := by decide +kernel
  have h := run_sound 256 vBracket28943
  change Bracket 29199 (run 28943 256 (23632006962,23632009494)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket29455 : Bracket 29455 (23549647959,23549650538) := by
  have hr : runFast 29199 256 (23594653355,23594655908) = (23549647959,23549650538) := by decide +kernel
  have h := run_sound 256 vBracket29199
  change Bracket 29455 (run 29199 256 (23594653355,23594655908)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket29599 : Bracket 29599 (23532114600,23532117187) := by
  have hr : runFast 29455 144 (23549647959,23549650538) = (23532114600,23532117187) := by decide +kernel
  have h := run_sound 144 vBracket29455
  change Bracket 29599 (run 29455 144 (23549647959,23549650538)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket29600 : Bracket 29600 (23530524538,23530527126) := by
  have hr : runFast 29599 1 (23532114600,23532117187) = (23530524538,23530527126) := by decide +kernel
  have h := run_sound 1 vBracket29599
  change Bracket 29600 (run 29599 1 (23532114600,23532117187)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket29856 : Bracket 29856 (23498884844,23498887450) := by
  have hr : runFast 29600 256 (23530524538,23530527126) = (23498884844,23498887450) := by decide +kernel
  have h := run_sound 256 vBracket29600
  change Bracket 29856 (run 29600 256 (23530524538,23530527126)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket30112 : Bracket 30112 (23462864992,23462867618) := by
  have hr : runFast 29856 256 (23498884844,23498887450) = (23462864992,23462867618) := by decide +kernel
  have h := run_sound 256 vBracket29856
  change Bracket 30112 (run 29856 256 (23498884844,23498887450)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket30368 : Bracket 30368 (23422543463,23422546109) := by
  have hr : runFast 30112 256 (23462864992,23462867618) = (23422543463,23422546109) := by decide +kernel
  have h := run_sound 256 vBracket30112
  change Bracket 30368 (run 30112 256 (23462864992,23462867618)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
