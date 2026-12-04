import TwinJacobsthal.Pass96VRange65536
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket65793 : Bracket 65793 (20275134324,20275139665) := by
  have hr : runFast 65537 256 (20293673454,20293678770) = (20275134324,20275139665) := by decide +kernel
  have h := run_sound 256 vBracket65537
  change Bracket 65793 (run 65537 256 (20293673454,20293678770)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket66049 : Bracket 66049 (20260991485,20260996845) := by
  have hr : runFast 65793 256 (20275134324,20275139665) = (20260991485,20260996845) := by decide +kernel
  have h := run_sound 256 vBracket65793
  change Bracket 66049 (run 65793 256 (20275134324,20275139665)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket66305 : Bracket 66305 (20249970348,20249975721) := by
  have hr : runFast 66049 256 (20260991485,20260996845) = (20249970348,20249975721) := by decide +kernel
  have h := run_sound 256 vBracket66049
  change Bracket 66305 (run 66049 256 (20260991485,20260996845)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket66561 : Bracket 66561 (20235955004,20235960398) := by
  have hr : runFast 66305 256 (20249970348,20249975721) = (20235955004,20235960398) := by decide +kernel
  have h := run_sound 256 vBracket66305
  change Bracket 66561 (run 66305 256 (20249970348,20249975721)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket66817 : Bracket 66817 (20222607486,20222612900) := by
  have hr : runFast 66561 256 (20235955004,20235960398) = (20222607486,20222612900) := by decide +kernel
  have h := run_sound 256 vBracket66561
  change Bracket 66817 (run 66561 256 (20235955004,20235960398)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket67073 : Bracket 67073 (20208112569,20208118004) := by
  have hr : runFast 66817 256 (20222607486,20222612900) = (20208112569,20208118004) := by decide +kernel
  have h := run_sound 256 vBracket66817
  change Bracket 67073 (run 66817 256 (20222607486,20222612900)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket67329 : Bracket 67329 (20193680971,20193686427) := by
  have hr : runFast 67073 256 (20208112569,20208118004) = (20193680971,20193686427) := by decide +kernel
  have h := run_sound 256 vBracket67073
  change Bracket 67329 (run 67073 256 (20208112569,20208118004)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket67585 : Bracket 67585 (20176925411,20176930892) := by
  have hr : runFast 67329 256 (20193680971,20193686427) = (20176925411,20176930892) := by decide +kernel
  have h := run_sound 256 vBracket67329
  change Bracket 67585 (run 67329 256 (20193680971,20193686427)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket67841 : Bracket 67841 (20163224806,20163230307) := by
  have hr : runFast 67585 256 (20176925411,20176930892) = (20163224806,20163230307) := by decide +kernel
  have h := run_sound 256 vBracket67585
  change Bracket 67841 (run 67585 256 (20176925411,20176930892)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket68097 : Bracket 68097 (20149581419,20149586939) := by
  have hr : runFast 67841 256 (20163224806,20163230307) = (20149581419,20149586939) := by decide +kernel
  have h := run_sound 256 vBracket67841
  change Bracket 68097 (run 67841 256 (20163224806,20163230307)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket68353 : Bracket 68353 (20138359648,20138365184) := by
  have hr : runFast 68097 256 (20149581419,20149586939) = (20138359648,20138365184) := by decide +kernel
  have h := run_sound 256 vBracket68097
  change Bracket 68353 (run 68097 256 (20149581419,20149586939)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket68609 : Bracket 68609 (20126013352,20126018905) := by
  have hr : runFast 68353 256 (20138359648,20138365184) = (20126013352,20126018905) := by decide +kernel
  have h := run_sound 256 vBracket68353
  change Bracket 68609 (run 68353 256 (20138359648,20138365184)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
