import TwinJacobsthal.Pass96VRun6_036
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket172229 : Bracket 172229 (17175117820,17175130827) := by
  have hr : runFast 171973 256 (17179508976,17179521964) = (17175117820,17175130827) := by decide +kernel
  have h := run_sound 256 vBracket171973
  change Bracket 172229 (run 171973 256 (17179508976,17179521964)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket172485 : Bracket 172485 (17170933004,17170946031) := by
  have hr : runFast 172229 256 (17175117820,17175130827) = (17170933004,17170946031) := by decide +kernel
  have h := run_sound 256 vBracket172229
  change Bracket 172485 (run 172229 256 (17175117820,17175130827)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket172741 : Bracket 172741 (17165959818,17165972865) := by
  have hr : runFast 172485 256 (17170933004,17170946031) = (17165959818,17165972865) := by decide +kernel
  have h := run_sound 256 vBracket172485
  change Bracket 172741 (run 172485 256 (17170933004,17170946031)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket172997 : Bracket 172997 (17161988217,17162001281) := by
  have hr : runFast 172741 256 (17165959818,17165972865) = (17161988217,17162001281) := by decide +kernel
  have h := run_sound 256 vBracket172741
  change Bracket 172997 (run 172741 256 (17165959818,17165972865)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket173253 : Bracket 173253 (17158023431,17158036510) := by
  have hr : runFast 172997 256 (17161988217,17162001281) = (17158023431,17158036510) := by decide +kernel
  have h := run_sound 256 vBracket172997
  change Bracket 173253 (run 172997 256 (17161988217,17162001281)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket173509 : Bracket 173509 (17154658912,17154672007) := by
  have hr : runFast 173253 256 (17158023431,17158036510) = (17154658912,17154672007) := by decide +kernel
  have h := run_sound 256 vBracket173253
  change Bracket 173509 (run 173253 256 (17158023431,17158036510)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket173765 : Bracket 173765 (17150312541,17150325654) := by
  have hr : runFast 173509 256 (17154658912,17154672007) = (17150312541,17150325654) := by decide +kernel
  have h := run_sound 256 vBracket173509
  change Bracket 173765 (run 173509 256 (17154658912,17154672007)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket174021 : Bracket 174021 (17145579105,17145592240) := by
  have hr : runFast 173765 256 (17150312541,17150325654) = (17145579105,17145592240) := by decide +kernel
  have h := run_sound 256 vBracket173765
  change Bracket 174021 (run 173765 256 (17150312541,17150325654)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket174277 : Bracket 174277 (17141444329,17141457479) := by
  have hr : runFast 174021 256 (17145579105,17145592240) = (17141444329,17141457479) := by decide +kernel
  have h := run_sound 256 vBracket174021
  change Bracket 174277 (run 174021 256 (17145579105,17145592240)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket174533 : Bracket 174533 (17137316638,17137329807) := by
  have hr : runFast 174277 256 (17141444329,17141457479) = (17137316638,17137329807) := by decide +kernel
  have h := run_sound 256 vBracket174277
  change Bracket 174533 (run 174277 256 (17141444329,17141457479)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket174789 : Bracket 174789 (17133000081,17133013267) := by
  have hr : runFast 174533 256 (17137316638,17137329807) = (17133000081,17133013267) := by decide +kernel
  have h := run_sound 256 vBracket174533
  change Bracket 174789 (run 174533 256 (17137316638,17137329807)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket175045 : Bracket 175045 (17129278413,17129291614) := by
  have hr : runFast 174789 256 (17133000081,17133013267) = (17129278413,17129291614) := by decide +kernel
  have h := run_sound 256 vBracket174789
  change Bracket 175045 (run 174789 256 (17133000081,17133013267)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
