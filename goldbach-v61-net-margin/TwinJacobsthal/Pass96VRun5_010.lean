import TwinJacobsthal.Pass96VRun5_009
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket40717 : Bracket 40717 (22152456006,22152459451) := by
  have hr : runFast 40461 256 (22177583816,22177587240) = (22152456006,22152459451) := by decide +kernel
  have h := run_sound 256 vBracket40461
  change Bracket 40717 (run 40461 256 (22177583816,22177587240)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket40973 : Bracket 40973 (22125355682,22125359149) := by
  have hr : runFast 40717 256 (22152456006,22152459451) = (22125355682,22125359149) := by decide +kernel
  have h := run_sound 256 vBracket40717
  change Bracket 40973 (run 40717 256 (22152456006,22152459451)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket41229 : Bracket 41229 (22096315048,22096318534) := by
  have hr : runFast 40973 256 (22125355682,22125359149) = (22096315048,22096318534) := by decide +kernel
  have h := run_sound 256 vBracket40973
  change Bracket 41229 (run 40973 256 (22125355682,22125359149)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket41485 : Bracket 41485 (22072813971,22072817474) := by
  have hr : runFast 41229 256 (22096315048,22096318534) = (22072813971,22072817474) := by decide +kernel
  have h := run_sound 256 vBracket41229
  change Bracket 41485 (run 41229 256 (22096315048,22096318534)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket41741 : Bracket 41741 (22044186167,22044189694) := by
  have hr : runFast 41485 256 (22072813971,22072817474) = (22044186167,22044189694) := by decide +kernel
  have h := run_sound 256 vBracket41485
  change Bracket 41741 (run 41485 256 (22072813971,22072817474)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket41997 : Bracket 41997 (22016831505,22016835052) := by
  have hr : runFast 41741 256 (22044186167,22044189694) = (22016831505,22016835052) := by decide +kernel
  have h := run_sound 256 vBracket41741
  change Bracket 41997 (run 41741 256 (22044186167,22044189694)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket42014 : Bracket 42014 (22014735012,22014738561) := by
  have hr : runFast 41997 17 (22016831505,22016835052) = (22014735012,22014738561) := by decide +kernel
  have h := run_sound 17 vBracket41997
  change Bracket 42014 (run 41997 17 (22016831505,22016835052)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket42015 : Bracket 42015 (22014735012,22014738561) := by
  have hr : runFast 42014 1 (22014735012,22014738561) = (22014735012,22014738561) := by decide +kernel
  have h := run_sound 1 vBracket42014
  change Bracket 42015 (run 42014 1 (22014735012,22014738561)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket42271 : Bracket 42271 (21988628569,21988632141) := by
  have hr : runFast 42015 256 (22014735012,22014738561) = (21988628569,21988632141) := by decide +kernel
  have h := run_sound 256 vBracket42015
  change Bracket 42271 (run 42015 256 (22014735012,22014738561)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket42527 : Bracket 42527 (21957533567,21957537163) := by
  have hr : runFast 42271 256 (21988628569,21988632141) = (21957533567,21957537163) := by decide +kernel
  have h := run_sound 256 vBracket42271
  change Bracket 42527 (run 42271 256 (21988628569,21988632141)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket42783 : Bracket 42783 (21931816866,21931820478) := by
  have hr : runFast 42527 256 (21957533567,21957537163) = (21931816866,21931820478) := by decide +kernel
  have h := run_sound 256 vBracket42527
  change Bracket 42783 (run 42527 256 (21957533567,21957537163)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket43039 : Bracket 43039 (21906275105,21906278735) := by
  have hr : runFast 42783 256 (21931816866,21931820478) = (21906275105,21906278735) := by decide +kernel
  have h := run_sound 256 vBracket42783
  change Bracket 43039 (run 42783 256 (21931816866,21931820478)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
