import TwinJacobsthal.Pass96VRun4_003
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket9911 : Bracket 9911 (29407871519,29407872478) := by
  have hr : runFast 9910 1 (29407871519,29407872478) = (29407871519,29407872478) := by decide +kernel
  have h := run_sound 1 vBracket9910
  change Bracket 9911 (run 9910 1 (29407871519,29407872478)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10167 : Bracket 10167 (29256117372,29256118353) := by
  have hr : runFast 9911 256 (29407871519,29407872478) = (29256117372,29256118353) := by decide +kernel
  have h := run_sound 256 vBracket9911
  change Bracket 10167 (run 9911 256 (29407871519,29407872478)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10423 : Bracket 10423 (29108523481,29108524484) := by
  have hr : runFast 10167 256 (29256117372,29256118353) = (29108523481,29108524484) := by decide +kernel
  have h := run_sound 256 vBracket10167
  change Bracket 10423 (run 10167 256 (29256117372,29256118353)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10454 : Bracket 10454 (29086214871,29086215877) := by
  have hr : runFast 10423 31 (29108523481,29108524484) = (29086214871,29086215877) := by decide +kernel
  have h := run_sound 31 vBracket10423
  change Bracket 10454 (run 10423 31 (29108523481,29108524484)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10455 : Bracket 10455 (29086214871,29086215877) := by
  have hr : runFast 10454 1 (29086214871,29086215877) = (29086214871,29086215877) := by decide +kernel
  have h := run_sound 1 vBracket10454
  change Bracket 10455 (run 10454 1 (29086214871,29086215877)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10711 : Bracket 10711 (28938121689,28938122717) := by
  have hr : runFast 10455 256 (29086214871,29086215877) = (28938121689,28938122717) := by decide +kernel
  have h := run_sound 256 vBracket10455
  change Bracket 10711 (run 10455 256 (29086214871,29086215877)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket10967 : Bracket 10967 (28799568126,28799569176) := by
  have hr : runFast 10711 256 (28938121689,28938122717) = (28799568126,28799569176) := by decide +kernel
  have h := run_sound 256 vBracket10711
  change Bracket 10967 (run 10711 256 (28938121689,28938122717)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11002 : Bracket 11002 (28778596283,28778597337) := by
  have hr : runFast 10967 35 (28799568126,28799569176) = (28778596283,28778597337) := by decide +kernel
  have h := run_sound 35 vBracket10967
  change Bracket 11002 (run 10967 35 (28799568126,28799569176)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11003 : Bracket 11003 (28778596283,28778597337) := by
  have hr : runFast 11002 1 (28778596283,28778597337) = (28778596283,28778597337) := by decide +kernel
  have h := run_sound 1 vBracket11002
  change Bracket 11003 (run 11002 1 (28778596283,28778597337)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11259 : Bracket 11259 (28644476896,28644477973) := by
  have hr : runFast 11003 256 (28778596283,28778597337) = (28644476896,28644477973) := by decide +kernel
  have h := run_sound 256 vBracket11003
  change Bracket 11259 (run 11003 256 (28778596283,28778597337)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11515 : Bracket 11515 (28508957844,28508958945) := by
  have hr : runFast 11259 256 (28644476896,28644477973) = (28508957844,28508958945) := by decide +kernel
  have h := run_sound 256 vBracket11259
  change Bracket 11515 (run 11259 256 (28644476896,28644477973)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11561 : Bracket 11561 (28489193383,28489194486) := by
  have hr : runFast 11515 46 (28508957844,28508958945) = (28489193383,28489194486) := by decide +kernel
  have h := run_sound 46 vBracket11515
  change Bracket 11561 (run 11515 46 (28508957844,28508958945)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
