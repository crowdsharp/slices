import TwinJacobsthal.Pass96VRun6_006
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket85201 : Bracket 85201 (19365373320,19365380096) := by
  have hr : runFast 84945 256 (19376304034,19376310789) = (19365373320,19365380096) := by decide +kernel
  have h := run_sound 256 vBracket84945
  change Bracket 85201 (run 84945 256 (19376304034,19376310789)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket85457 : Bracket 85457 (19354482996,19354489793) := by
  have hr : runFast 85201 256 (19365373320,19365380096) = (19354482996,19354489793) := by decide +kernel
  have h := run_sound 256 vBracket85201
  change Bracket 85457 (run 85201 256 (19365373320,19365380096)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket85713 : Bracket 85713 (19344084839,19344091659) := by
  have hr : runFast 85457 256 (19354482996,19354489793) = (19344084839,19344091659) := by decide +kernel
  have h := run_sound 256 vBracket85457
  change Bracket 85713 (run 85457 256 (19354482996,19354489793)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket85969 : Bracket 85969 (19335973269,19335980105) := by
  have hr : runFast 85713 256 (19344084839,19344091659) = (19335973269,19335980105) := by decide +kernel
  have h := run_sound 256 vBracket85713
  change Bracket 85969 (run 85713 256 (19344084839,19344091659)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket86225 : Bracket 86225 (19326095142,19326101994) := by
  have hr : runFast 85969 256 (19335973269,19335980105) = (19326095142,19326101994) := by decide +kernel
  have h := run_sound 256 vBracket85969
  change Bracket 86225 (run 85969 256 (19335973269,19335980105)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket86481 : Bracket 86481 (19313565447,19313572322) := by
  have hr : runFast 86225 256 (19326095142,19326101994) = (19313565447,19313572322) := by decide +kernel
  have h := run_sound 256 vBracket86225
  change Bracket 86481 (run 86225 256 (19326095142,19326101994)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket86737 : Bracket 86737 (19305092817,19305099704) := by
  have hr : runFast 86481 256 (19313565447,19313572322) = (19305092817,19305099704) := by decide +kernel
  have h := run_sound 256 vBracket86481
  change Bracket 86737 (run 86481 256 (19313565447,19313572322)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket86993 : Bracket 86993 (19296205180,19296212083) := by
  have hr : runFast 86737 256 (19305092817,19305099704) = (19296205180,19296212083) := by decide +kernel
  have h := run_sound 256 vBracket86737
  change Bracket 86993 (run 86737 256 (19305092817,19305099704)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket87249 : Bracket 87249 (19286904026,19286910945) := by
  have hr : runFast 86993 256 (19296205180,19296212083) = (19286904026,19286910945) := by decide +kernel
  have h := run_sound 256 vBracket86993
  change Bracket 87249 (run 86993 256 (19296205180,19296212083)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket87505 : Bracket 87505 (19277192252,19277199190) := by
  have hr : runFast 87249 256 (19286904026,19286910945) = (19277192252,19277199190) := by decide +kernel
  have h := run_sound 256 vBracket87249
  change Bracket 87505 (run 87249 256 (19286904026,19286910945)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket87761 : Bracket 87761 (19263556932,19263563896) := by
  have hr : runFast 87505 256 (19277192252,19277199190) = (19263556932,19263563896) := by decide +kernel
  have h := run_sound 256 vBracket87505
  change Bracket 87761 (run 87505 256 (19277192252,19277199190)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket88017 : Bracket 88017 (19253478617,19253485601) := by
  have hr : runFast 87761 256 (19263556932,19263563896) = (19253478617,19253485601) := by decide +kernel
  have h := run_sound 256 vBracket87761
  change Bracket 88017 (run 87761 256 (19263556932,19263563896)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
