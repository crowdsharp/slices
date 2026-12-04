import TwinJacobsthal.Pass96VRun6_004
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket79739 : Bracket 79739 (19594724944,19594731318) := by
  have hr : runFast 79483 256 (19605557328,19605563685) = (19594724944,19594731318) := by decide +kernel
  have h := run_sound 256 vBracket79483
  change Bracket 79739 (run 79483 256 (19605557328,19605563685)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket79995 : Bracket 79995 (19582461770,19582468164) := by
  have hr : runFast 79739 256 (19594724944,19594731318) = (19582461770,19582468164) := by decide +kernel
  have h := run_sound 256 vBracket79739
  change Bracket 79995 (run 79739 256 (19594724944,19594731318)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket80251 : Bracket 80251 (19571223923,19571230337) := by
  have hr : runFast 79995 256 (19582461770,19582468164) = (19571223923,19571230337) := by decide +kernel
  have h := run_sound 256 vBracket79995
  change Bracket 80251 (run 79995 256 (19582461770,19582468164)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket80444 : Bracket 80444 (19563916133,19563922561) := by
  have hr : runFast 80251 193 (19571223923,19571230337) = (19563916133,19563922561) := by decide +kernel
  have h := run_sound 193 vBracket80251
  change Bracket 80444 (run 80251 193 (19571223923,19571230337)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket80445 : Bracket 80445 (19563916133,19563922561) := by
  have hr : runFast 80444 1 (19563916133,19563922561) = (19563916133,19563922561) := by decide +kernel
  have h := run_sound 1 vBracket80444
  change Bracket 80445 (run 80444 1 (19563916133,19563922561)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket80701 : Bracket 80701 (19551780810,19551787258) := by
  have hr : runFast 80445 256 (19563916133,19563922561) = (19551780810,19551787258) := by decide +kernel
  have h := run_sound 256 vBracket80445
  change Bracket 80701 (run 80445 256 (19563916133,19563922561)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket80957 : Bracket 80957 (19539689786,19539696256) := by
  have hr : runFast 80701 256 (19551780810,19551787258) = (19539689786,19539696256) := by decide +kernel
  have h := run_sound 256 vBracket80701
  change Bracket 80957 (run 80701 256 (19551780810,19551787258)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket81213 : Bracket 81213 (19527162647,19527169139) := by
  have hr : runFast 80957 256 (19539689786,19539696256) = (19527162647,19527169139) := by decide +kernel
  have h := run_sound 256 vBracket80957
  change Bracket 81213 (run 80957 256 (19539689786,19539696256)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket81469 : Bracket 81469 (19517082749,19517089257) := by
  have hr : runFast 81213 256 (19527162647,19527169139) = (19517082749,19517089257) := by decide +kernel
  have h := run_sound 256 vBracket81213
  change Bracket 81469 (run 81213 256 (19527162647,19527169139)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket81725 : Bracket 81725 (19506084797,19506091321) := by
  have hr : runFast 81469 256 (19517082749,19517089257) = (19506084797,19506091321) := by decide +kernel
  have h := run_sound 256 vBracket81469
  change Bracket 81725 (run 81469 256 (19517082749,19517089257)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket81981 : Bracket 81981 (19494650879,19494657424) := by
  have hr : runFast 81725 256 (19506084797,19506091321) = (19494650879,19494657424) := by decide +kernel
  have h := run_sound 256 vBracket81725
  change Bracket 81981 (run 81725 256 (19506084797,19506091321)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket82237 : Bracket 82237 (19482784186,19482790750) := by
  have hr : runFast 81981 256 (19494650879,19494657424) = (19482784186,19482790750) := by decide +kernel
  have h := run_sound 256 vBracket81981
  change Bracket 82237 (run 81981 256 (19494650879,19494657424)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
