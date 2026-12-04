import TwinJacobsthal.Pass96VRun6_031
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket157474 : Bracket 157474 (17428803535,17428815504) := by
  have hr : runFast 157218 256 (17434343829,17434355779) = (17428803535,17428815504) := by decide +kernel
  have h := run_sound 256 vBracket157218
  change Bracket 157474 (run 157218 256 (17434343829,17434355779)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket157730 : Bracket 157730 (17424601214,17424613198) := by
  have hr : runFast 157474 256 (17428803535,17428815504) = (17424601214,17424613198) := by decide +kernel
  have h := run_sound 256 vBracket157474
  change Bracket 157730 (run 157474 256 (17428803535,17428815504)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket157986 : Bracket 157986 (17419965252,17419977253) := by
  have hr : runFast 157730 256 (17424601214,17424613198) = (17419965252,17419977253) := by decide +kernel
  have h := run_sound 256 vBracket157730
  change Bracket 157986 (run 157730 256 (17424601214,17424613198)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket158242 : Bracket 158242 (17415558746,17415570765) := by
  have hr : runFast 157986 256 (17419965252,17419977253) = (17415558746,17415570765) := by decide +kernel
  have h := run_sound 256 vBracket157986
  change Bracket 158242 (run 157986 256 (17419965252,17419977253)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket158498 : Bracket 158498 (17411380220,17411392255) := by
  have hr : runFast 158242 256 (17415558746,17415570765) = (17411380220,17411392255) := by decide +kernel
  have h := run_sound 256 vBracket158242
  change Bracket 158498 (run 158242 256 (17415558746,17415570765)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket158754 : Bracket 158754 (17406550853,17406562904) := by
  have hr : runFast 158498 256 (17411380220,17411392255) = (17406550853,17406562904) := by decide +kernel
  have h := run_sound 256 vBracket158498
  change Bracket 158754 (run 158498 256 (17411380220,17411392255)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159010 : Bracket 159010 (17402606847,17402618915) := by
  have hr : runFast 158754 256 (17406550853,17406562904) = (17402606847,17402618915) := by decide +kernel
  have h := run_sound 256 vBracket158754
  change Bracket 159010 (run 158754 256 (17406550853,17406562904)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159266 : Bracket 159266 (17398014487,17398026576) := by
  have hr : runFast 159010 256 (17402606847,17402618915) = (17398014487,17398026576) := by decide +kernel
  have h := run_sound 256 vBracket159010
  change Bracket 159266 (run 159010 256 (17402606847,17402618915)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159522 : Bracket 159522 (17393212874,17393224982) := by
  have hr : runFast 159266 256 (17398014487,17398026576) = (17393212874,17393224982) := by decide +kernel
  have h := run_sound 256 vBracket159266
  change Bracket 159522 (run 159266 256 (17398014487,17398026576)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159742 : Bracket 159742 (17388637398,17388649524) := by
  have hr : runFast 159522 220 (17393212874,17393224982) = (17388637398,17388649524) := by decide +kernel
  have h := run_sound 220 vBracket159522
  change Bracket 159742 (run 159522 220 (17393212874,17393224982)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159743 : Bracket 159743 (17388637398,17388649524) := by
  have hr : runFast 159742 1 (17388637398,17388649524) = (17388637398,17388649524) := by decide +kernel
  have h := run_sound 1 vBracket159742
  change Bracket 159743 (run 159742 1 (17388637398,17388649524)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket159999 : Bracket 159999 (17384069118,17384081264) := by
  have hr : runFast 159743 256 (17388637398,17388649524) = (17384069118,17384081264) := by decide +kernel
  have h := run_sound 256 vBracket159743
  change Bracket 159999 (run 159743 256 (17388637398,17388649524)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
