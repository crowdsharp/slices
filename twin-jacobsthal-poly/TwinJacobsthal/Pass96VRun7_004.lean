import TwinJacobsthal.Pass96VRun7_003
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket192136 : Bracket 192136 (16866131004,16866145403) := by
  have hr : runFast 191880 256 (16869820513,16869834896) = (16866131004,16866145403) := by decide +kernel
  have h := run_sound 256 vBracket191880
  change Bracket 192136 (run 191880 256 (16869820513,16869834896)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket192392 : Bracket 192392 (16861921012,16861935431) := by
  have hr : runFast 192136 256 (16866131004,16866145403) = (16861921012,16861935431) := by decide +kernel
  have h := run_sound 256 vBracket192136
  change Bracket 192392 (run 192136 256 (16866131004,16866145403)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket192648 : Bracket 192648 (16858068307,16858082747) := by
  have hr : runFast 192392 256 (16861921012,16861935431) = (16858068307,16858082747) := by decide +kernel
  have h := run_sound 256 vBracket192392
  change Bracket 192648 (run 192392 256 (16861921012,16861935431)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket192904 : Bracket 192904 (16854396205,16854410660) := by
  have hr : runFast 192648 256 (16858068307,16858082747) = (16854396205,16854410660) := by decide +kernel
  have h := run_sound 256 vBracket192648
  change Bracket 192904 (run 192648 256 (16858068307,16858082747)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket193160 : Bracket 193160 (16850554651,16850569122) := by
  have hr : runFast 192904 256 (16854396205,16854410660) = (16850554651,16850569122) := by decide +kernel
  have h := run_sound 256 vBracket192904
  change Bracket 193160 (run 192904 256 (16854396205,16854410660)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket193416 : Bracket 193416 (16847242240,16847256726) := by
  have hr : runFast 193160 256 (16850554651,16850569122) = (16847242240,16847256726) := by decide +kernel
  have h := run_sound 256 vBracket193160
  change Bracket 193416 (run 193160 256 (16850554651,16850569122)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket193672 : Bracket 193672 (16843412444,16843426952) := by
  have hr : runFast 193416 256 (16847242240,16847256726) = (16843412444,16843426952) := by decide +kernel
  have h := run_sound 256 vBracket193416
  change Bracket 193672 (run 193416 256 (16847242240,16847256726)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket193928 : Bracket 193928 (16839414986,16839429515) := by
  have hr : runFast 193672 256 (16843412444,16843426952) = (16839414986,16839429515) := by decide +kernel
  have h := run_sound 256 vBracket193672
  change Bracket 193928 (run 193672 256 (16843412444,16843426952)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket194184 : Bracket 194184 (16835423626,16835438176) := by
  have hr : runFast 193928 256 (16839414986,16839429515) = (16835423626,16835438176) := by decide +kernel
  have h := run_sound 256 vBracket193928
  change Bracket 194184 (run 193928 256 (16839414986,16839429515)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket194440 : Bracket 194440 (16833171052,16833185612) := by
  have hr : runFast 194184 256 (16835423626,16835438176) = (16833171052,16833185612) := by decide +kernel
  have h := run_sound 256 vBracket194184
  change Bracket 194440 (run 194184 256 (16835423626,16835438176)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket194696 : Bracket 194696 (16829883941,16829898518) := by
  have hr : runFast 194440 256 (16833171052,16833185612) = (16829883941,16829898518) := by decide +kernel
  have h := run_sound 256 vBracket194440
  change Bracket 194696 (run 194440 256 (16833171052,16833185612)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket194952 : Bracket 194952 (16826083279,16826097874) := by
  have hr : runFast 194696 256 (16829883941,16829898518) = (16826083279,16826097874) := by decide +kernel
  have h := run_sound 256 vBracket194696
  change Bracket 194952 (run 194696 256 (16829883941,16829898518)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
