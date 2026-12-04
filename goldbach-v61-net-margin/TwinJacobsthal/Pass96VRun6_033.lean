import TwinJacobsthal.Pass96VRun6_032
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket160255 : Bracket 160255 (17378858608,17378870777) := by
  have hr : runFast 159999 256 (17384069118,17384081264) = (17378858608,17378870777) := by decide +kernel
  have h := run_sound 256 vBracket159999
  change Bracket 160255 (run 159999 256 (17384069118,17384081264)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket160511 : Bracket 160511 (17374958605,17374970790) := by
  have hr : runFast 160255 256 (17378858608,17378870777) = (17374958605,17374970790) := by decide +kernel
  have h := run_sound 256 vBracket160255
  change Bracket 160511 (run 160255 256 (17378858608,17378870777)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket160767 : Bracket 160767 (17369551940,17369564145) := by
  have hr : runFast 160511 256 (17374958605,17374970790) = (17369551940,17369564145) := by decide +kernel
  have h := run_sound 256 vBracket160511
  change Bracket 160767 (run 160511 256 (17374958605,17374970790)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket161023 : Bracket 161023 (17365234152,17365246375) := by
  have hr : runFast 160767 256 (17369551940,17369564145) = (17365234152,17365246375) := by decide +kernel
  have h := run_sound 256 vBracket160767
  change Bracket 161023 (run 160767 256 (17369551940,17369564145)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket161279 : Bracket 161279 (17360924028,17360936267) := by
  have hr : runFast 161023 256 (17365234152,17365246375) = (17360924028,17360936267) := by decide +kernel
  have h := run_sound 256 vBracket161023
  change Bracket 161279 (run 161023 256 (17365234152,17365246375)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket161535 : Bracket 161535 (17356407140,17356419397) := by
  have hr : runFast 161279 256 (17360924028,17360936267) = (17356407140,17356419397) := by decide +kernel
  have h := run_sound 256 vBracket161279
  change Bracket 161535 (run 161279 256 (17360924028,17360936267)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket161791 : Bracket 161791 (17351254805,17351267078) := by
  have hr : runFast 161535 256 (17356407140,17356419397) = (17351254805,17351267078) := by decide +kernel
  have h := run_sound 256 vBracket161535
  change Bracket 161791 (run 161535 256 (17356407140,17356419397)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket162047 : Bracket 162047 (17346969148,17346981438) := by
  have hr : runFast 161791 256 (17351254805,17351267078) = (17346969148,17346981438) := by decide +kernel
  have h := run_sound 256 vBracket161791
  change Bracket 162047 (run 161791 256 (17351254805,17351267078)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket162303 : Bracket 162303 (17343119279,17343131585) := by
  have hr : runFast 162047 256 (17346969148,17346981438) = (17343119279,17343131585) := by decide +kernel
  have h := run_sound 256 vBracket162047
  change Bracket 162303 (run 162047 256 (17346969148,17346981438)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket162559 : Bracket 162559 (17339276624,17339288947) := by
  have hr : runFast 162303 256 (17343119279,17343131585) = (17339276624,17339288947) := by decide +kernel
  have h := run_sound 256 vBracket162303
  change Bracket 162559 (run 162303 256 (17343119279,17343131585)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket162815 : Bracket 162815 (17334161335,17334173678) := by
  have hr : runFast 162559 256 (17339276624,17339288947) = (17334161335,17334173678) := by decide +kernel
  have h := run_sound 256 vBracket162559
  change Bracket 162815 (run 162559 256 (17339276624,17339288947)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket163071 : Bracket 163071 (17329055381,17329067745) := by
  have hr : runFast 162815 256 (17334161335,17334173678) = (17329055381,17329067745) := by decide +kernel
  have h := run_sound 256 vBracket162815
  change Bracket 163071 (run 162815 256 (17334161335,17334173678)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
