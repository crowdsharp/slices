import TwinJacobsthal.Pass96VRun6_013
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket105120 : Bracket 105120 (18668703961,18668712192) := by
  have hr : runFast 104864 256 (18675462907,18675471121) = (18668703961,18668712192) := by decide +kernel
  have h := run_sound 256 vBracket104864
  change Bracket 105120 (run 104864 256 (18675462907,18675471121)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket105376 : Bracket 105376 (18660547752,18660556003) := by
  have hr : runFast 105120 256 (18668703961,18668712192) = (18660547752,18660556003) := by decide +kernel
  have h := run_sound 256 vBracket105120
  change Bracket 105376 (run 105120 256 (18668703961,18668712192)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket105632 : Bracket 105632 (18652413198,18652421470) := by
  have hr : runFast 105376 256 (18660547752,18660556003) = (18652413198,18652421470) := by decide +kernel
  have h := run_sound 256 vBracket105376
  change Bracket 105632 (run 105376 256 (18660547752,18660556003)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket105888 : Bracket 105888 (18646064410,18646072696) := by
  have hr : runFast 105632 256 (18652413198,18652421470) = (18646064410,18646072696) := by decide +kernel
  have h := run_sound 256 vBracket105632
  change Bracket 105888 (run 105632 256 (18652413198,18652421470)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket106144 : Bracket 106144 (18638678411,18638686717) := by
  have hr : runFast 105888 256 (18646064410,18646072696) = (18638678411,18638686717) := by decide +kernel
  have h := run_sound 256 vBracket105888
  change Bracket 106144 (run 105888 256 (18646064410,18646072696)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket106400 : Bracket 106400 (18629210931,18629219257) := by
  have hr : runFast 106144 256 (18638678411,18638686717) = (18629210931,18629219257) := by decide +kernel
  have h := run_sound 256 vBracket106144
  change Bracket 106400 (run 106144 256 (18638678411,18638686717)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket106656 : Bracket 106656 (18622566368,18622574709) := by
  have hr : runFast 106400 256 (18629210931,18629219257) = (18622566368,18622574709) := by decide +kernel
  have h := run_sound 256 vBracket106400
  change Bracket 106656 (run 106400 256 (18629210931,18629219257)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket106912 : Bracket 106912 (18612801550,18612809915) := by
  have hr : runFast 106656 256 (18622566368,18622574709) = (18612801550,18612809915) := by decide +kernel
  have h := run_sound 256 vBracket106656
  change Bracket 106912 (run 106656 256 (18622566368,18622574709)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket107168 : Bracket 107168 (18605499244,18605507629) := by
  have hr : runFast 106912 256 (18612801550,18612809915) = (18605499244,18605507629) := by decide +kernel
  have h := run_sound 256 vBracket106912
  change Bracket 107168 (run 106912 256 (18612801550,18612809915)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket107424 : Bracket 107424 (18599256332,18599264733) := by
  have hr : runFast 107168 256 (18605499244,18605507629) = (18599256332,18599264733) := by decide +kernel
  have h := run_sound 256 vBracket107168
  change Bracket 107424 (run 107168 256 (18605499244,18605507629)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket107680 : Bracket 107680 (18593723254,18593731668) := by
  have hr : runFast 107424 256 (18599256332,18599264733) = (18593723254,18593731668) := by decide +kernel
  have h := run_sound 256 vBracket107424
  change Bracket 107680 (run 107424 256 (18599256332,18599264733)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket107936 : Bracket 107936 (18585446088,18585454525) := by
  have hr : runFast 107680 256 (18593723254,18593731668) = (18585446088,18585454525) := by decide +kernel
  have h := run_sound 256 vBracket107680
  change Bracket 107936 (run 107680 256 (18593723254,18593731668)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
