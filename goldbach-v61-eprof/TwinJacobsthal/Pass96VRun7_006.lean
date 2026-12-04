import TwinJacobsthal.Pass96VRun7_005
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket198280 : Bracket 198280 (16779080301,16779095126) := by
  have hr : runFast 198024 256 (16782637074,16782651883) = (16779080301,16779095126) := by decide +kernel
  have h := run_sound 256 vBracket198024
  change Bracket 198280 (run 198024 256 (16782637074,16782651883)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket198536 : Bracket 198536 (16775190638,16775205482) := by
  have hr : runFast 198280 256 (16779080301,16779095126) = (16775190638,16775205482) := by decide +kernel
  have h := run_sound 256 vBracket198280
  change Bracket 198536 (run 198280 256 (16779080301,16779095126)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket198792 : Bracket 198792 (16772150894,16772165752) := by
  have hr : runFast 198536 256 (16775190638,16775205482) = (16772150894,16772165752) := by decide +kernel
  have h := run_sound 256 vBracket198536
  change Bracket 198792 (run 198536 256 (16775190638,16775205482)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket199048 : Bracket 199048 (16767766924,16767781803) := by
  have hr : runFast 198792 256 (16772150894,16772165752) = (16767766924,16767781803) := by decide +kernel
  have h := run_sound 256 vBracket198792
  change Bracket 199048 (run 198792 256 (16772150894,16772165752)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket199304 : Bracket 199304 (16765409905,16765424794) := by
  have hr : runFast 199048 256 (16767766924,16767781803) = (16765409905,16765424794) := by decide +kernel
  have h := run_sound 256 vBracket199048
  change Bracket 199304 (run 199048 256 (16767766924,16767781803)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket199560 : Bracket 199560 (16761711284,16761726190) := by
  have hr : runFast 199304 256 (16765409905,16765424794) = (16761711284,16761726190) := by decide +kernel
  have h := run_sound 256 vBracket199304
  change Bracket 199560 (run 199304 256 (16765409905,16765424794)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket199816 : Bracket 199816 (16757682964,16757697891) := by
  have hr : runFast 199560 256 (16761711284,16761726190) = (16757682964,16757697891) := by decide +kernel
  have h := run_sound 256 vBracket199560
  change Bracket 199816 (run 199560 256 (16761711284,16761726190)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket200000 : Bracket 200000 (16755503552,16755518490) := by
  have hr : runFast 199816 184 (16757682964,16757697891) = (16755503552,16755518490) := by decide +kernel
  have h := run_sound 184 vBracket199816
  change Bracket 200000 (run 199816 184 (16757682964,16757697891)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket200001 : Bracket 200001 (16755503552,16755518490) := by
  have hr : runFast 200000 1 (16755503552,16755518490) = (16755503552,16755518490) := by decide +kernel
  have h := run_sound 1 vBracket200000
  change Bracket 200001 (run 200000 1 (16755503552,16755518490)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
