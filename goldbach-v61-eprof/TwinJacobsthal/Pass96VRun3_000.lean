import TwinJacobsthal.Pass96VRange1024
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket1087 : Bracket 1087 (50749432021,50749432155) := by
  have hr : runFast 1025 62 (51529929535,51529929662) = (50749432021,50749432155) := by decide +kernel
  have h := run_sound 62 vBracket1025
  change Bracket 1087 (run 1025 62 (51529929535,51529929662)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1088 : Bracket 1088 (50656056801,50656056935) := by
  have hr : runFast 1087 1 (50749432021,50749432155) = (50656056801,50656056935) := by decide +kernel
  have h := run_sound 1 vBracket1087
  change Bracket 1088 (run 1087 1 (50749432021,50749432155)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1147 : Bracket 1147 (49928899706,49928899846) := by
  have hr : runFast 1088 59 (50656056801,50656056935) = (49928899706,49928899846) := by decide +kernel
  have h := run_sound 59 vBracket1088
  change Bracket 1147 (run 1088 59 (50656056801,50656056935)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1148 : Bracket 1148 (49928899706,49928899846) := by
  have hr : runFast 1147 1 (49928899706,49928899846) = (49928899706,49928899846) := by decide +kernel
  have h := run_sound 1 vBracket1147
  change Bracket 1148 (run 1147 1 (49928899706,49928899846)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1215 : Bracket 1215 (49171698792,49171698937) := by
  have hr : runFast 1148 67 (49928899706,49928899846) = (49171698792,49171698937) := by decide +kernel
  have h := run_sound 67 vBracket1148
  change Bracket 1215 (run 1148 67 (49928899706,49928899846)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1216 : Bracket 1216 (49171698792,49171698937) := by
  have hr : runFast 1215 1 (49171698792,49171698937) = (49171698792,49171698937) := by decide +kernel
  have h := run_sound 1 vBracket1215
  change Bracket 1216 (run 1215 1 (49171698792,49171698937)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1283 : Bracket 1283 (48464874218,48464874371) := by
  have hr : runFast 1216 67 (49171698792,49171698937) = (48464874218,48464874371) := by decide +kernel
  have h := run_sound 67 vBracket1216
  change Bracket 1283 (run 1216 67 (49171698792,49171698937)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1284 : Bracket 1284 (48389324920,48389325074) := by
  have hr : runFast 1283 1 (48464874218,48464874371) = (48389324920,48389325074) := by decide +kernel
  have h := run_sound 1 vBracket1283
  change Bracket 1284 (run 1283 1 (48464874218,48464874371)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1351 : Bracket 1351 (47726461063,47726461222) := by
  have hr : runFast 1284 67 (48389324920,48389325074) = (47726461063,47726461222) := by decide +kernel
  have h := run_sound 67 vBracket1284
  change Bracket 1351 (run 1284 67 (48389324920,48389325074)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1352 : Bracket 1352 (47726461063,47726461222) := by
  have hr : runFast 1351 1 (47726461063,47726461222) = (47726461063,47726461222) := by decide +kernel
  have h := run_sound 1 vBracket1351
  change Bracket 1352 (run 1351 1 (47726461063,47726461222)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1428 : Bracket 1428 (47180666419,47180666583) := by
  have hr : runFast 1352 76 (47726461063,47726461222) = (47180666419,47180666583) := by decide +kernel
  have h := run_sound 76 vBracket1352
  change Bracket 1428 (run 1352 76 (47726461063,47726461222)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket1429 : Bracket 1429 (47180666419,47180666583) := by
  have hr : runFast 1428 1 (47180666419,47180666583) = (47180666419,47180666583) := by decide +kernel
  have h := run_sound 1 vBracket1428
  change Bracket 1429 (run 1428 1 (47180666419,47180666583)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
