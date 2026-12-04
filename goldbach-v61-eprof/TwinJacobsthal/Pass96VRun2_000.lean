import TwinJacobsthal.Pass96VRange256

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket275 : Bracket 275 (77444292248,77444292289) := by
  have hr : run 257 18 (79828069864,79828069901) = (77444292248,77444292289) := by decide +kernel
  have h := run_sound 18 vBracket257
  change Bracket 275 (run 257 18 (79828069864,79828069901)) at h
  rwa [hr] at h

theorem vBracket276 : Bracket 276 (77444292248,77444292289) := by
  have hr : run 275 1 (77444292248,77444292289) = (77444292248,77444292289) := by decide +kernel
  have h := run_sound 1 vBracket275
  change Bracket 276 (run 275 1 (77444292248,77444292289)) at h
  rwa [hr] at h

theorem vBracket299 : Bracket 299 (75281016791,75281016835) := by
  have hr : run 276 23 (77444292248,77444292289) = (75281016791,75281016835) := by decide +kernel
  have h := run_sound 23 vBracket276
  change Bracket 299 (run 276 23 (77444292248,77444292289)) at h
  rwa [hr] at h

theorem vBracket300 : Bracket 300 (75281016791,75281016835) := by
  have hr : run 299 1 (75281016791,75281016835) = (75281016791,75281016835) := by decide +kernel
  have h := run_sound 1 vBracket299
  change Bracket 300 (run 299 1 (75281016791,75281016835)) at h
  rwa [hr] at h

theorem vBracket325 : Bracket 325 (73368961788,73368961835) := by
  have hr : run 300 25 (75281016791,75281016835) = (73368961788,73368961835) := by decide +kernel
  have h := run_sound 25 vBracket300
  change Bracket 325 (run 300 25 (75281016791,75281016835)) at h
  rwa [hr] at h

theorem vBracket326 : Bracket 326 (73368961788,73368961835) := by
  have hr : run 325 1 (73368961788,73368961835) = (73368961788,73368961835) := by decide +kernel
  have h := run_sound 1 vBracket325
  change Bracket 326 (run 325 1 (73368961788,73368961835)) at h
  rwa [hr] at h

theorem vBracket350 : Bracket 350 (71661988023,71661988073) := by
  have hr : run 326 24 (73368961788,73368961835) = (71661988023,71661988073) := by decide +kernel
  have h := run_sound 24 vBracket326
  change Bracket 350 (run 326 24 (73368961788,73368961835)) at h
  rwa [hr] at h

theorem vBracket351 : Bracket 351 (71661988023,71661988073) := by
  have hr : run 350 1 (71661988023,71661988073) = (71661988023,71661988073) := by decide +kernel
  have h := run_sound 1 vBracket350
  change Bracket 351 (run 350 1 (71661988023,71661988073)) at h
  rwa [hr] at h

theorem vBracket375 : Bracket 375 (70094978789,70094978842) := by
  have hr : run 351 24 (71661988023,71661988073) = (70094978789,70094978842) := by decide +kernel
  have h := run_sound 24 vBracket351
  change Bracket 375 (run 351 24 (71661988023,71661988073)) at h
  rwa [hr] at h

theorem vBracket376 : Bracket 376 (70094978789,70094978842) := by
  have hr : run 375 1 (70094978789,70094978842) = (70094978789,70094978842) := by decide +kernel
  have h := run_sound 1 vBracket375
  change Bracket 376 (run 375 1 (70094978789,70094978842)) at h
  rwa [hr] at h

theorem vBracket401 : Bracket 401 (68656743952,68656744008) := by
  have hr : run 376 25 (70094978789,70094978842) = (68656743952,68656744008) := by decide +kernel
  have h := run_sound 25 vBracket376
  change Bracket 401 (run 376 25 (70094978789,70094978842)) at h
  rwa [hr] at h

theorem vBracket402 : Bracket 402 (68314316301,68314316358) := by
  have hr : run 401 1 (68656743952,68656744008) = (68314316301,68314316358) := by decide +kernel
  have h := run_sound 1 vBracket401
  change Bracket 402 (run 401 1 (68656743952,68656744008)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
