import TwinJacobsthal.Pass96VRange4096
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket4321 : Bracket 4321 (35500431864,35500432314) := by
  have hr : runFast 4097 224 (35942229574,35942230007) = (35500431864,35500432314) := by decide +kernel
  have h := run_sound 224 vBracket4097
  change Bracket 4321 (run 4097 224 (35942229574,35942230007)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4322 : Bracket 4322 (35500431864,35500432314) := by
  have hr : runFast 4321 1 (35500431864,35500432314) = (35500431864,35500432314) := by decide +kernel
  have h := run_sound 1 vBracket4321
  change Bracket 4322 (run 4321 1 (35500431864,35500432314)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4551 : Bracket 4551 (35071077955,35071078423) := by
  have hr : runFast 4322 229 (35500431864,35500432314) = (35071077955,35071078423) := by decide +kernel
  have h := run_sound 229 vBracket4322
  change Bracket 4551 (run 4322 229 (35500431864,35500432314)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4552 : Bracket 4552 (35071077955,35071078423) := by
  have hr : runFast 4551 1 (35071077955,35071078423) = (35071077955,35071078423) := by decide +kernel
  have h := run_sound 1 vBracket4551
  change Bracket 4552 (run 4551 1 (35071077955,35071078423)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4791 : Bracket 4791 (34668007940,34668008428) := by
  have hr : runFast 4552 239 (35071077955,35071078423) = (34668007940,34668008428) := by decide +kernel
  have h := run_sound 239 vBracket4552
  change Bracket 4791 (run 4552 239 (35071077955,35071078423)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket4792 : Bracket 4792 (34668007940,34668008428) := by
  have hr : runFast 4791 1 (34668007940,34668008428) = (34668007940,34668008428) := by decide +kernel
  have h := run_sound 1 vBracket4791
  change Bracket 4792 (run 4791 1 (34668007940,34668008428)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5033 : Bracket 5033 (34247875173,34247875685) := by
  have hr : runFast 4792 241 (34668007940,34668008428) = (34247875173,34247875685) := by decide +kernel
  have h := run_sound 241 vBracket4792
  change Bracket 5033 (run 4792 241 (34668007940,34668008428)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5034 : Bracket 5034 (34247875173,34247875685) := by
  have hr : runFast 5033 1 (34247875173,34247875685) = (34247875173,34247875685) := by decide +kernel
  have h := run_sound 1 vBracket5033
  change Bracket 5034 (run 5033 1 (34247875173,34247875685)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5290 : Bracket 5290 (33891314504,33891315038) := by
  have hr : runFast 5034 256 (34247875173,34247875685) = (33891314504,33891315038) := by decide +kernel
  have h := run_sound 256 vBracket5034
  change Bracket 5290 (run 5034 256 (34247875173,34247875685)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5302 : Bracket 5302 (33878518085,33878518620) := by
  have hr : runFast 5290 12 (33891314504,33891315038) = (33878518085,33878518620) := by decide +kernel
  have h := run_sound 12 vBracket5290
  change Bracket 5302 (run 5290 12 (33891314504,33891315038)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5303 : Bracket 5303 (33878518085,33878518620) := by
  have hr : runFast 5302 1 (33878518085,33878518620) = (33878518085,33878518620) := by decide +kernel
  have h := run_sound 1 vBracket5302
  change Bracket 5303 (run 5302 1 (33878518085,33878518620)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket5555 : Bracket 5555 (33506110317,33506110876) := by
  have hr : runFast 5303 252 (33878518085,33878518620) = (33506110317,33506110876) := by decide +kernel
  have h := run_sound 252 vBracket5303
  change Bracket 5555 (run 5303 252 (33878518085,33878518620)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
