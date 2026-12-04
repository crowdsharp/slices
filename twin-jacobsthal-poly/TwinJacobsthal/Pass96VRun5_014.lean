import TwinJacobsthal.Pass96VRun5_013
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket51212 : Bracket 51212 (21226004140,21226008383) := by
  have hr : runFast 50956 256 (21245126089,21245130312) = (21226004140,21226008383) := by decide +kernel
  have h := run_sound 256 vBracket50956
  change Bracket 51212 (run 50956 256 (21245126089,21245130312)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket51409 : Bracket 51409 (21211941921,21211946180) := by
  have hr : runFast 51212 197 (21226004140,21226008383) = (21211941921,21211946180) := by decide +kernel
  have h := run_sound 197 vBracket51212
  change Bracket 51409 (run 51212 197 (21226004140,21226008383)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket51410 : Bracket 51410 (21211941921,21211946180) := by
  have hr : runFast 51409 1 (21211941921,21211946180) = (21211941921,21211946180) := by decide +kernel
  have h := run_sound 1 vBracket51409
  change Bracket 51410 (run 51409 1 (21211941921,21211946180)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket51666 : Bracket 51666 (21187253455,21187257741) := by
  have hr : runFast 51410 256 (21211941921,21211946180) = (21187253455,21187257741) := by decide +kernel
  have h := run_sound 256 vBracket51410
  change Bracket 51666 (run 51410 256 (21211941921,21211946180)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket51922 : Bracket 51922 (21166810703,21166815006) := by
  have hr : runFast 51666 256 (21187253455,21187257741) = (21166810703,21166815006) := by decide +kernel
  have h := run_sound 256 vBracket51666
  change Bracket 51922 (run 51666 256 (21187253455,21187257741)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket52178 : Bracket 52178 (21148924762,21148929082) := by
  have hr : runFast 51922 256 (21166810703,21166815006) = (21148924762,21148929082) := by decide +kernel
  have h := run_sound 256 vBracket51922
  change Bracket 52178 (run 51922 256 (21166810703,21166815006)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket52434 : Bracket 52434 (21131136792,21131141131) := by
  have hr : runFast 52178 256 (21148924762,21148929082) = (21131136792,21131141131) := by decide +kernel
  have h := run_sound 256 vBracket52178
  change Bracket 52434 (run 52178 256 (21148924762,21148929082)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket52690 : Bracket 52690 (21114258196,21114262552) := by
  have hr : runFast 52434 256 (21131136792,21131141131) = (21114258196,21114262552) := by decide +kernel
  have h := run_sound 256 vBracket52434
  change Bracket 52690 (run 52434 256 (21131136792,21131141131)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket52946 : Bracket 52946 (21095073992,21095078366) := by
  have hr : runFast 52690 256 (21114258196,21114262552) = (21095073992,21095078366) := by decide +kernel
  have h := run_sound 256 vBracket52690
  change Bracket 52946 (run 52690 256 (21114258196,21114262552)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket53202 : Bracket 53202 (21072828686,21072833084) := by
  have hr : runFast 52946 256 (21095073992,21095078366) = (21072828686,21072833084) := by decide +kernel
  have h := run_sound 256 vBracket52946
  change Bracket 53202 (run 52946 256 (21095073992,21095078366)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket53458 : Bracket 53458 (21055452812,21055457230) := by
  have hr : runFast 53202 256 (21072828686,21072833084) = (21055452812,21055457230) := by decide +kernel
  have h := run_sound 256 vBracket53202
  change Bracket 53458 (run 53202 256 (21072828686,21072833084)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket53714 : Bracket 53714 (21038175367,21038179804) := by
  have hr : runFast 53458 256 (21055452812,21055457230) = (21038175367,21038179804) := by decide +kernel
  have h := run_sound 256 vBracket53458
  change Bracket 53714 (run 53458 256 (21055452812,21055457230)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
