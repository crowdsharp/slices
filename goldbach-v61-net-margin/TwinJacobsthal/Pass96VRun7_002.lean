import TwinJacobsthal.Pass96VRun7_001
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket186401 : Bracket 186401 (16949385004,16949399013) := by
  have hr : runFast 186145 256 (16953753432,16953767421) = (16949385004,16949399013) := by decide +kernel
  have h := run_sound 256 vBracket186145
  change Bracket 186401 (run 186145 256 (16953753432,16953767421)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket186657 : Bracket 186657 (16946296174,16946310198) := by
  have hr : runFast 186401 256 (16949385004,16949399013) = (16946296174,16946310198) := by decide +kernel
  have h := run_sound 256 vBracket186401
  change Bracket 186657 (run 186401 256 (16949385004,16949399013)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket186913 : Bracket 186913 (16942304487,16942318531) := by
  have hr : runFast 186657 256 (16946296174,16946310198) = (16942304487,16942318531) := by decide +kernel
  have h := run_sound 256 vBracket186657
  change Bracket 186913 (run 186657 256 (16946296174,16946310198)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket187169 : Bracket 187169 (16938501017,16938515080) := by
  have hr : runFast 186913 256 (16942304487,16942318531) = (16938501017,16938515080) := by decide +kernel
  have h := run_sound 256 vBracket186913
  change Bracket 187169 (run 186913 256 (16942304487,16942318531)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket187425 : Bracket 187425 (16933979736,16933993817) := by
  have hr : runFast 187169 256 (16938501017,16938515080) = (16933979736,16933993817) := by decide +kernel
  have h := run_sound 256 vBracket187169
  change Bracket 187425 (run 187169 256 (16938501017,16938515080)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket187681 : Bracket 187681 (16930368570,16930382668) := by
  have hr : runFast 187425 256 (16933979736,16933993817) = (16930368570,16930382668) := by decide +kernel
  have h := run_sound 256 vBracket187425
  change Bracket 187681 (run 187425 256 (16933979736,16933993817)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket187937 : Bracket 187937 (16926763421,16926777537) := by
  have hr : runFast 187681 256 (16930368570,16930382668) = (16926763421,16926777537) := by decide +kernel
  have h := run_sound 256 vBracket187681
  change Bracket 187937 (run 187681 256 (16930368570,16930382668)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket188193 : Bracket 188193 (16923883626,16923897754) := by
  have hr : runFast 187937 256 (16926763421,16926777537) = (16923883626,16923897754) := by decide +kernel
  have h := run_sound 256 vBracket187937
  change Bracket 188193 (run 187937 256 (16926763421,16926777537)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket188449 : Bracket 188449 (16919930263,16919944404) := by
  have hr : runFast 188193 256 (16923883626,16923897754) = (16919930263,16919944404) := by decide +kernel
  have h := run_sound 256 vBracket188193
  change Bracket 188449 (run 188193 256 (16923883626,16923897754)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket188705 : Bracket 188705 (16916521268,16916535425) := by
  have hr : runFast 188449 256 (16919930263,16919944404) = (16916521268,16916535425) := by decide +kernel
  have h := run_sound 256 vBracket188449
  change Bracket 188705 (run 188449 256 (16919930263,16919944404)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket188961 : Bracket 188961 (16912042757,16912056932) := by
  have hr : runFast 188705 256 (16916521268,16916535425) = (16912042757,16912056932) := by decide +kernel
  have h := run_sound 256 vBracket188705
  change Bracket 188961 (run 188705 256 (16916521268,16916535425)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket189217 : Bracket 189217 (16909180851,16909195038) := by
  have hr : runFast 188961 256 (16912042757,16912056932) = (16909180851,16909195038) := by decide +kernel
  have h := run_sound 256 vBracket188961
  change Bracket 189217 (run 188961 256 (16912042757,16912056932)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
