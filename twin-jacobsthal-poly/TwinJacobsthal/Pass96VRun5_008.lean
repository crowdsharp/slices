import TwinJacobsthal.Pass96VRun5_007
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket35852 : Bracket 35852 (22686653157,22686656229) := by
  have hr : runFast 35596 256 (22710782225,22710785284) = (22686653157,22686656229) := by decide +kernel
  have h := run_sound 256 vBracket35596
  change Bracket 35852 (run 35596 256 (22710782225,22710785284)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36108 : Bracket 36108 (22653891531,22653894626) := by
  have hr : runFast 35852 256 (22686653157,22686656229) = (22653891531,22653894626) := by decide +kernel
  have h := run_sound 256 vBracket35852
  change Bracket 36108 (run 35852 256 (22686653157,22686656229)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36109 : Bracket 36109 (22653891531,22653894626) := by
  have hr : runFast 36108 1 (22653891531,22653894626) = (22653891531,22653894626) := by decide +kernel
  have h := run_sound 1 vBracket36108
  change Bracket 36109 (run 36108 1 (22653891531,22653894626)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36110 : Bracket 36110 (22652636780,22652639876) := by
  have hr : runFast 36109 1 (22653891531,22653894626) = (22652636780,22652639876) := by decide +kernel
  have h := run_sound 1 vBracket36109
  change Bracket 36110 (run 36109 1 (22653891531,22653894626)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36366 : Bracket 36366 (22625156363,22625159474) := by
  have hr : runFast 36110 256 (22652636780,22652639876) = (22625156363,22625159474) := by decide +kernel
  have h := run_sound 256 vBracket36110
  change Bracket 36366 (run 36110 256 (22652636780,22652639876)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36622 : Bracket 36622 (22595424890,22595428019) := by
  have hr : runFast 36366 256 (22625156363,22625159474) = (22595424890,22595428019) := by decide +kernel
  have h := run_sound 256 vBracket36366
  change Bracket 36622 (run 36366 256 (22625156363,22625159474)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket36878 : Bracket 36878 (22561018430,22561021583) := by
  have hr : runFast 36622 256 (22595424890,22595428019) = (22561018430,22561021583) := by decide +kernel
  have h := run_sound 256 vBracket36622
  change Bracket 36878 (run 36622 256 (22595424890,22595428019)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket37134 : Bracket 37134 (22530544512,22530547689) := by
  have hr : runFast 36878 256 (22561018430,22561021583) = (22530544512,22530547689) := by decide +kernel
  have h := run_sound 256 vBracket36878
  change Bracket 37134 (run 36878 256 (22561018430,22561021583)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket37390 : Bracket 37390 (22501545215,22501548412) := by
  have hr : runFast 37134 256 (22530544512,22530547689) = (22501545215,22501548412) := by decide +kernel
  have h := run_sound 256 vBracket37134
  change Bracket 37390 (run 37134 256 (22530544512,22530547689)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket37646 : Bracket 37646 (22467991750,22467994971) := by
  have hr : runFast 37390 256 (22501545215,22501548412) = (22467991750,22467994971) := by decide +kernel
  have h := run_sound 256 vBracket37390
  change Bracket 37646 (run 37390 256 (22501545215,22501548412)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket37902 : Bracket 37902 (22443028797,22443032035) := by
  have hr : runFast 37646 256 (22467991750,22467994971) = (22443028797,22443032035) := by decide +kernel
  have h := run_sound 256 vBracket37646
  change Bracket 37902 (run 37646 256 (22467991750,22467994971)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket37969 : Bracket 37969 (22437115419,22437118661) := by
  have hr : runFast 37902 67 (22443028797,22443032035) = (22437115419,22437118661) := by decide +kernel
  have h := run_sound 67 vBracket37902
  change Bracket 37969 (run 37902 67 (22443028797,22443032035)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
