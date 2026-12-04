import TwinJacobsthal.Pass96VRun5_017
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket61893 : Bracket 61893 (20498656994,20498662033) := by
  have hr : runFast 61637 256 (20513270094,20513275113) = (20498656994,20498662033) := by decide +kernel
  have h := run_sound 256 vBracket61637
  change Bracket 61893 (run 61637 256 (20513270094,20513275113)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket62149 : Bracket 62149 (20481480649,20481485708) := by
  have hr : runFast 61893 256 (20498656994,20498662033) = (20481480649,20481485708) := by decide +kernel
  have h := run_sound 256 vBracket61893
  change Bracket 62149 (run 61893 256 (20498656994,20498662033)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket62405 : Bracket 62405 (20468986650,20468991726) := by
  have hr : runFast 62149 256 (20481480649,20481485708) = (20468986650,20468991726) := by decide +kernel
  have h := run_sound 256 vBracket62149
  change Bracket 62405 (run 62149 256 (20481480649,20481485708)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket62661 : Bracket 62661 (20453283604,20453288703) := by
  have hr : runFast 62405 256 (20468986650,20468991726) = (20453283604,20453288703) := by decide +kernel
  have h := run_sound 256 vBracket62405
  change Bracket 62661 (run 62405 256 (20468986650,20468991726)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket62917 : Bracket 62917 (20440909349,20440914466) := by
  have hr : runFast 62661 256 (20453283604,20453288703) = (20440909349,20440914466) := by decide +kernel
  have h := run_sound 256 vBracket62661
  change Bracket 62917 (run 62661 256 (20453283604,20453288703)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket63145 : Bracket 63145 (20427291572,20427296708) := by
  have hr : runFast 62917 228 (20440909349,20440914466) = (20427291572,20427296708) := by decide +kernel
  have h := run_sound 228 vBracket62917
  change Bracket 63145 (run 62917 228 (20440909349,20440914466)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket63146 : Bracket 63146 (20427291572,20427296708) := by
  have hr : runFast 63145 1 (20427291572,20427296708) = (20427291572,20427296708) := by decide +kernel
  have h := run_sound 1 vBracket63145
  change Bracket 63146 (run 63145 1 (20427291572,20427296708)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket63402 : Bracket 63402 (20412451928,20412457080) := by
  have hr : runFast 63146 256 (20427291572,20427296708) = (20412451928,20412457080) := by decide +kernel
  have h := run_sound 256 vBracket63146
  change Bracket 63402 (run 63146 256 (20427291572,20427296708)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket63658 : Bracket 63658 (20395109545,20395114723) := by
  have hr : runFast 63402 256 (20412451928,20412457080) = (20395109545,20395114723) := by decide +kernel
  have h := run_sound 256 vBracket63402
  change Bracket 63658 (run 63402 256 (20412451928,20412457080)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket63914 : Bracket 63914 (20377208685,20377213888) := by
  have hr : runFast 63658 256 (20395109545,20395114723) = (20377208685,20377213888) := by decide +kernel
  have h := run_sound 256 vBracket63658
  change Bracket 63914 (run 63658 256 (20395109545,20395114723)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket64170 : Bracket 64170 (20365759028,20365764244) := by
  have hr : runFast 63914 256 (20377208685,20377213888) = (20365759028,20365764244) := by decide +kernel
  have h := run_sound 256 vBracket63914
  change Bracket 64170 (run 63914 256 (20377208685,20377213888)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket64426 : Bracket 64426 (20353723931,20353729164) := by
  have hr : runFast 64170 256 (20365759028,20365764244) = (20353723931,20353729164) := by decide +kernel
  have h := run_sound 256 vBracket64170
  change Bracket 64426 (run 64170 256 (20365759028,20365764244)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
