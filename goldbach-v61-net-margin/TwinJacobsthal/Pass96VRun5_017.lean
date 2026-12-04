import TwinJacobsthal.Pass96VRun5_016
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket59147 : Bracket 59147 (20663338490,20663343330) := by
  have hr : runFast 58891 256 (20684358276,20684363093) = (20663338490,20663343330) := by decide +kernel
  have h := run_sound 256 vBracket58891
  change Bracket 59147 (run 58891 256 (20684358276,20684363093)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket59403 : Bracket 59403 (20645915839,20645920699) := by
  have hr : runFast 59147 256 (20663338490,20663343330) = (20645915839,20645920699) := by decide +kernel
  have h := run_sound 256 vBracket59147
  change Bracket 59403 (run 59147 256 (20663338490,20663343330)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket59659 : Bracket 59659 (20629272744,20629277622) := by
  have hr : runFast 59403 256 (20645915839,20645920699) = (20629272744,20629277622) := by decide +kernel
  have h := run_sound 256 vBracket59403
  change Bracket 59659 (run 59403 256 (20645915839,20645920699)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket59844 : Bracket 59844 (20616843859,20616848751) := by
  have hr : runFast 59659 185 (20629272744,20629277622) = (20616843859,20616848751) := by decide +kernel
  have h := run_sound 185 vBracket59659
  change Bracket 59844 (run 59659 185 (20629272744,20629277622)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket59845 : Bracket 59845 (20616843859,20616848751) := by
  have hr : runFast 59844 1 (20616843859,20616848751) = (20616843859,20616848751) := by decide +kernel
  have h := run_sound 1 vBracket59844
  change Bracket 59845 (run 59844 1 (20616843859,20616848751)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket60101 : Bracket 60101 (20603788294,20603793203) := by
  have hr : runFast 59845 256 (20616843859,20616848751) = (20603788294,20603793203) := by decide +kernel
  have h := run_sound 256 vBracket59845
  change Bracket 60101 (run 59845 256 (20616843859,20616848751)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket60357 : Bracket 60357 (20587372005,20587376934) := by
  have hr : runFast 60101 256 (20603788294,20603793203) = (20587372005,20587376934) := by decide +kernel
  have h := run_sound 256 vBracket60101
  change Bracket 60357 (run 60101 256 (20603788294,20603793203)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket60613 : Bracket 60613 (20575123238,20575128181) := by
  have hr : runFast 60357 256 (20587372005,20587376934) = (20575123238,20575128181) := by decide +kernel
  have h := run_sound 256 vBracket60357
  change Bracket 60613 (run 60357 256 (20587372005,20587376934)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket60869 : Bracket 60869 (20558863867,20558868829) := by
  have hr : runFast 60613 256 (20575123238,20575128181) = (20558863867,20558868829) := by decide +kernel
  have h := run_sound 256 vBracket60613
  change Bracket 60869 (run 60613 256 (20575123238,20575128181)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket61125 : Bracket 61125 (20543359818,20543364801) := by
  have hr : runFast 60869 256 (20558863867,20558868829) = (20543359818,20543364801) := by decide +kernel
  have h := run_sound 256 vBracket60869
  change Bracket 61125 (run 60869 256 (20558863867,20558868829)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket61381 : Bracket 61381 (20529950479,20529955478) := by
  have hr : runFast 61125 256 (20543359818,20543364801) = (20529950479,20529955478) := by decide +kernel
  have h := run_sound 256 vBracket61125
  change Bracket 61381 (run 61125 256 (20543359818,20543364801)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket61637 : Bracket 61637 (20513270094,20513275113) := by
  have hr : runFast 61381 256 (20529950479,20529955478) = (20513270094,20513275113) := by decide +kernel
  have h := run_sound 256 vBracket61381
  change Bracket 61637 (run 61381 256 (20529950479,20529955478)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
