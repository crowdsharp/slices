import TwinJacobsthal.Pass96VRange64

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket72 : Bracket 72 (129717720900,129717720913) := by
  have hr : run 65 7 (137584659605,137584659616) = (129717720900,129717720913) := by decide +kernel
  have h := run_sound 7 vBracket65
  change Bracket 72 (run 65 7 (137584659605,137584659616)) at h
  rwa [hr] at h

theorem vBracket73 : Bracket 73 (129717720900,129717720913) := by
  have hr : run 72 1 (129717720900,129717720913) = (129717720900,129717720913) := by decide +kernel
  have h := run_sound 1 vBracket72
  change Bracket 73 (run 72 1 (129717720900,129717720913)) at h
  rwa [hr] at h

theorem vBracket81 : Bracket 81 (122969790212,122969790227) := by
  have hr : run 73 8 (129717720900,129717720913) = (122969790212,122969790227) := by decide +kernel
  have h := run_sound 8 vBracket73
  change Bracket 81 (run 73 8 (129717720900,129717720913)) at h
  rwa [hr] at h

theorem vBracket82 : Bracket 82 (122969790212,122969790227) := by
  have hr : run 81 1 (122969790212,122969790227) = (122969790212,122969790227) := by decide +kernel
  have h := run_sound 1 vBracket81
  change Bracket 82 (run 81 1 (122969790212,122969790227)) at h
  rwa [hr] at h

theorem vBracket92 : Bracket 92 (117309883799,117309883814) := by
  have hr : run 82 10 (122969790212,122969790227) = (117309883799,117309883814) := by decide +kernel
  have h := run_sound 10 vBracket82
  change Bracket 92 (run 82 10 (122969790212,122969790227)) at h
  rwa [hr] at h

theorem vBracket93 : Bracket 93 (117309883799,117309883814) := by
  have hr : run 92 1 (117309883799,117309883814) = (117309883799,117309883814) := by decide +kernel
  have h := run_sound 1 vBracket92
  change Bracket 93 (run 92 1 (117309883799,117309883814)) at h
  rwa [hr] at h

theorem vBracket102 : Bracket 102 (112616051559,112616051575) := by
  have hr : run 93 9 (117309883799,117309883814) = (112616051559,112616051575) := by decide +kernel
  have h := run_sound 9 vBracket93
  change Bracket 102 (run 93 9 (117309883799,117309883814)) at h
  rwa [hr] at h

theorem vBracket103 : Bracket 103 (112616051559,112616051575) := by
  have hr : run 102 1 (112616051559,112616051575) = (112616051559,112616051575) := by decide +kernel
  have h := run_sound 1 vBracket102
  change Bracket 103 (run 102 1 (112616051559,112616051575)) at h
  rwa [hr] at h

theorem vBracket113 : Bracket 113 (106376879556,106376879573) := by
  have hr : run 103 10 (112616051559,112616051575) = (106376879556,106376879573) := by decide +kernel
  have h := run_sound 10 vBracket103
  change Bracket 113 (run 103 10 (112616051559,112616051575)) at h
  rwa [hr] at h

theorem vBracket114 : Bracket 114 (104494102926,104494102944) := by
  have hr : run 113 1 (106376879556,106376879573) = (104494102926,104494102944) := by decide +kernel
  have h := run_sound 1 vBracket113
  change Bracket 114 (run 113 1 (106376879556,106376879573)) at h
  rwa [hr] at h

theorem vBracket129 : Bracket 129 (102848526501,102848526520) := by
  have hr : run 114 15 (104494102926,104494102944) = (102848526501,102848526520) := by decide +kernel
  have h := run_sound 15 vBracket114
  change Bracket 129 (run 114 15 (104494102926,104494102944)) at h
  rwa [hr] at h

theorem vBracket130 : Bracket 130 (102848526501,102848526520) := by
  have hr : run 129 1 (102848526501,102848526520) = (102848526501,102848526520) := by decide +kernel
  have h := run_sound 1 vBracket129
  change Bracket 130 (run 129 1 (102848526501,102848526520)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
