import TwinJacobsthal.Pass96VRun4_004
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket11562 : Bracket 11562 (28489193383,28489194486) := by
  have hr : runFast 11561 1 (28489193383,28489194486) = (28489193383,28489194486) := by decide +kernel
  have h := run_sound 1 vBracket11561
  change Bracket 11562 (run 11561 1 (28489193383,28489194486)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket11818 : Bracket 11818 (28372535177,28372536300) := by
  have hr : runFast 11562 256 (28489193383,28489194486) = (28372535177,28372536300) := by decide +kernel
  have h := run_sound 256 vBracket11562
  change Bracket 11818 (run 11562 256 (28489193383,28489194486)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12074 : Bracket 12074 (28230336100,28230337245) := by
  have hr : runFast 11818 256 (28372535177,28372536300) = (28230336100,28230337245) := by decide +kernel
  have h := run_sound 256 vBracket11818
  change Bracket 12074 (run 11818 256 (28372535177,28372536300)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12122 : Bracket 12122 (28202368339,28202369490) := by
  have hr : runFast 12074 48 (28230336100,28230337245) = (28202368339,28202369490) := by decide +kernel
  have h := run_sound 48 vBracket12074
  change Bracket 12122 (run 12074 48 (28230336100,28230337245)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12123 : Bracket 12123 (28202368339,28202369490) := by
  have hr : runFast 12122 1 (28202368339,28202369490) = (28202368339,28202369490) := by decide +kernel
  have h := run_sound 1 vBracket12122
  change Bracket 12123 (run 12122 1 (28202368339,28202369490)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12379 : Bracket 12379 (28087521994,28087523165) := by
  have hr : runFast 12123 256 (28202368339,28202369490) = (28087521994,28087523165) := by decide +kernel
  have h := run_sound 256 vBracket12123
  change Bracket 12379 (run 12123 256 (28202368339,28202369490)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12635 : Bracket 12635 (27948579798,27948580993) := by
  have hr : runFast 12379 256 (28087521994,28087523165) = (27948579798,27948580993) := by decide +kernel
  have h := run_sound 256 vBracket12379
  change Bracket 12635 (run 12379 256 (28087521994,28087523165)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12714 : Bracket 12714 (27904496680,27904497883) := by
  have hr : runFast 12635 79 (27948579798,27948580993) = (27904496680,27904497883) := by decide +kernel
  have h := run_sound 79 vBracket12635
  change Bracket 12714 (run 12635 79 (27948579798,27948580993)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12715 : Bracket 12715 (27904496680,27904497883) := by
  have hr : runFast 12714 1 (27904496680,27904497883) = (27904496680,27904497883) := by decide +kernel
  have h := run_sound 1 vBracket12714
  change Bracket 12715 (run 12714 1 (27904496680,27904497883)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket12971 : Bracket 12971 (27791807575,27791808799) := by
  have hr : runFast 12715 256 (27904496680,27904497883) = (27791807575,27791808799) := by decide +kernel
  have h := run_sound 256 vBracket12715
  change Bracket 12971 (run 12715 256 (27904496680,27904497883)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket13227 : Bracket 13227 (27673180827,27673182074) := by
  have hr : runFast 12971 256 (27791807575,27791808799) = (27673180827,27673182074) := by decide +kernel
  have h := run_sound 256 vBracket12971
  change Bracket 13227 (run 12971 256 (27791807575,27791808799)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket13370 : Bracket 13370 (27614964114,27614965373) := by
  have hr : runFast 13227 143 (27673180827,27673182074) = (27614964114,27614965373) := by decide +kernel
  have h := run_sound 143 vBracket13227
  change Bracket 13370 (run 13227 143 (27673180827,27673182074)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
