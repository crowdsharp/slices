import TwinJacobsthal.Pass96VRun7_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket189473 : Bracket 189473 (16904716310,16904730519) := by
  have hr : runFast 189217 256 (16909180851,16909195038) = (16904716310,16904730519) := by decide +kernel
  have h := run_sound 256 vBracket189217
  change Bracket 189473 (run 189217 256 (16909180851,16909195038)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket189729 : Bracket 189729 (16900436930,16900451159) := by
  have hr : runFast 189473 256 (16904716310,16904730519) = (16900436930,16900451159) := by decide +kernel
  have h := run_sound 256 vBracket189473
  change Bracket 189729 (run 189473 256 (16904716310,16904730519)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket189985 : Bracket 189985 (16896342869,16896357119) := by
  have hr : runFast 189729 256 (16900436930,16900451159) = (16896342869,16896357119) := by decide +kernel
  have h := run_sound 256 vBracket189729
  change Bracket 189985 (run 189729 256 (16900436930,16900451159)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket190087 : Bracket 190087 (16895275904,16895290159) := by
  have hr : runFast 189985 102 (16896342869,16896357119) = (16895275904,16895290159) := by decide +kernel
  have h := run_sound 102 vBracket189985
  change Bracket 190087 (run 189985 102 (16896342869,16896357119)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket190088 : Bracket 190088 (16895275904,16895290159) := by
  have hr : runFast 190087 1 (16895275904,16895290159) = (16895275904,16895290159) := by decide +kernel
  have h := run_sound 1 vBracket190087
  change Bracket 190088 (run 190087 1 (16895275904,16895290159)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket190344 : Bracket 190344 (16891901217,16891915488) := by
  have hr : runFast 190088 256 (16895275904,16895290159) = (16891901217,16891915488) := by decide +kernel
  have h := run_sound 256 vBracket190088
  change Bracket 190344 (run 190088 256 (16895275904,16895290159)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket190600 : Bracket 190600 (16888709039,16888723326) := by
  have hr : runFast 190344 256 (16891901217,16891915488) = (16888709039,16888723326) := by decide +kernel
  have h := run_sound 256 vBracket190344
  change Bracket 190600 (run 190344 256 (16891901217,16891915488)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket190856 : Bracket 190856 (16884282268,16884296577) := by
  have hr : runFast 190600 256 (16888709039,16888723326) = (16884282268,16884296577) := by decide +kernel
  have h := run_sound 256 vBracket190600
  change Bracket 190856 (run 190600 256 (16888709039,16888723326)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket191112 : Bracket 191112 (16881099936,16881114261) := by
  have hr : runFast 190856 256 (16884282268,16884296577) = (16881099936,16881114261) := by decide +kernel
  have h := run_sound 256 vBracket190856
  change Bracket 191112 (run 190856 256 (16884282268,16884296577)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket191368 : Bracket 191368 (16877745665,16877760007) := by
  have hr : runFast 191112 256 (16881099936,16881114261) = (16877745665,16877760007) := by decide +kernel
  have h := run_sound 256 vBracket191112
  change Bracket 191368 (run 191112 256 (16881099936,16881114261)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket191624 : Bracket 191624 (16873692082,16873706444) := by
  have hr : runFast 191368 256 (16877745665,16877760007) = (16873692082,16873706444) := by decide +kernel
  have h := run_sound 256 vBracket191368
  change Bracket 191624 (run 191368 256 (16877745665,16877760007)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket191880 : Bracket 191880 (16869820513,16869834896) := by
  have hr : runFast 191624 256 (16873692082,16873706444) = (16869820513,16869834896) := by decide +kernel
  have h := run_sound 256 vBracket191624
  change Bracket 191880 (run 191624 256 (16873692082,16873706444)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96
