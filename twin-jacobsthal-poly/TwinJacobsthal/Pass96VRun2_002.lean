import TwinJacobsthal.Pass96VRun2_001

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket614 : Bracket 614 (59884756925,59884757006) := by
  have hr : run 581 33 (61096799444,61096799519) = (59884756925,59884757006) := by decide +kernel
  have h := run_sound 33 vBracket581
  change Bracket 614 (run 581 33 (61096799444,61096799519)) at h
  rwa [hr] at h

theorem vBracket615 : Bracket 615 (59884756925,59884757006) := by
  have hr : run 614 1 (59884756925,59884757006) = (59884756925,59884757006) := by decide +kernel
  have h := run_sound 1 vBracket614
  change Bracket 615 (run 614 1 (59884756925,59884757006)) at h
  rwa [hr] at h

theorem vBracket655 : Bracket 655 (58578085083,58578085169) := by
  have hr : run 615 40 (59884756925,59884757006) = (58578085083,58578085169) := by decide +kernel
  have h := run_sound 40 vBracket615
  change Bracket 655 (run 615 40 (59884756925,59884757006)) at h
  rwa [hr] at h

theorem vBracket656 : Bracket 656 (58578085083,58578085169) := by
  have hr : run 655 1 (58578085083,58578085169) = (58578085083,58578085169) := by decide +kernel
  have h := run_sound 1 vBracket655
  change Bracket 656 (run 655 1 (58578085083,58578085169)) at h
  rwa [hr] at h

theorem vBracket704 : Bracket 704 (57378393054,57378393146) := by
  have hr : run 656 48 (58578085083,58578085169) = (57378393054,57378393146) := by decide +kernel
  have h := run_sound 48 vBracket656
  change Bracket 704 (run 656 48 (58578085083,58578085169)) at h
  rwa [hr] at h

theorem vBracket705 : Bracket 705 (57378393054,57378393146) := by
  have hr : run 704 1 (57378393054,57378393146) = (57378393054,57378393146) := by decide +kernel
  have h := run_sound 1 vBracket704
  change Bracket 705 (run 704 1 (57378393054,57378393146)) at h
  rwa [hr] at h

theorem vBracket754 : Bracket 754 (56288949991,56288950090) := by
  have hr : run 705 49 (57378393054,57378393146) = (56288949991,56288950090) := by decide +kernel
  have h := run_sound 49 vBracket705
  change Bracket 754 (run 705 49 (57378393054,57378393146)) at h
  rwa [hr] at h

theorem vBracket755 : Bracket 755 (56288949991,56288950090) := by
  have hr : run 754 1 (56288949991,56288950090) = (56288949991,56288950090) := by decide +kernel
  have h := run_sound 1 vBracket754
  change Bracket 755 (run 754 1 (56288949991,56288950090)) at h
  rwa [hr] at h

theorem vBracket803 : Bracket 803 (55421589671,55421589775) := by
  have hr : run 755 48 (56288949991,56288950090) = (55421589671,55421589775) := by decide +kernel
  have h := run_sound 48 vBracket755
  change Bracket 803 (run 755 48 (56288949991,56288950090)) at h
  rwa [hr] at h

theorem vBracket804 : Bracket 804 (55421589671,55421589775) := by
  have hr : run 803 1 (55421589671,55421589775) = (55421589671,55421589775) := by decide +kernel
  have h := run_sound 1 vBracket803
  change Bracket 804 (run 803 1 (55421589671,55421589775)) at h
  rwa [hr] at h

theorem vBracket846 : Bracket 846 (54485211465,54485211574) := by
  have hr : run 804 42 (55421589671,55421589775) = (54485211465,54485211574) := by decide +kernel
  have h := run_sound 42 vBracket804
  change Bracket 846 (run 804 42 (55421589671,55421589775)) at h
  rwa [hr] at h

theorem vBracket847 : Bracket 847 (54485211465,54485211574) := by
  have hr : run 846 1 (54485211465,54485211574) = (54485211465,54485211574) := by decide +kernel
  have h := run_sound 1 vBracket846
  change Bracket 847 (run 846 1 (54485211465,54485211574)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
