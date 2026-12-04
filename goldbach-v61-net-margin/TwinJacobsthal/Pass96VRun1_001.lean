import TwinJacobsthal.Pass96VRun1_000

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket141 : Bracket 141 (98363835959,98363835981) := by
  have hr : run 130 11 (102848526501,102848526520) = (98363835959,98363835981) := by decide +kernel
  have h := run_sound 11 vBracket130
  change Bracket 141 (run 130 11 (102848526501,102848526520)) at h
  rwa [hr] at h

theorem vBracket142 : Bracket 142 (98363835959,98363835981) := by
  have hr : run 141 1 (98363835959,98363835981) = (98363835959,98363835981) := by decide +kernel
  have h := run_sound 1 vBracket141
  change Bracket 142 (run 141 1 (98363835959,98363835981)) at h
  rwa [hr] at h

theorem vBracket157 : Bracket 157 (95758171430,95758171452) := by
  have hr : run 142 15 (98363835959,98363835981) = (95758171430,95758171452) := by decide +kernel
  have h := run_sound 15 vBracket142
  change Bracket 157 (run 142 15 (98363835959,98363835981)) at h
  rwa [hr] at h

theorem vBracket158 : Bracket 158 (94538322112,94538322135) := by
  have hr : run 157 1 (95758171430,95758171452) = (94538322112,94538322135) := by decide +kernel
  have h := run_sound 1 vBracket157
  change Bracket 158 (run 157 1 (95758171430,95758171452)) at h
  rwa [hr] at h

theorem vBracket168 : Bracket 168 (92260039193,92260039218) := by
  have hr : run 158 10 (94538322112,94538322135) = (92260039193,92260039218) := by decide +kernel
  have h := run_sound 10 vBracket158
  change Bracket 168 (run 158 10 (94538322112,94538322135)) at h
  rwa [hr] at h

theorem vBracket169 : Bracket 169 (92260039193,92260039218) := by
  have hr : run 168 1 (92260039193,92260039218) = (92260039193,92260039218) := by decide +kernel
  have h := run_sound 1 vBracket168
  change Bracket 169 (run 168 1 (92260039193,92260039218)) at h
  rwa [hr] at h

theorem vBracket185 : Bracket 185 (89178124300,89178124328) := by
  have hr : run 169 16 (92260039193,92260039218) = (89178124300,89178124328) := by decide +kernel
  have h := run_sound 16 vBracket169
  change Bracket 185 (run 169 16 (92260039193,92260039218)) at h
  rwa [hr] at h

theorem vBracket186 : Bracket 186 (89178124300,89178124328) := by
  have hr : run 185 1 (89178124300,89178124328) = (89178124300,89178124328) := by decide +kernel
  have h := run_sound 1 vBracket185
  change Bracket 186 (run 185 1 (89178124300,89178124328)) at h
  rwa [hr] at h

theorem vBracket203 : Bracket 203 (85574498685,85574498717) := by
  have hr : run 186 17 (89178124300,89178124328) = (85574498685,85574498717) := by decide +kernel
  have h := run_sound 17 vBracket186
  change Bracket 203 (run 186 17 (89178124300,89178124328)) at h
  rwa [hr] at h

theorem vBracket204 : Bracket 204 (85574498685,85574498717) := by
  have hr : run 203 1 (85574498685,85574498717) = (85574498685,85574498717) := by decide +kernel
  have h := run_sound 1 vBracket203
  change Bracket 204 (run 203 1 (85574498685,85574498717)) at h
  rwa [hr] at h

theorem vBracket227 : Bracket 227 (84003156435,84003156468) := by
  have hr : run 204 23 (85574498685,85574498717) = (84003156435,84003156468) := by decide +kernel
  have h := run_sound 23 vBracket204
  change Bracket 227 (run 204 23 (85574498685,85574498717)) at h
  rwa [hr] at h

theorem vBracket228 : Bracket 228 (83263040519,83263040552) := by
  have hr : run 227 1 (84003156435,84003156468) = (83263040519,83263040552) := by decide +kernel
  have h := run_sound 1 vBracket227
  change Bracket 228 (run 227 1 (84003156435,84003156468)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96
