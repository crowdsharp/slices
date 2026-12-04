import Pass90SmallFirst
import Pass90SmallRows006
import Pass90SmallRows012
import Pass90SmallRows018
import Pass90SmallRows024
import Pass90SmallRows030
import Pass90SmallRows036
import Pass90SmallRows042
import Pass90SmallRows048
import Pass90SmallRows054
import Pass90SmallRows060
import Pass90SmallRows066
import Pass90SmallRows072
import Pass90SmallRows078
import Pass90SmallRows084
import Pass90SmallRows090
import Pass90SmallRows096
import Pass90SmallRows102
import Pass90SmallRows108
import Pass90SmallRows114
import Pass90SmallRows120
import Pass90SmallRows126
import Pass90SmallRows132
import Pass90SmallRows138
import Pass90SmallRows144
import Pass90SmallRows150
import Pass90SmallRows156
import Pass90SmallRows162
import Pass90SmallRows168
import Pass90SmallRows174
import Pass90SmallRows180
import Pass90SmallEnergy
import Pass90SmallBridge

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43 Certificate54 Certificate68
theorem small_interval_energy {l : ℝ} (hl : 1/2<l) (hu : l<143/100) : centeredEnergy l≤l+8986/10000 := by
  let i := ⌊200*l-100⌋₊
  have h0 : 0≤200*l-100 := by linarith
  have h1 : (i:ℝ)≤200*l-100 := Nat.floor_le h0
  have h2 : 200*l-100<(i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : i<186 := by exact_mod_cast (show (i:ℝ)<186 by linarith)
  apply energy_of_sharp_row hi (length_mem.mpr ⟨by linarith,by linarith⟩) (fun j hj => allNodes (by omega)) (fun k hk => allTiles hk) (allRows hi)
  apply of_decide_eq_true
  change sharpRow i=true
  by_cases h0 : i<6
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 0 6 ▸ Certificate90SmallPure.packedRows0) (by omega) (by omega))
  by_cases h6 : i<12
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 6 6 ▸ Certificate90SmallPure.packedRows6) (by omega) (by omega))
  by_cases h12 : i<18
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 12 6 ▸ Certificate90SmallPure.packedRows12) (by omega) (by omega))
  by_cases h18 : i<24
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 18 6 ▸ Certificate90SmallPure.packedRows18) (by omega) (by omega))
  by_cases h24 : i<30
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 24 6 ▸ Certificate90SmallPure.packedRows24) (by omega) (by omega))
  by_cases h30 : i<36
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 30 6 ▸ Certificate90SmallPure.packedRows30) (by omega) (by omega))
  by_cases h36 : i<42
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 36 6 ▸ Certificate90SmallPure.packedRows36) (by omega) (by omega))
  by_cases h42 : i<48
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 42 6 ▸ Certificate90SmallPure.packedRows42) (by omega) (by omega))
  by_cases h48 : i<54
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 48 6 ▸ Certificate90SmallPure.packedRows48) (by omega) (by omega))
  by_cases h54 : i<60
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 54 6 ▸ Certificate90SmallPure.packedRows54) (by omega) (by omega))
  by_cases h60 : i<66
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 60 6 ▸ Certificate90SmallPure.packedRows60) (by omega) (by omega))
  by_cases h66 : i<72
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 66 6 ▸ Certificate90SmallPure.packedRows66) (by omega) (by omega))
  by_cases h72 : i<78
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 72 6 ▸ Certificate90SmallPure.packedRows72) (by omega) (by omega))
  by_cases h78 : i<84
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 78 6 ▸ Certificate90SmallPure.packedRows78) (by omega) (by omega))
  by_cases h84 : i<90
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 84 6 ▸ Certificate90SmallPure.packedRows84) (by omega) (by omega))
  by_cases h90 : i<96
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 90 6 ▸ Certificate90SmallPure.packedRows90) (by omega) (by omega))
  by_cases h96 : i<102
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 96 6 ▸ Certificate90SmallPure.packedRows96) (by omega) (by omega))
  by_cases h102 : i<108
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 102 6 ▸ Certificate90SmallPure.packedRows102) (by omega) (by omega))
  by_cases h108 : i<114
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 108 6 ▸ Certificate90SmallPure.packedRows108) (by omega) (by omega))
  by_cases h114 : i<120
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 114 6 ▸ Certificate90SmallPure.packedRows114) (by omega) (by omega))
  by_cases h120 : i<126
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 120 6 ▸ Certificate90SmallPure.packedRows120) (by omega) (by omega))
  by_cases h126 : i<132
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 126 6 ▸ Certificate90SmallPure.packedRows126) (by omega) (by omega))
  by_cases h132 : i<138
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 132 6 ▸ Certificate90SmallPure.packedRows132) (by omega) (by omega))
  by_cases h138 : i<144
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 138 6 ▸ Certificate90SmallPure.packedRows138) (by omega) (by omega))
  by_cases h144 : i<150
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 144 6 ▸ Certificate90SmallPure.packedRows144) (by omega) (by omega))
  by_cases h150 : i<156
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 150 6 ▸ Certificate90SmallPure.packedRows150) (by omega) (by omega))
  by_cases h156 : i<162
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 156 6 ▸ Certificate90SmallPure.packedRows156) (by omega) (by omega))
  by_cases h162 : i<168
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 162 6 ▸ Certificate90SmallPure.packedRows162) (by omega) (by omega))
  by_cases h168 : i<174
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 168 6 ▸ Certificate90SmallPure.packedRows168) (by omega) (by omega))
  by_cases h174 : i<180
  · exact packed_row_sound hi (checks_sound (raw_checks_eq 174 6 ▸ Certificate90SmallPure.packedRows174) (by omega) (by omega))
  exact packed_row_sound hi (checks_sound (raw_checks_eq 180 6 ▸ Certificate90SmallPure.packedRows180) (by omega) (by omega))
end TwinBrunSieve.Certificate90Vaaler
