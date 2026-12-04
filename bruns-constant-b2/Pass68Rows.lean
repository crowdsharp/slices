import Pass68RowBlock000
import Pass68RowBlock006
import Pass68RowBlock012
import Pass68RowBlock018
import Pass68RowBlock024
import Pass68RowBlock030
import Pass68RowBlock036
import Pass68RowBlock042
import Pass68RowBlock048
import Pass68RowBlock054
import Pass68RowBlock060
import Pass68RowBlock066
import Pass68RowBlock072
import Pass68RowBlock078
import Pass68RowBlock084
import Pass68RowBlock090
import Pass68RowBlock096
import Pass68RowBlock102
import Pass68RowBlock108
import Pass68RowBlock114
import Pass68RowBlock120
import Pass68RowBlock126
import Pass68RowBlock132
import Pass68RowBlock138
import Pass68RowBlock144
import Pass68RowBlock150
import Pass68RowBlock156
import Pass68RowBlock162
import Pass68RowBlock168
import Pass68RowBlock174
import Pass68RowBlock180

namespace TwinBrunSieve.Certificate68
open RowBlocks

theorem allRows {j : ℕ} (hj : j < 186) : verifiedRow j = true := by
  by_cases h15 : j < 90
  · by_cases h7 : j < 42
    · by_cases h3 : j < 18
      · by_cases h1 : j < 6
        · exact checks_sound block0 (by omega) (by omega)
        · by_cases h2 : j < 12
          · exact checks_sound block6 (by omega) (by omega)
          · exact checks_sound block12 (by omega) (by omega)
      · by_cases h5 : j < 30
        · by_cases h4 : j < 24
          · exact checks_sound block18 (by omega) (by omega)
          · exact checks_sound block24 (by omega) (by omega)
        · by_cases h6 : j < 36
          · exact checks_sound block30 (by omega) (by omega)
          · exact checks_sound block36 (by omega) (by omega)
    · by_cases h11 : j < 66
      · by_cases h9 : j < 54
        · by_cases h8 : j < 48
          · exact checks_sound block42 (by omega) (by omega)
          · exact checks_sound block48 (by omega) (by omega)
        · by_cases h10 : j < 60
          · exact checks_sound block54 (by omega) (by omega)
          · exact checks_sound block60 (by omega) (by omega)
      · by_cases h13 : j < 78
        · by_cases h12 : j < 72
          · exact checks_sound block66 (by omega) (by omega)
          · exact checks_sound block72 (by omega) (by omega)
        · by_cases h14 : j < 84
          · exact checks_sound block78 (by omega) (by omega)
          · exact checks_sound block84 (by omega) (by omega)
  · by_cases h23 : j < 138
    · by_cases h19 : j < 114
      · by_cases h17 : j < 102
        · by_cases h16 : j < 96
          · exact checks_sound block90 (by omega) (by omega)
          · exact checks_sound block96 (by omega) (by omega)
        · by_cases h18 : j < 108
          · exact checks_sound block102 (by omega) (by omega)
          · exact checks_sound block108 (by omega) (by omega)
      · by_cases h21 : j < 126
        · by_cases h20 : j < 120
          · exact checks_sound block114 (by omega) (by omega)
          · exact checks_sound block120 (by omega) (by omega)
        · by_cases h22 : j < 132
          · exact checks_sound block126 (by omega) (by omega)
          · exact checks_sound block132 (by omega) (by omega)
    · by_cases h27 : j < 162
      · by_cases h25 : j < 150
        · by_cases h24 : j < 144
          · exact checks_sound block138 (by omega) (by omega)
          · exact checks_sound block144 (by omega) (by omega)
        · by_cases h26 : j < 156
          · exact checks_sound block150 (by omega) (by omega)
          · exact checks_sound block156 (by omega) (by omega)
      · by_cases h29 : j < 174
        · by_cases h28 : j < 168
          · exact checks_sound block162 (by omega) (by omega)
          · exact checks_sound block168 (by omega) (by omega)
        · by_cases h30 : j < 180
          · exact checks_sound block174 (by omega) (by omega)
          · exact checks_sound block180 (by omega) (by omega)

end TwinBrunSieve.Certificate68
