import H335.Sieve13


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_7_42 : Upper (oddPrimorial 7) 42 20 :=
  upper_step 6 17 42 20 0
    (by decide) prime_6 upper_6_42 lower_6_2

theorem upper_8_42 : Upper (oddPrimorial 8) 42 20 :=
  upper_step 7 19 42 20 0
    (by decide) prime_7 upper_7_42 lower_7_2

theorem upper_9_42 : Upper (oddPrimorial 9) 42 20 :=
  upper_step 8 23 42 20 0
    (by decide) prime_8 upper_8_42 lower_8_1

theorem upper_10_42 : Upper (oddPrimorial 10) 42 20 :=
  upper_step 9 29 42 20 0
    (by decide) prime_9 upper_9_42 lower_9_1

theorem upper_11_42 : Upper (oddPrimorial 11) 42 20 :=
  upper_step 10 31 42 20 0
    (by decide) prime_10 upper_10_42 lower_10_1

theorem upper_12_42 : Upper (oddPrimorial 12) 42 20 :=
  upper_step 11 37 42 20 0
    (by decide) prime_11 upper_11_42 lower_11_1

theorem upper_13_42 : Upper (oddPrimorial 13) 42 20 :=
  upper_step 12 41 42 20 0
    (by decide) prime_12 upper_12_42 lower_12_1

theorem upper_182_42 : Upper (oddPrimorial 182) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 182 by decide)) upper_13_42

theorem lower_183_45831 : Lower (oddPrimorial 183) 45831 2293 :=
  lower_step 182 1093 45831 2313 20
    (by decide) prime_182 lower_182_45831 upper_182_42

theorem upper_183_42 : Upper (oddPrimorial 183) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 183 by decide)) upper_13_42

theorem lower_184_45831 : Lower (oddPrimorial 184) 45831 2273 :=
  lower_step 183 1097 45831 2293 20
    (by decide) prime_183 lower_183_45831 upper_183_42

theorem upper_184_42 : Upper (oddPrimorial 184) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 184 by decide)) upper_13_42

theorem lower_185_45831 : Lower (oddPrimorial 185) 45831 2253 :=
  lower_step 184 1103 45831 2273 20
    (by decide) prime_184 lower_184_45831 upper_184_42

theorem upper_185_42 : Upper (oddPrimorial 185) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 185 by decide)) upper_13_42

theorem lower_186_45831 : Lower (oddPrimorial 186) 45831 2233 :=
  lower_step 185 1109 45831 2253 20
    (by decide) prime_185 lower_185_45831 upper_185_42

theorem upper_186_42 : Upper (oddPrimorial 186) 42 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 186 by decide)) upper_13_42

theorem lower_187_45831 : Lower (oddPrimorial 187) 45831 2213 :=
  lower_step 186 1117 45831 2233 20
    (by decide) prime_186 lower_186_45831 upper_186_42

theorem upper_6_41 : Upper (oddPrimorial 6) 41 20 :=
  upper_base 41 20 wheel_upper_41

theorem upper_7_41 : Upper (oddPrimorial 7) 41 20 :=
  upper_step 6 17 41 20 0
    (by decide) prime_6 upper_6_41 lower_6_2

theorem upper_8_41 : Upper (oddPrimorial 8) 41 20 :=
  upper_step 7 19 41 20 0
    (by decide) prime_7 upper_7_41 lower_7_2

theorem upper_9_41 : Upper (oddPrimorial 9) 41 20 :=
  upper_step 8 23 41 20 0
    (by decide) prime_8 upper_8_41 lower_8_1

theorem upper_10_41 : Upper (oddPrimorial 10) 41 20 :=
  upper_step 9 29 41 20 0
    (by decide) prime_9 upper_9_41 lower_9_1

theorem upper_11_41 : Upper (oddPrimorial 11) 41 20 :=
  upper_step 10 31 41 20 0
    (by decide) prime_10 upper_10_41 lower_10_1

theorem upper_12_41 : Upper (oddPrimorial 12) 41 20 :=
  upper_step 11 37 41 20 0
    (by decide) prime_11 upper_11_41 lower_11_1

theorem upper_13_41 : Upper (oddPrimorial 13) 41 20 :=
  upper_step 12 41 41 20 0
    (by decide) prime_12 upper_12_41 lower_12_1

theorem upper_187_41 : Upper (oddPrimorial 187) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 187 by decide)) upper_13_41

theorem lower_188_45831 : Lower (oddPrimorial 188) 45831 2193 :=
  lower_step 187 1123 45831 2213 20
    (by decide) prime_187 lower_187_45831 upper_187_41

theorem upper_188_41 : Upper (oddPrimorial 188) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 188 by decide)) upper_13_41

theorem lower_189_45831 : Lower (oddPrimorial 189) 45831 2173 :=
  lower_step 188 1129 45831 2193 20
    (by decide) prime_188 lower_188_45831 upper_188_41

theorem upper_6_40 : Upper (oddPrimorial 6) 40 19 :=
  upper_base 40 19 wheel_upper_40

theorem upper_7_40 : Upper (oddPrimorial 7) 40 19 :=
  upper_step 6 17 40 19 0
    (by decide) prime_6 upper_6_40 lower_6_2

theorem upper_8_40 : Upper (oddPrimorial 8) 40 19 :=
  upper_step 7 19 40 19 0
    (by decide) prime_7 upper_7_40 lower_7_2

theorem upper_9_40 : Upper (oddPrimorial 9) 40 19 :=
  upper_step 8 23 40 19 0
    (by decide) prime_8 upper_8_40 lower_8_1

theorem upper_10_40 : Upper (oddPrimorial 10) 40 19 :=
  upper_step 9 29 40 19 0
    (by decide) prime_9 upper_9_40 lower_9_1

theorem upper_11_40 : Upper (oddPrimorial 11) 40 19 :=
  upper_step 10 31 40 19 0
    (by decide) prime_10 upper_10_40 lower_10_1

theorem upper_12_40 : Upper (oddPrimorial 12) 40 19 :=
  upper_step 11 37 40 19 0
    (by decide) prime_11 upper_11_40 lower_11_1

theorem upper_189_40 : Upper (oddPrimorial 189) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 189 by decide)) upper_12_40

theorem lower_190_45831 : Lower (oddPrimorial 190) 45831 2154 :=
  lower_step 189 1151 45831 2173 19
    (by decide) prime_189 lower_189_45831 upper_189_40

theorem upper_190_40 : Upper (oddPrimorial 190) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 190 by decide)) upper_12_40

theorem lower_191_45831 : Lower (oddPrimorial 191) 45831 2135 :=
  lower_step 190 1153 45831 2154 19
    (by decide) prime_190 lower_190_45831 upper_190_40

theorem upper_191_40 : Upper (oddPrimorial 191) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 191 by decide)) upper_12_40

theorem lower_192_45831 : Lower (oddPrimorial 192) 45831 2116 :=
  lower_step 191 1163 45831 2135 19
    (by decide) prime_191 lower_191_45831 upper_191_40

theorem upper_192_40 : Upper (oddPrimorial 192) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 192 by decide)) upper_12_40

theorem lower_193_45831 : Lower (oddPrimorial 193) 45831 2097 :=
  lower_step 192 1171 45831 2116 19
    (by decide) prime_192 lower_192_45831 upper_192_40

theorem upper_6_39 : Upper (oddPrimorial 6) 39 19 :=
  upper_base 39 19 wheel_upper_39

theorem upper_7_39 : Upper (oddPrimorial 7) 39 19 :=
  upper_step 6 17 39 19 0
    (by decide) prime_6 upper_6_39 lower_6_2

theorem upper_8_39 : Upper (oddPrimorial 8) 39 19 :=
  upper_step 7 19 39 19 0
    (by decide) prime_7 upper_7_39 lower_7_2

theorem upper_9_39 : Upper (oddPrimorial 9) 39 19 :=
  upper_step 8 23 39 19 0
    (by decide) prime_8 upper_8_39 lower_8_1

theorem upper_10_39 : Upper (oddPrimorial 10) 39 19 :=
  upper_step 9 29 39 19 0
    (by decide) prime_9 upper_9_39 lower_9_1

theorem upper_11_39 : Upper (oddPrimorial 11) 39 19 :=
  upper_step 10 31 39 19 0
    (by decide) prime_10 upper_10_39 lower_10_1

theorem upper_12_39 : Upper (oddPrimorial 12) 39 19 :=
  upper_step 11 37 39 19 0
    (by decide) prime_11 upper_11_39 lower_11_1

theorem upper_193_39 : Upper (oddPrimorial 193) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 193 by decide)) upper_12_39

theorem lower_194_45831 : Lower (oddPrimorial 194) 45831 2078 :=
  lower_step 193 1181 45831 2097 19
    (by decide) prime_193 lower_193_45831 upper_193_39

theorem upper_194_39 : Upper (oddPrimorial 194) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 194 by decide)) upper_12_39

theorem lower_195_45831 : Lower (oddPrimorial 195) 45831 2059 :=
  lower_step 194 1187 45831 2078 19
    (by decide) prime_194 lower_194_45831 upper_194_39

theorem upper_195_39 : Upper (oddPrimorial 195) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 195 by decide)) upper_12_39

theorem lower_196_45831 : Lower (oddPrimorial 196) 45831 2040 :=
  lower_step 195 1193 45831 2059 19
    (by decide) prime_195 lower_195_45831 upper_195_39

theorem upper_196_39 : Upper (oddPrimorial 196) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 196 by decide)) upper_12_39

theorem lower_197_45831 : Lower (oddPrimorial 197) 45831 2021 :=
  lower_step 196 1201 45831 2040 19
    (by decide) prime_196 lower_196_45831 upper_196_39

theorem upper_6_38 : Upper (oddPrimorial 6) 38 18 :=
  upper_base 38 18 wheel_upper_38

theorem upper_7_38 : Upper (oddPrimorial 7) 38 18 :=
  upper_step 6 17 38 18 0
    (by decide) prime_6 upper_6_38 lower_6_2

theorem upper_8_38 : Upper (oddPrimorial 8) 38 18 :=
  upper_step 7 19 38 18 0
    (by decide) prime_7 upper_7_38 lower_7_2

theorem upper_9_38 : Upper (oddPrimorial 9) 38 18 :=
  upper_step 8 23 38 18 0
    (by decide) prime_8 upper_8_38 lower_8_1

theorem upper_10_38 : Upper (oddPrimorial 10) 38 18 :=
  upper_step 9 29 38 18 0
    (by decide) prime_9 upper_9_38 lower_9_1

theorem upper_11_38 : Upper (oddPrimorial 11) 38 18 :=
  upper_step 10 31 38 18 0
    (by decide) prime_10 upper_10_38 lower_10_1

theorem upper_12_38 : Upper (oddPrimorial 12) 38 18 :=
  upper_step 11 37 38 18 0
    (by decide) prime_11 upper_11_38 lower_11_1

theorem upper_197_38 : Upper (oddPrimorial 197) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 197 by decide)) upper_12_38

theorem lower_198_45831 : Lower (oddPrimorial 198) 45831 2003 :=
  lower_step 197 1213 45831 2021 18
    (by decide) prime_197 lower_197_45831 upper_197_38

theorem upper_198_38 : Upper (oddPrimorial 198) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 198 by decide)) upper_12_38

theorem lower_199_45831 : Lower (oddPrimorial 199) 45831 1985 :=
  lower_step 198 1217 45831 2003 18
    (by decide) prime_198 lower_198_45831 upper_198_38

theorem upper_199_38 : Upper (oddPrimorial 199) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 199 by decide)) upper_12_38

theorem lower_200_45831 : Lower (oddPrimorial 200) 45831 1967 :=
  lower_step 199 1223 45831 1985 18
    (by decide) prime_199 lower_199_45831 upper_199_38

theorem upper_200_38 : Upper (oddPrimorial 200) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 200 by decide)) upper_12_38

theorem lower_201_45831 : Lower (oddPrimorial 201) 45831 1949 :=
  lower_step 200 1229 45831 1967 18
    (by decide) prime_200 lower_200_45831 upper_200_38

theorem upper_201_38 : Upper (oddPrimorial 201) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 201 by decide)) upper_12_38

theorem lower_202_45831 : Lower (oddPrimorial 202) 45831 1931 :=
  lower_step 201 1231 45831 1949 18
    (by decide) prime_201 lower_201_45831 upper_201_38

theorem upper_202_38 : Upper (oddPrimorial 202) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 202 by decide)) upper_12_38

theorem lower_203_45831 : Lower (oddPrimorial 203) 45831 1913 :=
  lower_step 202 1237 45831 1931 18
    (by decide) prime_202 lower_202_45831 upper_202_38

theorem upper_6_37 : Upper (oddPrimorial 6) 37 18 :=
  upper_base 37 18 wheel_upper_37

theorem upper_7_37 : Upper (oddPrimorial 7) 37 18 :=
  upper_step 6 17 37 18 0
    (by decide) prime_6 upper_6_37 lower_6_2

theorem lower_7_1 : Lower (oddPrimorial 7) 1 0 :=
  lower_trivial _ _

theorem upper_8_37 : Upper (oddPrimorial 8) 37 18 :=
  upper_step 7 19 37 18 0
    (by decide) prime_7 upper_7_37 lower_7_1

theorem upper_9_37 : Upper (oddPrimorial 9) 37 18 :=
  upper_step 8 23 37 18 0
    (by decide) prime_8 upper_8_37 lower_8_1

theorem upper_10_37 : Upper (oddPrimorial 10) 37 18 :=
  upper_step 9 29 37 18 0
    (by decide) prime_9 upper_9_37 lower_9_1

theorem upper_11_37 : Upper (oddPrimorial 11) 37 18 :=
  upper_step 10 31 37 18 0
    (by decide) prime_10 upper_10_37 lower_10_1

theorem upper_12_37 : Upper (oddPrimorial 12) 37 18 :=
  upper_step 11 37 37 18 0
    (by decide) prime_11 upper_11_37 lower_11_1

theorem upper_203_37 : Upper (oddPrimorial 203) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 203 by decide)) upper_12_37

theorem lower_204_45831 : Lower (oddPrimorial 204) 45831 1895 :=
  lower_step 203 1249 45831 1913 18
    (by decide) prime_203 lower_203_45831 upper_203_37

theorem upper_204_37 : Upper (oddPrimorial 204) 37 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 204 by decide)) upper_12_37

theorem lower_205_45831 : Lower (oddPrimorial 205) 45831 1877 :=
  lower_step 204 1259 45831 1895 18
    (by decide) prime_204 lower_204_45831 upper_204_37

theorem upper_6_36 : Upper (oddPrimorial 6) 36 18 :=
  upper_base 36 18 wheel_upper_36

theorem upper_7_36 : Upper (oddPrimorial 7) 36 18 :=
  upper_step 6 17 36 18 0
    (by decide) prime_6 upper_6_36 lower_6_2

theorem upper_8_36 : Upper (oddPrimorial 8) 36 18 :=
  upper_step 7 19 36 18 0
    (by decide) prime_7 upper_7_36 lower_7_1

theorem upper_9_36 : Upper (oddPrimorial 9) 36 18 :=
  upper_step 8 23 36 18 0
    (by decide) prime_8 upper_8_36 lower_8_1

theorem upper_10_36 : Upper (oddPrimorial 10) 36 18 :=
  upper_step 9 29 36 18 0
    (by decide) prime_9 upper_9_36 lower_9_1

theorem upper_11_36 : Upper (oddPrimorial 11) 36 18 :=
  upper_step 10 31 36 18 0
    (by decide) prime_10 upper_10_36 lower_10_1

theorem upper_205_36 : Upper (oddPrimorial 205) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 205 by decide)) upper_11_36

theorem lower_206_45831 : Lower (oddPrimorial 206) 45831 1859 :=
  lower_step 205 1277 45831 1877 18
    (by decide) prime_205 lower_205_45831 upper_205_36

theorem upper_206_36 : Upper (oddPrimorial 206) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 206 by decide)) upper_11_36

theorem lower_207_45831 : Lower (oddPrimorial 207) 45831 1841 :=
  lower_step 206 1279 45831 1859 18
    (by decide) prime_206 lower_206_45831 upper_206_36

theorem upper_207_36 : Upper (oddPrimorial 207) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 207 by decide)) upper_11_36

theorem lower_208_45831 : Lower (oddPrimorial 208) 45831 1823 :=
  lower_step 207 1283 45831 1841 18
    (by decide) prime_207 lower_207_45831 upper_207_36

theorem upper_208_36 : Upper (oddPrimorial 208) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 208 by decide)) upper_11_36

theorem lower_209_45831 : Lower (oddPrimorial 209) 45831 1805 :=
  lower_step 208 1289 45831 1823 18
    (by decide) prime_208 lower_208_45831 upper_208_36

theorem upper_209_36 : Upper (oddPrimorial 209) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 209 by decide)) upper_11_36

theorem lower_210_45831 : Lower (oddPrimorial 210) 45831 1787 :=
  lower_step 209 1291 45831 1805 18
    (by decide) prime_209 lower_209_45831 upper_209_36

theorem upper_210_36 : Upper (oddPrimorial 210) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 210 by decide)) upper_11_36

theorem lower_211_45831 : Lower (oddPrimorial 211) 45831 1769 :=
  lower_step 210 1297 45831 1787 18
    (by decide) prime_210 lower_210_45831 upper_210_36

theorem upper_211_36 : Upper (oddPrimorial 211) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 211 by decide)) upper_11_36

theorem lower_212_45831 : Lower (oddPrimorial 212) 45831 1751 :=
  lower_step 211 1301 45831 1769 18
    (by decide) prime_211 lower_211_45831 upper_211_36

theorem upper_212_36 : Upper (oddPrimorial 212) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 212 by decide)) upper_11_36

theorem lower_213_45831 : Lower (oddPrimorial 213) 45831 1733 :=
  lower_step 212 1303 45831 1751 18
    (by decide) prime_212 lower_212_45831 upper_212_36

theorem upper_213_36 : Upper (oddPrimorial 213) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 213 by decide)) upper_11_36

theorem lower_214_45831 : Lower (oddPrimorial 214) 45831 1715 :=
  lower_step 213 1307 45831 1733 18
    (by decide) prime_213 lower_213_45831 upper_213_36

theorem upper_6_35 : Upper (oddPrimorial 6) 35 17 :=
  upper_base 35 17 wheel_upper_35

theorem upper_7_35 : Upper (oddPrimorial 7) 35 17 :=
  upper_step 6 17 35 17 0
    (by decide) prime_6 upper_6_35 lower_6_2

theorem upper_8_35 : Upper (oddPrimorial 8) 35 17 :=
  upper_step 7 19 35 17 0
    (by decide) prime_7 upper_7_35 lower_7_1

theorem upper_9_35 : Upper (oddPrimorial 9) 35 17 :=
  upper_step 8 23 35 17 0
    (by decide) prime_8 upper_8_35 lower_8_1

theorem upper_10_35 : Upper (oddPrimorial 10) 35 17 :=
  upper_step 9 29 35 17 0
    (by decide) prime_9 upper_9_35 lower_9_1

theorem upper_11_35 : Upper (oddPrimorial 11) 35 17 :=
  upper_step 10 31 35 17 0
    (by decide) prime_10 upper_10_35 lower_10_1

theorem upper_214_35 : Upper (oddPrimorial 214) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 214 by decide)) upper_11_35

theorem lower_215_45831 : Lower (oddPrimorial 215) 45831 1698 :=
  lower_step 214 1319 45831 1715 17
    (by decide) prime_214 lower_214_45831 upper_214_35

theorem upper_215_35 : Upper (oddPrimorial 215) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 215 by decide)) upper_11_35

theorem lower_216_45831 : Lower (oddPrimorial 216) 45831 1681 :=
  lower_step 215 1321 45831 1698 17
    (by decide) prime_215 lower_215_45831 upper_215_35

theorem upper_216_35 : Upper (oddPrimorial 216) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 216 by decide)) upper_11_35

theorem lower_217_45831 : Lower (oddPrimorial 217) 45831 1664 :=
  lower_step 216 1327 45831 1681 17
    (by decide) prime_216 lower_216_45831 upper_216_35

theorem upper_6_34 : Upper (oddPrimorial 6) 34 17 :=
  upper_base 34 17 wheel_upper_34

theorem upper_7_34 : Upper (oddPrimorial 7) 34 17 :=
  upper_step 6 17 34 17 0
    (by decide) prime_6 upper_6_34 lower_6_2

theorem upper_8_34 : Upper (oddPrimorial 8) 34 17 :=
  upper_step 7 19 34 17 0
    (by decide) prime_7 upper_7_34 lower_7_1

theorem upper_9_34 : Upper (oddPrimorial 9) 34 17 :=
  upper_step 8 23 34 17 0
    (by decide) prime_8 upper_8_34 lower_8_1

theorem upper_10_34 : Upper (oddPrimorial 10) 34 17 :=
  upper_step 9 29 34 17 0
    (by decide) prime_9 upper_9_34 lower_9_1

theorem upper_11_34 : Upper (oddPrimorial 11) 34 17 :=
  upper_step 10 31 34 17 0
    (by decide) prime_10 upper_10_34 lower_10_1

theorem upper_217_34 : Upper (oddPrimorial 217) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 217 by decide)) upper_11_34

theorem lower_218_45831 : Lower (oddPrimorial 218) 45831 1647 :=
  lower_step 217 1361 45831 1664 17
    (by decide) prime_217 lower_217_45831 upper_217_34

theorem upper_218_34 : Upper (oddPrimorial 218) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 218 by decide)) upper_11_34

theorem lower_219_45831 : Lower (oddPrimorial 219) 45831 1630 :=
  lower_step 218 1367 45831 1647 17
    (by decide) prime_218 lower_218_45831 upper_218_34

theorem upper_219_34 : Upper (oddPrimorial 219) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 219 by decide)) upper_11_34

theorem lower_220_45831 : Lower (oddPrimorial 220) 45831 1613 :=
  lower_step 219 1373 45831 1630 17
    (by decide) prime_219 lower_219_45831 upper_219_34

theorem upper_220_34 : Upper (oddPrimorial 220) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 220 by decide)) upper_11_34

theorem lower_221_45831 : Lower (oddPrimorial 221) 45831 1596 :=
  lower_step 220 1381 45831 1613 17
    (by decide) prime_220 lower_220_45831 upper_220_34

theorem upper_6_33 : Upper (oddPrimorial 6) 33 16 :=
  upper_base 33 16 wheel_upper_33

theorem lower_6_1 : Lower (oddPrimorial 6) 1 0 :=
  lower_trivial _ _

theorem upper_7_33 : Upper (oddPrimorial 7) 33 16 :=
  upper_step 6 17 33 16 0
    (by decide) prime_6 upper_6_33 lower_6_1

theorem upper_8_33 : Upper (oddPrimorial 8) 33 16 :=
  upper_step 7 19 33 16 0
    (by decide) prime_7 upper_7_33 lower_7_1

theorem upper_9_33 : Upper (oddPrimorial 9) 33 16 :=
  upper_step 8 23 33 16 0
    (by decide) prime_8 upper_8_33 lower_8_1

theorem upper_10_33 : Upper (oddPrimorial 10) 33 16 :=
  upper_step 9 29 33 16 0
    (by decide) prime_9 upper_9_33 lower_9_1

theorem upper_11_33 : Upper (oddPrimorial 11) 33 16 :=
  upper_step 10 31 33 16 0
    (by decide) prime_10 upper_10_33 lower_10_1

theorem upper_221_33 : Upper (oddPrimorial 221) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 221 by decide)) upper_11_33

theorem lower_222_45831 : Lower (oddPrimorial 222) 45831 1580 :=
  lower_step 221 1399 45831 1596 16
    (by decide) prime_221 lower_221_45831 upper_221_33

theorem upper_222_33 : Upper (oddPrimorial 222) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 222 by decide)) upper_11_33

theorem lower_223_45831 : Lower (oddPrimorial 223) 45831 1564 :=
  lower_step 222 1409 45831 1580 16
    (by decide) prime_222 lower_222_45831 upper_222_33

theorem upper_223_33 : Upper (oddPrimorial 223) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 223 by decide)) upper_11_33

theorem lower_224_45831 : Lower (oddPrimorial 224) 45831 1548 :=
  lower_step 223 1423 45831 1564 16
    (by decide) prime_223 lower_223_45831 upper_223_33

theorem upper_224_33 : Upper (oddPrimorial 224) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 224 by decide)) upper_11_33

theorem lower_225_45831 : Lower (oddPrimorial 225) 45831 1532 :=
  lower_step 224 1427 45831 1548 16
    (by decide) prime_224 lower_224_45831 upper_224_33

theorem upper_225_33 : Upper (oddPrimorial 225) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 225 by decide)) upper_11_33

theorem lower_226_45831 : Lower (oddPrimorial 226) 45831 1516 :=
  lower_step 225 1429 45831 1532 16
    (by decide) prime_225 lower_225_45831 upper_225_33

theorem upper_6_32 : Upper (oddPrimorial 6) 32 16 :=
  upper_base 32 16 wheel_upper_32

theorem upper_7_32 : Upper (oddPrimorial 7) 32 16 :=
  upper_step 6 17 32 16 0
    (by decide) prime_6 upper_6_32 lower_6_1

theorem upper_8_32 : Upper (oddPrimorial 8) 32 16 :=
  upper_step 7 19 32 16 0
    (by decide) prime_7 upper_7_32 lower_7_1

theorem upper_9_32 : Upper (oddPrimorial 9) 32 16 :=
  upper_step 8 23 32 16 0
    (by decide) prime_8 upper_8_32 lower_8_1

theorem upper_10_32 : Upper (oddPrimorial 10) 32 16 :=
  upper_step 9 29 32 16 0
    (by decide) prime_9 upper_9_32 lower_9_1

theorem upper_11_32 : Upper (oddPrimorial 11) 32 16 :=
  upper_step 10 31 32 16 0
    (by decide) prime_10 upper_10_32 lower_10_1

theorem upper_226_32 : Upper (oddPrimorial 226) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 226 by decide)) upper_11_32

theorem lower_227_45831 : Lower (oddPrimorial 227) 45831 1500 :=
  lower_step 226 1433 45831 1516 16
    (by decide) prime_226 lower_226_45831 upper_226_32

theorem upper_227_32 : Upper (oddPrimorial 227) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 227 by decide)) upper_11_32

theorem lower_228_45831 : Lower (oddPrimorial 228) 45831 1484 :=
  lower_step 227 1439 45831 1500 16
    (by decide) prime_227 lower_227_45831 upper_227_32

theorem upper_228_32 : Upper (oddPrimorial 228) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 228 by decide)) upper_11_32

theorem lower_229_45831 : Lower (oddPrimorial 229) 45831 1468 :=
  lower_step 228 1447 45831 1484 16
    (by decide) prime_228 lower_228_45831 upper_228_32

theorem upper_229_32 : Upper (oddPrimorial 229) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 229 by decide)) upper_11_32

theorem lower_230_45831 : Lower (oddPrimorial 230) 45831 1452 :=
  lower_step 229 1451 45831 1468 16
    (by decide) prime_229 lower_229_45831 upper_229_32

theorem upper_230_32 : Upper (oddPrimorial 230) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 230 by decide)) upper_11_32

theorem lower_231_45831 : Lower (oddPrimorial 231) 45831 1436 :=
  lower_step 230 1453 45831 1452 16
    (by decide) prime_230 lower_230_45831 upper_230_32

theorem upper_231_32 : Upper (oddPrimorial 231) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 231 by decide)) upper_11_32

theorem lower_232_45831 : Lower (oddPrimorial 232) 45831 1420 :=
  lower_step 231 1459 45831 1436 16
    (by decide) prime_231 lower_231_45831 upper_231_32

theorem upper_232_32 : Upper (oddPrimorial 232) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 232 by decide)) upper_11_32

theorem lower_233_45831 : Lower (oddPrimorial 233) 45831 1404 :=
  lower_step 232 1471 45831 1420 16
    (by decide) prime_232 lower_232_45831 upper_232_32

theorem upper_6_31 : Upper (oddPrimorial 6) 31 16 :=
  upper_base 31 16 wheel_upper_31

theorem upper_7_31 : Upper (oddPrimorial 7) 31 16 :=
  upper_step 6 17 31 16 0
    (by decide) prime_6 upper_6_31 lower_6_1

theorem upper_8_31 : Upper (oddPrimorial 8) 31 16 :=
  upper_step 7 19 31 16 0
    (by decide) prime_7 upper_7_31 lower_7_1

theorem upper_9_31 : Upper (oddPrimorial 9) 31 16 :=
  upper_step 8 23 31 16 0
    (by decide) prime_8 upper_8_31 lower_8_1

theorem upper_10_31 : Upper (oddPrimorial 10) 31 16 :=
  upper_step 9 29 31 16 0
    (by decide) prime_9 upper_9_31 lower_9_1

theorem upper_11_31 : Upper (oddPrimorial 11) 31 16 :=
  upper_step 10 31 31 16 0
    (by decide) prime_10 upper_10_31 lower_10_1

theorem upper_233_31 : Upper (oddPrimorial 233) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 233 by decide)) upper_11_31

theorem lower_234_45831 : Lower (oddPrimorial 234) 45831 1388 :=
  lower_step 233 1481 45831 1404 16
    (by decide) prime_233 lower_233_45831 upper_233_31

theorem upper_234_31 : Upper (oddPrimorial 234) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 234 by decide)) upper_11_31

theorem lower_235_45831 : Lower (oddPrimorial 235) 45831 1372 :=
  lower_step 234 1483 45831 1388 16
    (by decide) prime_234 lower_234_45831 upper_234_31

theorem upper_235_31 : Upper (oddPrimorial 235) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 235 by decide)) upper_11_31

theorem lower_236_45831 : Lower (oddPrimorial 236) 45831 1356 :=
  lower_step 235 1487 45831 1372 16
    (by decide) prime_235 lower_235_45831 upper_235_31

theorem upper_236_31 : Upper (oddPrimorial 236) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 236 by decide)) upper_11_31

theorem lower_237_45831 : Lower (oddPrimorial 237) 45831 1340 :=
  lower_step 236 1489 45831 1356 16
    (by decide) prime_236 lower_236_45831 upper_236_31

theorem upper_237_31 : Upper (oddPrimorial 237) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 237 by decide)) upper_11_31

theorem lower_238_45831 : Lower (oddPrimorial 238) 45831 1324 :=
  lower_step 237 1493 45831 1340 16
    (by decide) prime_237 lower_237_45831 upper_237_31

theorem upper_238_31 : Upper (oddPrimorial 238) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 238 by decide)) upper_11_31

theorem lower_239_45831 : Lower (oddPrimorial 239) 45831 1308 :=
  lower_step 238 1499 45831 1324 16
    (by decide) prime_238 lower_238_45831 upper_238_31

theorem upper_239_31 : Upper (oddPrimorial 239) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 239 by decide)) upper_11_31

theorem lower_240_45831 : Lower (oddPrimorial 240) 45831 1292 :=
  lower_step 239 1511 45831 1308 16
    (by decide) prime_239 lower_239_45831 upper_239_31

theorem upper_240_31 : Upper (oddPrimorial 240) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 240 by decide)) upper_11_31

theorem lower_241_45831 : Lower (oddPrimorial 241) 45831 1276 :=
  lower_step 240 1523 45831 1292 16
    (by decide) prime_240 lower_240_45831 upper_240_31

theorem upper_6_30 : Upper (oddPrimorial 6) 30 15 :=
  upper_base 30 15 wheel_upper_30

theorem upper_7_30 : Upper (oddPrimorial 7) 30 15 :=
  upper_step 6 17 30 15 0
    (by decide) prime_6 upper_6_30 lower_6_1

theorem upper_8_30 : Upper (oddPrimorial 8) 30 15 :=
  upper_step 7 19 30 15 0
    (by decide) prime_7 upper_7_30 lower_7_1

theorem upper_9_30 : Upper (oddPrimorial 9) 30 15 :=
  upper_step 8 23 30 15 0
    (by decide) prime_8 upper_8_30 lower_8_1

theorem upper_10_30 : Upper (oddPrimorial 10) 30 15 :=
  upper_step 9 29 30 15 0
    (by decide) prime_9 upper_9_30 lower_9_1

theorem upper_241_30 : Upper (oddPrimorial 241) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 241 by decide)) upper_10_30

theorem lower_242_45831 : Lower (oddPrimorial 242) 45831 1261 :=
  lower_step 241 1531 45831 1276 15
    (by decide) prime_241 lower_241_45831 upper_241_30

theorem upper_242_30 : Upper (oddPrimorial 242) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 242 by decide)) upper_10_30

theorem lower_243_45831 : Lower (oddPrimorial 243) 45831 1246 :=
  lower_step 242 1543 45831 1261 15
    (by decide) prime_242 lower_242_45831 upper_242_30

theorem upper_243_30 : Upper (oddPrimorial 243) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 243 by decide)) upper_10_30

theorem lower_244_45831 : Lower (oddPrimorial 244) 45831 1231 :=
  lower_step 243 1549 45831 1246 15
    (by decide) prime_243 lower_243_45831 upper_243_30

theorem upper_244_30 : Upper (oddPrimorial 244) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 244 by decide)) upper_10_30

theorem lower_245_45831 : Lower (oddPrimorial 245) 45831 1216 :=
  lower_step 244 1553 45831 1231 15
    (by decide) prime_244 lower_244_45831 upper_244_30

theorem upper_245_30 : Upper (oddPrimorial 245) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 245 by decide)) upper_10_30

theorem lower_246_45831 : Lower (oddPrimorial 246) 45831 1201 :=
  lower_step 245 1559 45831 1216 15
    (by decide) prime_245 lower_245_45831 upper_245_30

theorem upper_246_30 : Upper (oddPrimorial 246) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 246 by decide)) upper_10_30

theorem lower_247_45831 : Lower (oddPrimorial 247) 45831 1186 :=
  lower_step 246 1567 45831 1201 15
    (by decide) prime_246 lower_246_45831 upper_246_30

theorem upper_247_30 : Upper (oddPrimorial 247) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 247 by decide)) upper_10_30

theorem lower_248_45831 : Lower (oddPrimorial 248) 45831 1171 :=
  lower_step 247 1571 45831 1186 15
    (by decide) prime_247 lower_247_45831 upper_247_30

theorem upper_248_30 : Upper (oddPrimorial 248) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 248 by decide)) upper_10_30

theorem lower_249_45831 : Lower (oddPrimorial 249) 45831 1156 :=
  lower_step 248 1579 45831 1171 15
    (by decide) prime_248 lower_248_45831 upper_248_30

theorem upper_6_29 : Upper (oddPrimorial 6) 29 15 :=
  upper_base 29 15 wheel_upper_29

theorem upper_7_29 : Upper (oddPrimorial 7) 29 15 :=
  upper_step 6 17 29 15 0
    (by decide) prime_6 upper_6_29 lower_6_1

theorem upper_8_29 : Upper (oddPrimorial 8) 29 15 :=
  upper_step 7 19 29 15 0
    (by decide) prime_7 upper_7_29 lower_7_1

theorem upper_9_29 : Upper (oddPrimorial 9) 29 15 :=
  upper_step 8 23 29 15 0
    (by decide) prime_8 upper_8_29 lower_8_1

theorem upper_10_29 : Upper (oddPrimorial 10) 29 15 :=
  upper_step 9 29 29 15 0
    (by decide) prime_9 upper_9_29 lower_9_1

theorem upper_249_29 : Upper (oddPrimorial 249) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 249 by decide)) upper_10_29

theorem lower_250_45831 : Lower (oddPrimorial 250) 45831 1141 :=
  lower_step 249 1583 45831 1156 15
    (by decide) prime_249 lower_249_45831 upper_249_29

theorem upper_250_29 : Upper (oddPrimorial 250) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 250 by decide)) upper_10_29

theorem lower_251_45831 : Lower (oddPrimorial 251) 45831 1126 :=
  lower_step 250 1597 45831 1141 15
    (by decide) prime_250 lower_250_45831 upper_250_29

theorem upper_251_29 : Upper (oddPrimorial 251) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 251 by decide)) upper_10_29

theorem lower_252_45831 : Lower (oddPrimorial 252) 45831 1111 :=
  lower_step 251 1601 45831 1126 15
    (by decide) prime_251 lower_251_45831 upper_251_29

theorem upper_252_29 : Upper (oddPrimorial 252) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 252 by decide)) upper_10_29

theorem lower_253_45831 : Lower (oddPrimorial 253) 45831 1096 :=
  lower_step 252 1607 45831 1111 15
    (by decide) prime_252 lower_252_45831 upper_252_29

theorem upper_253_29 : Upper (oddPrimorial 253) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 253 by decide)) upper_10_29

theorem lower_254_45831 : Lower (oddPrimorial 254) 45831 1081 :=
  lower_step 253 1609 45831 1096 15
    (by decide) prime_253 lower_253_45831 upper_253_29

theorem upper_254_29 : Upper (oddPrimorial 254) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 254 by decide)) upper_10_29

theorem lower_255_45831 : Lower (oddPrimorial 255) 45831 1066 :=
  lower_step 254 1613 45831 1081 15
    (by decide) prime_254 lower_254_45831 upper_254_29

theorem upper_255_29 : Upper (oddPrimorial 255) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 255 by decide)) upper_10_29

theorem lower_256_45831 : Lower (oddPrimorial 256) 45831 1051 :=
  lower_step 255 1619 45831 1066 15
    (by decide) prime_255 lower_255_45831 upper_255_29

theorem upper_256_29 : Upper (oddPrimorial 256) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 256 by decide)) upper_10_29

theorem lower_257_45831 : Lower (oddPrimorial 257) 45831 1036 :=
  lower_step 256 1621 45831 1051 15
    (by decide) prime_256 lower_256_45831 upper_256_29

theorem upper_257_29 : Upper (oddPrimorial 257) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 257 by decide)) upper_10_29

theorem lower_258_45831 : Lower (oddPrimorial 258) 45831 1021 :=
  lower_step 257 1627 45831 1036 15
    (by decide) prime_257 lower_257_45831 upper_257_29

theorem upper_6_28 : Upper (oddPrimorial 6) 28 14 :=
  upper_base 28 14 wheel_upper_28

theorem upper_7_28 : Upper (oddPrimorial 7) 28 14 :=
  upper_step 6 17 28 14 0
    (by decide) prime_6 upper_6_28 lower_6_1

theorem upper_8_28 : Upper (oddPrimorial 8) 28 14 :=
  upper_step 7 19 28 14 0
    (by decide) prime_7 upper_7_28 lower_7_1

theorem upper_9_28 : Upper (oddPrimorial 9) 28 14 :=
  upper_step 8 23 28 14 0
    (by decide) prime_8 upper_8_28 lower_8_1

theorem upper_258_28 : Upper (oddPrimorial 258) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 258 by decide)) upper_9_28

theorem lower_259_45831 : Lower (oddPrimorial 259) 45831 1007 :=
  lower_step 258 1637 45831 1021 14
    (by decide) prime_258 lower_258_45831 upper_258_28

theorem upper_259_28 : Upper (oddPrimorial 259) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 259 by decide)) upper_9_28

end JacobsthalH335
