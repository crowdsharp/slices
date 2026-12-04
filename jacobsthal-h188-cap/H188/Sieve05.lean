import H188.Sieve04


namespace JacobsthalH188
open JacobsthalFormal

theorem upper_6_12 : Upper (oddPrimorial 6) 12 7 :=
  upper_base 12 7 wheel_upper_12

theorem upper_175_12 : Upper (oddPrimorial 175) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 175 by decide)) upper_6_12

theorem lower_176_12492 : Lower (oddPrimorial 176) 12492 89 :=
  lower_step 175 1049 12492 96 7
    (by decide) prime_175 lower_175_12492 upper_175_12

theorem upper_176_12 : Upper (oddPrimorial 176) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 176 by decide)) upper_6_12

theorem lower_177_12492 : Lower (oddPrimorial 177) 12492 82 :=
  lower_step 176 1051 12492 89 7
    (by decide) prime_176 lower_176_12492 upper_176_12

theorem upper_177_12 : Upper (oddPrimorial 177) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 177 by decide)) upper_6_12

theorem lower_178_12492 : Lower (oddPrimorial 178) 12492 75 :=
  lower_step 177 1061 12492 82 7
    (by decide) prime_177 lower_177_12492 upper_177_12

theorem upper_178_12 : Upper (oddPrimorial 178) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 178 by decide)) upper_6_12

theorem lower_179_12492 : Lower (oddPrimorial 179) 12492 68 :=
  lower_step 178 1063 12492 75 7
    (by decide) prime_178 lower_178_12492 upper_178_12

theorem upper_179_12 : Upper (oddPrimorial 179) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 179 by decide)) upper_6_12

theorem lower_180_12492 : Lower (oddPrimorial 180) 12492 61 :=
  lower_step 179 1069 12492 68 7
    (by decide) prime_179 lower_179_12492 upper_179_12

theorem upper_180_12 : Upper (oddPrimorial 180) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 180 by decide)) upper_6_12

theorem lower_181_12492 : Lower (oddPrimorial 181) 12492 54 :=
  lower_step 180 1087 12492 61 7
    (by decide) prime_180 lower_180_12492 upper_180_12

theorem upper_181_12 : Upper (oddPrimorial 181) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 181 by decide)) upper_6_12

theorem lower_182_12492 : Lower (oddPrimorial 182) 12492 47 :=
  lower_step 181 1091 12492 54 7
    (by decide) prime_181 lower_181_12492 upper_181_12

theorem upper_182_12 : Upper (oddPrimorial 182) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 182 by decide)) upper_6_12

theorem lower_183_12492 : Lower (oddPrimorial 183) 12492 40 :=
  lower_step 182 1093 12492 47 7
    (by decide) prime_182 lower_182_12492 upper_182_12

theorem upper_183_12 : Upper (oddPrimorial 183) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 183 by decide)) upper_6_12

theorem lower_184_12492 : Lower (oddPrimorial 184) 12492 33 :=
  lower_step 183 1097 12492 40 7
    (by decide) prime_183 lower_183_12492 upper_183_12

theorem upper_184_12 : Upper (oddPrimorial 184) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 184 by decide)) upper_6_12

theorem lower_185_12492 : Lower (oddPrimorial 185) 12492 26 :=
  lower_step 184 1103 12492 33 7
    (by decide) prime_184 lower_184_12492 upper_184_12

theorem upper_185_12 : Upper (oddPrimorial 185) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 185 by decide)) upper_6_12

theorem lower_186_12492 : Lower (oddPrimorial 186) 12492 19 :=
  lower_step 185 1109 12492 26 7
    (by decide) prime_185 lower_185_12492 upper_185_12

theorem upper_186_12 : Upper (oddPrimorial 186) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 186 by decide)) upper_6_12

theorem lower_187_12492 : Lower (oddPrimorial 187) 12492 12 :=
  lower_step 186 1117 12492 19 7
    (by decide) prime_186 lower_186_12492 upper_186_12

theorem upper_187_12 : Upper (oddPrimorial 187) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 187 by decide)) upper_6_12

theorem lower_188_12492 : Lower (oddPrimorial 188) 12492 5 :=
  lower_step 187 1123 12492 12 7
    (by decide) prime_187 lower_187_12492 upper_187_12

end JacobsthalH188
