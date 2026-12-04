import H434.Sieve26


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_424_30 : Upper (oddPrimorial 424) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 424 by decide)) upper_10_30

theorem lower_425_86553 : Lower (oddPrimorial 425) 86553 137 :=
  lower_step 424 2953 86553 152 15
    (by decide) prime_424 lower_424_86553 upper_424_30

theorem upper_425_30 : Upper (oddPrimorial 425) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 425 by decide)) upper_10_30

theorem lower_426_86553 : Lower (oddPrimorial 426) 86553 122 :=
  lower_step 425 2957 86553 137 15
    (by decide) prime_425 lower_425_86553 upper_425_30

theorem upper_426_30 : Upper (oddPrimorial 426) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 426 by decide)) upper_10_30

theorem lower_427_86553 : Lower (oddPrimorial 427) 86553 107 :=
  lower_step 426 2963 86553 122 15
    (by decide) prime_426 lower_426_86553 upper_426_30

theorem upper_427_30 : Upper (oddPrimorial 427) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 427 by decide)) upper_10_30

theorem lower_428_86553 : Lower (oddPrimorial 428) 86553 92 :=
  lower_step 427 2969 86553 107 15
    (by decide) prime_427 lower_427_86553 upper_427_30

theorem upper_428_30 : Upper (oddPrimorial 428) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 428 by decide)) upper_10_30

theorem lower_429_86553 : Lower (oddPrimorial 429) 86553 77 :=
  lower_step 428 2971 86553 92 15
    (by decide) prime_428 lower_428_86553 upper_428_30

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

theorem upper_429_29 : Upper (oddPrimorial 429) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 429 by decide)) upper_10_29

theorem lower_430_86553 : Lower (oddPrimorial 430) 86553 62 :=
  lower_step 429 2999 86553 77 15
    (by decide) prime_429 lower_429_86553 upper_429_29

theorem upper_430_29 : Upper (oddPrimorial 430) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 430 by decide)) upper_10_29

theorem lower_431_86553 : Lower (oddPrimorial 431) 86553 47 :=
  lower_step 430 3001 86553 62 15
    (by decide) prime_430 lower_430_86553 upper_430_29

theorem upper_431_29 : Upper (oddPrimorial 431) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 431 by decide)) upper_10_29

theorem lower_432_86553 : Lower (oddPrimorial 432) 86553 32 :=
  lower_step 431 3011 86553 47 15
    (by decide) prime_431 lower_431_86553 upper_431_29

theorem upper_432_29 : Upper (oddPrimorial 432) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 432 by decide)) upper_10_29

theorem lower_433_86553 : Lower (oddPrimorial 433) 86553 17 :=
  lower_step 432 3019 86553 32 15
    (by decide) prime_432 lower_432_86553 upper_432_29

theorem upper_433_29 : Upper (oddPrimorial 433) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 433 by decide)) upper_10_29

theorem lower_434_86553 : Lower (oddPrimorial 434) 86553 2 :=
  lower_step 433 3023 86553 17 15
    (by decide) prime_433 lower_433_86553 upper_433_29

end JacobsthalH434
