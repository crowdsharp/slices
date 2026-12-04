import TwinJacobsthal.Pass163Packed
import TwinJacobsthal.Pass163Stage12
import TwinJacobsthal.Pass163Stage13

namespace TwinJacobsthal.Pass163
open Pass162
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def localStage := sliceSchedule 13 lower13 emptyPacked carry12 emptyPacked

private def lowerCheck : ℕ → Bool := (fun t => decide (localStage.lowerCells 13 t =
  SuffixCell.prepend (fun k => 2*k) (localStage.lowerCost 13)
    (localStage.lowerHeight 13) t (localStage.lowerCells 13 (t+1))))

private theorem lower_2187 : Holds lowerCheck 2187 2251 :=
  checked_block (a:=2187) (n:=64) (by decide +kernel)
private theorem lower_2251 : Holds lowerCheck 2251 2315 :=
  checked_block (a:=2251) (n:=64) (by decide +kernel)
private theorem lower_2315 : Holds lowerCheck 2315 2379 :=
  checked_block (a:=2315) (n:=64) (by decide +kernel)
private theorem lower_2379 : Holds lowerCheck 2379 2443 :=
  checked_block (a:=2379) (n:=64) (by decide +kernel)
private theorem lower_2443 : Holds lowerCheck 2443 2507 :=
  checked_block (a:=2443) (n:=64) (by decide +kernel)
private theorem lower_2507 : Holds lowerCheck 2507 2571 :=
  checked_block (a:=2507) (n:=64) (by decide +kernel)
private theorem lower_2571 : Holds lowerCheck 2571 2635 :=
  checked_block (a:=2571) (n:=64) (by decide +kernel)
private theorem lower_2635 : Holds lowerCheck 2635 2699 :=
  checked_block (a:=2635) (n:=64) (by decide +kernel)
private theorem lower_2699 : Holds lowerCheck 2699 2763 :=
  checked_block (a:=2699) (n:=64) (by decide +kernel)
private theorem lower_2763 : Holds lowerCheck 2763 2827 :=
  checked_block (a:=2763) (n:=64) (by decide +kernel)
private theorem lower_2827 : Holds lowerCheck 2827 2891 :=
  checked_block (a:=2827) (n:=64) (by decide +kernel)
private theorem lower_2891 : Holds lowerCheck 2891 2955 :=
  checked_block (a:=2891) (n:=64) (by decide +kernel)
private theorem lower_2955 : Holds lowerCheck 2955 3019 :=
  checked_block (a:=2955) (n:=64) (by decide +kernel)
private theorem lower_3019 : Holds lowerCheck 3019 3083 :=
  checked_block (a:=3019) (n:=64) (by decide +kernel)
private theorem lower_3083 : Holds lowerCheck 3083 3147 :=
  checked_block (a:=3083) (n:=64) (by decide +kernel)
private theorem lower_3147 : Holds lowerCheck 3147 3211 :=
  checked_block (a:=3147) (n:=64) (by decide +kernel)
private theorem lower_3211 : Holds lowerCheck 3211 3275 :=
  checked_block (a:=3211) (n:=64) (by decide +kernel)
private theorem lower_3275 : Holds lowerCheck 3275 3339 :=
  checked_block (a:=3275) (n:=64) (by decide +kernel)
private theorem lower_3339 : Holds lowerCheck 3339 3403 :=
  checked_block (a:=3339) (n:=64) (by decide +kernel)
private theorem lower_3403 : Holds lowerCheck 3403 3467 :=
  checked_block (a:=3403) (n:=64) (by decide +kernel)
private theorem lower_3467 : Holds lowerCheck 3467 3531 :=
  checked_block (a:=3467) (n:=64) (by decide +kernel)
private theorem lower_3531 : Holds lowerCheck 3531 3595 :=
  checked_block (a:=3531) (n:=64) (by decide +kernel)
private theorem lower_3595 : Holds lowerCheck 3595 3659 :=
  checked_block (a:=3595) (n:=64) (by decide +kernel)
private theorem lower_3659 : Holds lowerCheck 3659 3723 :=
  checked_block (a:=3659) (n:=64) (by decide +kernel)
private theorem lower_3723 : Holds lowerCheck 3723 3787 :=
  checked_block (a:=3723) (n:=64) (by decide +kernel)
private theorem lower_3787 : Holds lowerCheck 3787 3851 :=
  checked_block (a:=3787) (n:=64) (by decide +kernel)
private theorem lower_3851 : Holds lowerCheck 3851 3915 :=
  checked_block (a:=3851) (n:=64) (by decide +kernel)
private theorem lower_3915 : Holds lowerCheck 3915 3979 :=
  checked_block (a:=3915) (n:=64) (by decide +kernel)
private theorem lower_3979 : Holds lowerCheck 3979 4043 :=
  checked_block (a:=3979) (n:=64) (by decide +kernel)
private theorem lower_4043 : Holds lowerCheck 4043 4107 :=
  checked_block (a:=4043) (n:=64) (by decide +kernel)
private theorem lower_4107 : Holds lowerCheck 4107 4171 :=
  checked_block (a:=4107) (n:=64) (by decide +kernel)
private theorem lower_4171 : Holds lowerCheck 4171 4235 :=
  checked_block (a:=4171) (n:=64) (by decide +kernel)
private theorem lower_4235 : Holds lowerCheck 4235 4299 :=
  checked_block (a:=4235) (n:=64) (by decide +kernel)
private theorem lower_4299 : Holds lowerCheck 4299 4363 :=
  checked_block (a:=4299) (n:=64) (by decide +kernel)
private theorem lower_4363 : Holds lowerCheck 4363 4427 :=
  checked_block (a:=4363) (n:=64) (by decide +kernel)
private theorem lower_4427 : Holds lowerCheck 4427 4491 :=
  checked_block (a:=4427) (n:=64) (by decide +kernel)
private theorem lower_4491 : Holds lowerCheck 4491 4555 :=
  checked_block (a:=4491) (n:=64) (by decide +kernel)
private theorem lower_4555 : Holds lowerCheck 4555 4619 :=
  checked_block (a:=4555) (n:=64) (by decide +kernel)
private theorem lower_4619 : Holds lowerCheck 4619 4683 :=
  checked_block (a:=4619) (n:=64) (by decide +kernel)
private theorem lower_4683 : Holds lowerCheck 4683 4747 :=
  checked_block (a:=4683) (n:=64) (by decide +kernel)
private theorem lower_4747 : Holds lowerCheck 4747 4811 :=
  checked_block (a:=4747) (n:=64) (by decide +kernel)
private theorem lower_4811 : Holds lowerCheck 4811 4875 :=
  checked_block (a:=4811) (n:=64) (by decide +kernel)
private theorem lower_4875 : Holds lowerCheck 4875 4939 :=
  checked_block (a:=4875) (n:=64) (by decide +kernel)
private theorem lower_4939 : Holds lowerCheck 4939 5003 :=
  checked_block (a:=4939) (n:=64) (by decide +kernel)
private theorem lower_5003 : Holds lowerCheck 5003 5067 :=
  checked_block (a:=5003) (n:=64) (by decide +kernel)
private theorem lower_5067 : Holds lowerCheck 5067 5131 :=
  checked_block (a:=5067) (n:=64) (by decide +kernel)
private theorem lower_5131 : Holds lowerCheck 5131 5195 :=
  checked_block (a:=5131) (n:=64) (by decide +kernel)
private theorem lower_5195 : Holds lowerCheck 5195 5259 :=
  checked_block (a:=5195) (n:=64) (by decide +kernel)
private theorem lower_5259 : Holds lowerCheck 5259 5323 :=
  checked_block (a:=5259) (n:=64) (by decide +kernel)
private theorem lower_5323 : Holds lowerCheck 5323 5387 :=
  checked_block (a:=5323) (n:=64) (by decide +kernel)
private theorem lower_5387 : Holds lowerCheck 5387 5451 :=
  checked_block (a:=5387) (n:=64) (by decide +kernel)
private theorem lower_5451 : Holds lowerCheck 5451 5515 :=
  checked_block (a:=5451) (n:=64) (by decide +kernel)
private theorem lower_5515 : Holds lowerCheck 5515 5579 :=
  checked_block (a:=5515) (n:=64) (by decide +kernel)
private theorem lower_5579 : Holds lowerCheck 5579 5643 :=
  checked_block (a:=5579) (n:=64) (by decide +kernel)
private theorem lower_5643 : Holds lowerCheck 5643 5707 :=
  checked_block (a:=5643) (n:=64) (by decide +kernel)
private theorem lower_5707 : Holds lowerCheck 5707 5771 :=
  checked_block (a:=5707) (n:=64) (by decide +kernel)
private theorem lower_5771 : Holds lowerCheck 5771 5835 :=
  checked_block (a:=5771) (n:=64) (by decide +kernel)
private theorem lower_5835 : Holds lowerCheck 5835 5899 :=
  checked_block (a:=5835) (n:=64) (by decide +kernel)
private theorem lower_5899 : Holds lowerCheck 5899 5963 :=
  checked_block (a:=5899) (n:=64) (by decide +kernel)
private theorem lower_5963 : Holds lowerCheck 5963 6027 :=
  checked_block (a:=5963) (n:=64) (by decide +kernel)
private theorem lower_6027 : Holds lowerCheck 6027 6091 :=
  checked_block (a:=6027) (n:=64) (by decide +kernel)
private theorem lower_6091 : Holds lowerCheck 6091 6155 :=
  checked_block (a:=6091) (n:=64) (by decide +kernel)
private theorem lower_6155 : Holds lowerCheck 6155 6219 :=
  checked_block (a:=6155) (n:=64) (by decide +kernel)
private theorem lower_6219 : Holds lowerCheck 6219 6283 :=
  checked_block (a:=6219) (n:=64) (by decide +kernel)
private theorem lower_6283 : Holds lowerCheck 6283 6347 :=
  checked_block (a:=6283) (n:=64) (by decide +kernel)
private theorem lower_6347 : Holds lowerCheck 6347 6411 :=
  checked_block (a:=6347) (n:=64) (by decide +kernel)
private theorem lower_6411 : Holds lowerCheck 6411 6475 :=
  checked_block (a:=6411) (n:=64) (by decide +kernel)
private theorem lower_6475 : Holds lowerCheck 6475 6539 :=
  checked_block (a:=6475) (n:=64) (by decide +kernel)
private theorem lower_6539 : Holds lowerCheck 6539 6603 :=
  checked_block (a:=6539) (n:=64) (by decide +kernel)
private theorem lower_6603 : Holds lowerCheck 6603 6667 :=
  checked_block (a:=6603) (n:=64) (by decide +kernel)
private theorem lower_6667 : Holds lowerCheck 6667 6731 :=
  checked_block (a:=6667) (n:=64) (by decide +kernel)
private theorem lower_6731 : Holds lowerCheck 6731 6795 :=
  checked_block (a:=6731) (n:=64) (by decide +kernel)
private theorem lower_6795 : Holds lowerCheck 6795 6859 :=
  checked_block (a:=6795) (n:=64) (by decide +kernel)
private theorem lower_6859 : Holds lowerCheck 6859 6923 :=
  checked_block (a:=6859) (n:=64) (by decide +kernel)
private theorem lower_6923 : Holds lowerCheck 6923 6987 :=
  checked_block (a:=6923) (n:=64) (by decide +kernel)
private theorem lower_6987 : Holds lowerCheck 6987 7051 :=
  checked_block (a:=6987) (n:=64) (by decide +kernel)
private theorem lower_7051 : Holds lowerCheck 7051 7115 :=
  checked_block (a:=7051) (n:=64) (by decide +kernel)
private theorem lower_7115 : Holds lowerCheck 7115 7179 :=
  checked_block (a:=7115) (n:=64) (by decide +kernel)
private theorem lower_7179 : Holds lowerCheck 7179 7243 :=
  checked_block (a:=7179) (n:=64) (by decide +kernel)
private theorem lower_7243 : Holds lowerCheck 7243 7307 :=
  checked_block (a:=7243) (n:=64) (by decide +kernel)
private theorem lower_7307 : Holds lowerCheck 7307 7371 :=
  checked_block (a:=7307) (n:=64) (by decide +kernel)
private theorem lower_7371 : Holds lowerCheck 7371 7435 :=
  checked_block (a:=7371) (n:=64) (by decide +kernel)
private theorem lower_7435 : Holds lowerCheck 7435 7499 :=
  checked_block (a:=7435) (n:=64) (by decide +kernel)
private theorem lower_7499 : Holds lowerCheck 7499 7563 :=
  checked_block (a:=7499) (n:=64) (by decide +kernel)
private theorem lower_7563 : Holds lowerCheck 7563 7627 :=
  checked_block (a:=7563) (n:=64) (by decide +kernel)
private theorem lower_7627 : Holds lowerCheck 7627 7691 :=
  checked_block (a:=7627) (n:=64) (by decide +kernel)
private theorem lower_7691 : Holds lowerCheck 7691 7755 :=
  checked_block (a:=7691) (n:=64) (by decide +kernel)
private theorem lower_7755 : Holds lowerCheck 7755 7819 :=
  checked_block (a:=7755) (n:=64) (by decide +kernel)
private theorem lower_7819 : Holds lowerCheck 7819 7883 :=
  checked_block (a:=7819) (n:=64) (by decide +kernel)
private theorem lower_7883 : Holds lowerCheck 7883 7947 :=
  checked_block (a:=7883) (n:=64) (by decide +kernel)
private theorem lower_7947 : Holds lowerCheck 7947 8011 :=
  checked_block (a:=7947) (n:=64) (by decide +kernel)
private theorem lower_8011 : Holds lowerCheck 8011 8075 :=
  checked_block (a:=8011) (n:=64) (by decide +kernel)
private theorem lower_8075 : Holds lowerCheck 8075 8139 :=
  checked_block (a:=8075) (n:=64) (by decide +kernel)
private theorem lower_8139 : Holds lowerCheck 8139 8203 :=
  checked_block (a:=8139) (n:=64) (by decide +kernel)
private theorem lower_8203 : Holds lowerCheck 8203 8267 :=
  checked_block (a:=8203) (n:=64) (by decide +kernel)
private theorem lower_8267 : Holds lowerCheck 8267 8331 :=
  checked_block (a:=8267) (n:=64) (by decide +kernel)
private theorem lower_8331 : Holds lowerCheck 8331 8395 :=
  checked_block (a:=8331) (n:=64) (by decide +kernel)
private theorem lower_8395 : Holds lowerCheck 8395 8459 :=
  checked_block (a:=8395) (n:=64) (by decide +kernel)
private theorem lower_8459 : Holds lowerCheck 8459 8523 :=
  checked_block (a:=8459) (n:=64) (by decide +kernel)
private theorem lower_8523 : Holds lowerCheck 8523 8587 :=
  checked_block (a:=8523) (n:=64) (by decide +kernel)
private theorem lower_8587 : Holds lowerCheck 8587 8651 :=
  checked_block (a:=8587) (n:=64) (by decide +kernel)
private theorem lower_8651 : Holds lowerCheck 8651 8715 :=
  checked_block (a:=8651) (n:=64) (by decide +kernel)
private theorem lower_8715 : Holds lowerCheck 8715 8779 :=
  checked_block (a:=8715) (n:=64) (by decide +kernel)
private theorem lower_8779 : Holds lowerCheck 8779 8843 :=
  checked_block (a:=8779) (n:=64) (by decide +kernel)
private theorem lower_8843 : Holds lowerCheck 8843 8907 :=
  checked_block (a:=8843) (n:=64) (by decide +kernel)
private theorem lower_8907 : Holds lowerCheck 8907 8971 :=
  checked_block (a:=8907) (n:=64) (by decide +kernel)
private theorem lower_8971 : Holds lowerCheck 8971 9035 :=
  checked_block (a:=8971) (n:=64) (by decide +kernel)
private theorem lower_9035 : Holds lowerCheck 9035 9099 :=
  checked_block (a:=9035) (n:=64) (by decide +kernel)
private theorem lower_9099 : Holds lowerCheck 9099 9163 :=
  checked_block (a:=9099) (n:=64) (by decide +kernel)
private theorem lower_9163 : Holds lowerCheck 9163 9227 :=
  checked_block (a:=9163) (n:=64) (by decide +kernel)
private theorem lower_9227 : Holds lowerCheck 9227 9291 :=
  checked_block (a:=9227) (n:=64) (by decide +kernel)
private theorem lower_9291 : Holds lowerCheck 9291 9355 :=
  checked_block (a:=9291) (n:=64) (by decide +kernel)
private theorem lower_9355 : Holds lowerCheck 9355 9419 :=
  checked_block (a:=9355) (n:=64) (by decide +kernel)
private theorem lower_9419 : Holds lowerCheck 9419 9483 :=
  checked_block (a:=9419) (n:=64) (by decide +kernel)
private theorem lower_9483 : Holds lowerCheck 9483 9547 :=
  checked_block (a:=9483) (n:=64) (by decide +kernel)
private theorem lower_9547 : Holds lowerCheck 9547 9611 :=
  checked_block (a:=9547) (n:=64) (by decide +kernel)
private theorem lower_9611 : Holds lowerCheck 9611 9675 :=
  checked_block (a:=9611) (n:=64) (by decide +kernel)
private theorem lower_9675 : Holds lowerCheck 9675 9739 :=
  checked_block (a:=9675) (n:=64) (by decide +kernel)
private theorem lower_9739 : Holds lowerCheck 9739 9803 :=
  checked_block (a:=9739) (n:=64) (by decide +kernel)
private theorem lower_9803 : Holds lowerCheck 9803 9867 :=
  checked_block (a:=9803) (n:=64) (by decide +kernel)
private theorem lower_9867 : Holds lowerCheck 9867 9931 :=
  checked_block (a:=9867) (n:=64) (by decide +kernel)
private theorem lower_9931 : Holds lowerCheck 9931 9995 :=
  checked_block (a:=9931) (n:=64) (by decide +kernel)
private theorem lower_9995 : Holds lowerCheck 9995 10059 :=
  checked_block (a:=9995) (n:=64) (by decide +kernel)
private theorem lower_10059 : Holds lowerCheck 10059 10123 :=
  checked_block (a:=10059) (n:=64) (by decide +kernel)
private theorem lower_10123 : Holds lowerCheck 10123 10187 :=
  checked_block (a:=10123) (n:=64) (by decide +kernel)
private theorem lower_10187 : Holds lowerCheck 10187 10251 :=
  checked_block (a:=10187) (n:=64) (by decide +kernel)
private theorem lower_10251 : Holds lowerCheck 10251 10315 :=
  checked_block (a:=10251) (n:=64) (by decide +kernel)
private theorem lower_10315 : Holds lowerCheck 10315 10379 :=
  checked_block (a:=10315) (n:=64) (by decide +kernel)
private theorem lower_10379 : Holds lowerCheck 10379 10443 :=
  checked_block (a:=10379) (n:=64) (by decide +kernel)
private theorem lower_10443 : Holds lowerCheck 10443 10507 :=
  checked_block (a:=10443) (n:=64) (by decide +kernel)
private theorem lower_10507 : Holds lowerCheck 10507 10571 :=
  checked_block (a:=10507) (n:=64) (by decide +kernel)
private theorem lower_10571 : Holds lowerCheck 10571 10635 :=
  checked_block (a:=10571) (n:=64) (by decide +kernel)
private theorem lower_10635 : Holds lowerCheck 10635 10699 :=
  checked_block (a:=10635) (n:=64) (by decide +kernel)
private theorem lower_10699 : Holds lowerCheck 10699 10763 :=
  checked_block (a:=10699) (n:=64) (by decide +kernel)
private theorem lower_10763 : Holds lowerCheck 10763 10827 :=
  checked_block (a:=10763) (n:=64) (by decide +kernel)
private theorem lower_10827 : Holds lowerCheck 10827 10891 :=
  checked_block (a:=10827) (n:=64) (by decide +kernel)
private theorem lower_10891 : Holds lowerCheck 10891 10955 :=
  checked_block (a:=10891) (n:=64) (by decide +kernel)
private theorem lower_10955 : Holds lowerCheck 10955 11019 :=
  checked_block (a:=10955) (n:=64) (by decide +kernel)
private theorem lower_11019 : Holds lowerCheck 11019 11083 :=
  checked_block (a:=11019) (n:=64) (by decide +kernel)
private theorem lower_11083 : Holds lowerCheck 11083 11147 :=
  checked_block (a:=11083) (n:=64) (by decide +kernel)
private theorem lower_11147 : Holds lowerCheck 11147 11211 :=
  checked_block (a:=11147) (n:=64) (by decide +kernel)
private theorem lower_11211 : Holds lowerCheck 11211 11275 :=
  checked_block (a:=11211) (n:=64) (by decide +kernel)
private theorem lower_11275 : Holds lowerCheck 11275 11339 :=
  checked_block (a:=11275) (n:=64) (by decide +kernel)
private theorem lower_11339 : Holds lowerCheck 11339 11403 :=
  checked_block (a:=11339) (n:=64) (by decide +kernel)
private theorem lower_11403 : Holds lowerCheck 11403 11467 :=
  checked_block (a:=11403) (n:=64) (by decide +kernel)
private theorem lower_11467 : Holds lowerCheck 11467 11520 :=
  checked_block (a:=11467) (n:=53) (by decide +kernel)

private theorem lowerSpan : Holds lowerCheck 2187 11520 :=
  (joined (joined (joined (joined (joined (joined (joined (joined lower_2187 lower_2251) (joined lower_2315 lower_2379)) (joined (joined lower_2443 lower_2507) (joined lower_2571 lower_2635))) (joined (joined (joined lower_2699 lower_2763) (joined lower_2827 lower_2891)) (joined (joined lower_2955 lower_3019) (joined lower_3083 lower_3147)))) (joined (joined (joined (joined lower_3211 lower_3275) (joined lower_3339 lower_3403)) (joined (joined lower_3467 lower_3531) (joined lower_3595 lower_3659))) (joined (joined (joined lower_3723 lower_3787) (joined lower_3851 lower_3915)) (joined (joined lower_3979 lower_4043) (joined lower_4107 lower_4171))))) (joined (joined (joined (joined (joined lower_4235 lower_4299) (joined lower_4363 lower_4427)) (joined (joined lower_4491 lower_4555) (joined lower_4619 lower_4683))) (joined (joined (joined lower_4747 lower_4811) (joined lower_4875 lower_4939)) (joined (joined lower_5003 lower_5067) (joined lower_5131 lower_5195)))) (joined (joined (joined (joined lower_5259 lower_5323) (joined lower_5387 lower_5451)) (joined (joined lower_5515 lower_5579) (joined lower_5643 lower_5707))) (joined (joined (joined lower_5771 lower_5835) (joined lower_5899 lower_5963)) (joined (joined lower_6027 lower_6091) (joined lower_6155 lower_6219)))))) (joined (joined (joined (joined (joined (joined lower_6283 lower_6347) (joined lower_6411 lower_6475)) (joined (joined lower_6539 lower_6603) (joined lower_6667 lower_6731))) (joined (joined (joined lower_6795 lower_6859) (joined lower_6923 lower_6987)) (joined (joined lower_7051 lower_7115) (joined lower_7179 lower_7243)))) (joined (joined (joined (joined lower_7307 lower_7371) (joined lower_7435 lower_7499)) (joined (joined lower_7563 lower_7627) (joined lower_7691 lower_7755))) (joined (joined (joined lower_7819 lower_7883) (joined lower_7947 lower_8011)) (joined (joined lower_8075 lower_8139) (joined lower_8203 lower_8267))))) (joined (joined (joined (joined (joined lower_8331 lower_8395) (joined lower_8459 lower_8523)) (joined (joined lower_8587 lower_8651) (joined lower_8715 lower_8779))) (joined (joined (joined lower_8843 lower_8907) (joined lower_8971 lower_9035)) (joined (joined lower_9099 lower_9163) (joined lower_9227 lower_9291)))) (joined (joined (joined (joined lower_9355 lower_9419) (joined lower_9483 lower_9547)) (joined (joined lower_9611 lower_9675) (joined lower_9739 lower_9803))) (joined (joined (joined lower_9867 lower_9931) (joined lower_9995 lower_10059)) (joined (joined lower_10123 lower_10187) (joined lower_10251 lower_10315))))))) (joined (joined (joined (joined (joined lower_10379 lower_10443) (joined lower_10507 lower_10571)) (joined (joined lower_10635 lower_10699) (joined lower_10763 lower_10827))) (joined (joined (joined lower_10891 lower_10955) (joined lower_11019 lower_11083)) (joined (joined lower_11147 lower_11211) (joined lower_11275 lower_11339)))) (joined lower_11403 lower_11467)))

theorem checkedLower13 {t : ℕ} (ht : 2187 ≤ t) (hu : t < 11520) :
    localStage.lowerCells 13 t = SuffixCell.prepend (fun k => 2*k)
      (localStage.lowerCost 13) (localStage.lowerHeight 13) t
      (localStage.lowerCells 13 (t+1)) := of_decide_eq_true (lowerSpan t ht hu)

end TwinJacobsthal.Pass163
