import TwinJacobsthal.Pass163Packed
import TwinJacobsthal.Pass163Stage10
import TwinJacobsthal.Pass163Stage11

namespace TwinJacobsthal.Pass163
open Pass162
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def localStage := sliceSchedule 11 lower11 upper11 carry10 carry11

private def lowerCheck : ℕ → Bool := (fun t => decide (localStage.lowerCells 11 t =
  SuffixCell.prepend (fun k => 2*k) (localStage.lowerCost 11)
    (localStage.lowerHeight 11) t (localStage.lowerCells 11 (t+1))))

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

private def upperCheck : ℕ → Bool := (fun t => decide (localStage.upperCells 11 t =
  SuffixCell.prepend (fun k => 2*k) (localStage.upperCost 11)
    (localStage.upperHeight 11) t (localStage.upperCells 11 (t+1))))

private theorem upper_2745 : Holds upperCheck 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)
private theorem upper_2809 : Holds upperCheck 2809 2873 :=
  checked_block (a:=2809) (n:=64) (by decide +kernel)
private theorem upper_2873 : Holds upperCheck 2873 2937 :=
  checked_block (a:=2873) (n:=64) (by decide +kernel)
private theorem upper_2937 : Holds upperCheck 2937 3001 :=
  checked_block (a:=2937) (n:=64) (by decide +kernel)
private theorem upper_3001 : Holds upperCheck 3001 3065 :=
  checked_block (a:=3001) (n:=64) (by decide +kernel)
private theorem upper_3065 : Holds upperCheck 3065 3129 :=
  checked_block (a:=3065) (n:=64) (by decide +kernel)
private theorem upper_3129 : Holds upperCheck 3129 3193 :=
  checked_block (a:=3129) (n:=64) (by decide +kernel)
private theorem upper_3193 : Holds upperCheck 3193 3257 :=
  checked_block (a:=3193) (n:=64) (by decide +kernel)
private theorem upper_3257 : Holds upperCheck 3257 3321 :=
  checked_block (a:=3257) (n:=64) (by decide +kernel)
private theorem upper_3321 : Holds upperCheck 3321 3385 :=
  checked_block (a:=3321) (n:=64) (by decide +kernel)
private theorem upper_3385 : Holds upperCheck 3385 3449 :=
  checked_block (a:=3385) (n:=64) (by decide +kernel)
private theorem upper_3449 : Holds upperCheck 3449 3513 :=
  checked_block (a:=3449) (n:=64) (by decide +kernel)
private theorem upper_3513 : Holds upperCheck 3513 3577 :=
  checked_block (a:=3513) (n:=64) (by decide +kernel)
private theorem upper_3577 : Holds upperCheck 3577 3641 :=
  checked_block (a:=3577) (n:=64) (by decide +kernel)
private theorem upper_3641 : Holds upperCheck 3641 3705 :=
  checked_block (a:=3641) (n:=64) (by decide +kernel)
private theorem upper_3705 : Holds upperCheck 3705 3769 :=
  checked_block (a:=3705) (n:=64) (by decide +kernel)
private theorem upper_3769 : Holds upperCheck 3769 3833 :=
  checked_block (a:=3769) (n:=64) (by decide +kernel)
private theorem upper_3833 : Holds upperCheck 3833 3897 :=
  checked_block (a:=3833) (n:=64) (by decide +kernel)
private theorem upper_3897 : Holds upperCheck 3897 3961 :=
  checked_block (a:=3897) (n:=64) (by decide +kernel)
private theorem upper_3961 : Holds upperCheck 3961 4025 :=
  checked_block (a:=3961) (n:=64) (by decide +kernel)
private theorem upper_4025 : Holds upperCheck 4025 4089 :=
  checked_block (a:=4025) (n:=64) (by decide +kernel)
private theorem upper_4089 : Holds upperCheck 4089 4153 :=
  checked_block (a:=4089) (n:=64) (by decide +kernel)
private theorem upper_4153 : Holds upperCheck 4153 4217 :=
  checked_block (a:=4153) (n:=64) (by decide +kernel)
private theorem upper_4217 : Holds upperCheck 4217 4281 :=
  checked_block (a:=4217) (n:=64) (by decide +kernel)
private theorem upper_4281 : Holds upperCheck 4281 4345 :=
  checked_block (a:=4281) (n:=64) (by decide +kernel)
private theorem upper_4345 : Holds upperCheck 4345 4409 :=
  checked_block (a:=4345) (n:=64) (by decide +kernel)
private theorem upper_4409 : Holds upperCheck 4409 4473 :=
  checked_block (a:=4409) (n:=64) (by decide +kernel)
private theorem upper_4473 : Holds upperCheck 4473 4537 :=
  checked_block (a:=4473) (n:=64) (by decide +kernel)
private theorem upper_4537 : Holds upperCheck 4537 4601 :=
  checked_block (a:=4537) (n:=64) (by decide +kernel)
private theorem upper_4601 : Holds upperCheck 4601 4665 :=
  checked_block (a:=4601) (n:=64) (by decide +kernel)
private theorem upper_4665 : Holds upperCheck 4665 4729 :=
  checked_block (a:=4665) (n:=64) (by decide +kernel)
private theorem upper_4729 : Holds upperCheck 4729 4793 :=
  checked_block (a:=4729) (n:=64) (by decide +kernel)
private theorem upper_4793 : Holds upperCheck 4793 4857 :=
  checked_block (a:=4793) (n:=64) (by decide +kernel)
private theorem upper_4857 : Holds upperCheck 4857 4921 :=
  checked_block (a:=4857) (n:=64) (by decide +kernel)
private theorem upper_4921 : Holds upperCheck 4921 4985 :=
  checked_block (a:=4921) (n:=64) (by decide +kernel)
private theorem upper_4985 : Holds upperCheck 4985 5049 :=
  checked_block (a:=4985) (n:=64) (by decide +kernel)
private theorem upper_5049 : Holds upperCheck 5049 5113 :=
  checked_block (a:=5049) (n:=64) (by decide +kernel)
private theorem upper_5113 : Holds upperCheck 5113 5177 :=
  checked_block (a:=5113) (n:=64) (by decide +kernel)
private theorem upper_5177 : Holds upperCheck 5177 5241 :=
  checked_block (a:=5177) (n:=64) (by decide +kernel)
private theorem upper_5241 : Holds upperCheck 5241 5305 :=
  checked_block (a:=5241) (n:=64) (by decide +kernel)
private theorem upper_5305 : Holds upperCheck 5305 5369 :=
  checked_block (a:=5305) (n:=64) (by decide +kernel)
private theorem upper_5369 : Holds upperCheck 5369 5433 :=
  checked_block (a:=5369) (n:=64) (by decide +kernel)
private theorem upper_5433 : Holds upperCheck 5433 5497 :=
  checked_block (a:=5433) (n:=64) (by decide +kernel)
private theorem upper_5497 : Holds upperCheck 5497 5561 :=
  checked_block (a:=5497) (n:=64) (by decide +kernel)
private theorem upper_5561 : Holds upperCheck 5561 5625 :=
  checked_block (a:=5561) (n:=64) (by decide +kernel)
private theorem upper_5625 : Holds upperCheck 5625 5689 :=
  checked_block (a:=5625) (n:=64) (by decide +kernel)
private theorem upper_5689 : Holds upperCheck 5689 5753 :=
  checked_block (a:=5689) (n:=64) (by decide +kernel)
private theorem upper_5753 : Holds upperCheck 5753 5817 :=
  checked_block (a:=5753) (n:=64) (by decide +kernel)
private theorem upper_5817 : Holds upperCheck 5817 5881 :=
  checked_block (a:=5817) (n:=64) (by decide +kernel)
private theorem upper_5881 : Holds upperCheck 5881 5945 :=
  checked_block (a:=5881) (n:=64) (by decide +kernel)
private theorem upper_5945 : Holds upperCheck 5945 6009 :=
  checked_block (a:=5945) (n:=64) (by decide +kernel)
private theorem upper_6009 : Holds upperCheck 6009 6073 :=
  checked_block (a:=6009) (n:=64) (by decide +kernel)
private theorem upper_6073 : Holds upperCheck 6073 6137 :=
  checked_block (a:=6073) (n:=64) (by decide +kernel)
private theorem upper_6137 : Holds upperCheck 6137 6201 :=
  checked_block (a:=6137) (n:=64) (by decide +kernel)
private theorem upper_6201 : Holds upperCheck 6201 6265 :=
  checked_block (a:=6201) (n:=64) (by decide +kernel)
private theorem upper_6265 : Holds upperCheck 6265 6329 :=
  checked_block (a:=6265) (n:=64) (by decide +kernel)
private theorem upper_6329 : Holds upperCheck 6329 6393 :=
  checked_block (a:=6329) (n:=64) (by decide +kernel)
private theorem upper_6393 : Holds upperCheck 6393 6457 :=
  checked_block (a:=6393) (n:=64) (by decide +kernel)
private theorem upper_6457 : Holds upperCheck 6457 6521 :=
  checked_block (a:=6457) (n:=64) (by decide +kernel)
private theorem upper_6521 : Holds upperCheck 6521 6585 :=
  checked_block (a:=6521) (n:=64) (by decide +kernel)
private theorem upper_6585 : Holds upperCheck 6585 6649 :=
  checked_block (a:=6585) (n:=64) (by decide +kernel)
private theorem upper_6649 : Holds upperCheck 6649 6713 :=
  checked_block (a:=6649) (n:=64) (by decide +kernel)
private theorem upper_6713 : Holds upperCheck 6713 6777 :=
  checked_block (a:=6713) (n:=64) (by decide +kernel)
private theorem upper_6777 : Holds upperCheck 6777 6841 :=
  checked_block (a:=6777) (n:=64) (by decide +kernel)
private theorem upper_6841 : Holds upperCheck 6841 6905 :=
  checked_block (a:=6841) (n:=64) (by decide +kernel)
private theorem upper_6905 : Holds upperCheck 6905 6969 :=
  checked_block (a:=6905) (n:=64) (by decide +kernel)
private theorem upper_6969 : Holds upperCheck 6969 7033 :=
  checked_block (a:=6969) (n:=64) (by decide +kernel)
private theorem upper_7033 : Holds upperCheck 7033 7097 :=
  checked_block (a:=7033) (n:=64) (by decide +kernel)
private theorem upper_7097 : Holds upperCheck 7097 7161 :=
  checked_block (a:=7097) (n:=64) (by decide +kernel)
private theorem upper_7161 : Holds upperCheck 7161 7225 :=
  checked_block (a:=7161) (n:=64) (by decide +kernel)
private theorem upper_7225 : Holds upperCheck 7225 7289 :=
  checked_block (a:=7225) (n:=64) (by decide +kernel)
private theorem upper_7289 : Holds upperCheck 7289 7353 :=
  checked_block (a:=7289) (n:=64) (by decide +kernel)
private theorem upper_7353 : Holds upperCheck 7353 7417 :=
  checked_block (a:=7353) (n:=64) (by decide +kernel)
private theorem upper_7417 : Holds upperCheck 7417 7481 :=
  checked_block (a:=7417) (n:=64) (by decide +kernel)
private theorem upper_7481 : Holds upperCheck 7481 7545 :=
  checked_block (a:=7481) (n:=64) (by decide +kernel)
private theorem upper_7545 : Holds upperCheck 7545 7609 :=
  checked_block (a:=7545) (n:=64) (by decide +kernel)
private theorem upper_7609 : Holds upperCheck 7609 7673 :=
  checked_block (a:=7609) (n:=64) (by decide +kernel)
private theorem upper_7673 : Holds upperCheck 7673 7737 :=
  checked_block (a:=7673) (n:=64) (by decide +kernel)
private theorem upper_7737 : Holds upperCheck 7737 7801 :=
  checked_block (a:=7737) (n:=64) (by decide +kernel)
private theorem upper_7801 : Holds upperCheck 7801 7865 :=
  checked_block (a:=7801) (n:=64) (by decide +kernel)
private theorem upper_7865 : Holds upperCheck 7865 7929 :=
  checked_block (a:=7865) (n:=64) (by decide +kernel)
private theorem upper_7929 : Holds upperCheck 7929 7993 :=
  checked_block (a:=7929) (n:=64) (by decide +kernel)
private theorem upper_7993 : Holds upperCheck 7993 8057 :=
  checked_block (a:=7993) (n:=64) (by decide +kernel)
private theorem upper_8057 : Holds upperCheck 8057 8121 :=
  checked_block (a:=8057) (n:=64) (by decide +kernel)
private theorem upper_8121 : Holds upperCheck 8121 8185 :=
  checked_block (a:=8121) (n:=64) (by decide +kernel)
private theorem upper_8185 : Holds upperCheck 8185 8249 :=
  checked_block (a:=8185) (n:=64) (by decide +kernel)
private theorem upper_8249 : Holds upperCheck 8249 8313 :=
  checked_block (a:=8249) (n:=64) (by decide +kernel)
private theorem upper_8313 : Holds upperCheck 8313 8377 :=
  checked_block (a:=8313) (n:=64) (by decide +kernel)
private theorem upper_8377 : Holds upperCheck 8377 8441 :=
  checked_block (a:=8377) (n:=64) (by decide +kernel)
private theorem upper_8441 : Holds upperCheck 8441 8505 :=
  checked_block (a:=8441) (n:=64) (by decide +kernel)
private theorem upper_8505 : Holds upperCheck 8505 8569 :=
  checked_block (a:=8505) (n:=64) (by decide +kernel)
private theorem upper_8569 : Holds upperCheck 8569 8633 :=
  checked_block (a:=8569) (n:=64) (by decide +kernel)
private theorem upper_8633 : Holds upperCheck 8633 8697 :=
  checked_block (a:=8633) (n:=64) (by decide +kernel)
private theorem upper_8697 : Holds upperCheck 8697 8761 :=
  checked_block (a:=8697) (n:=64) (by decide +kernel)
private theorem upper_8761 : Holds upperCheck 8761 8825 :=
  checked_block (a:=8761) (n:=64) (by decide +kernel)
private theorem upper_8825 : Holds upperCheck 8825 8889 :=
  checked_block (a:=8825) (n:=64) (by decide +kernel)
private theorem upper_8889 : Holds upperCheck 8889 8953 :=
  checked_block (a:=8889) (n:=64) (by decide +kernel)
private theorem upper_8953 : Holds upperCheck 8953 9017 :=
  checked_block (a:=8953) (n:=64) (by decide +kernel)
private theorem upper_9017 : Holds upperCheck 9017 9081 :=
  checked_block (a:=9017) (n:=64) (by decide +kernel)
private theorem upper_9081 : Holds upperCheck 9081 9145 :=
  checked_block (a:=9081) (n:=64) (by decide +kernel)
private theorem upper_9145 : Holds upperCheck 9145 9209 :=
  checked_block (a:=9145) (n:=64) (by decide +kernel)
private theorem upper_9209 : Holds upperCheck 9209 9273 :=
  checked_block (a:=9209) (n:=64) (by decide +kernel)
private theorem upper_9273 : Holds upperCheck 9273 9337 :=
  checked_block (a:=9273) (n:=64) (by decide +kernel)
private theorem upper_9337 : Holds upperCheck 9337 9401 :=
  checked_block (a:=9337) (n:=64) (by decide +kernel)
private theorem upper_9401 : Holds upperCheck 9401 9465 :=
  checked_block (a:=9401) (n:=64) (by decide +kernel)
private theorem upper_9465 : Holds upperCheck 9465 9529 :=
  checked_block (a:=9465) (n:=64) (by decide +kernel)
private theorem upper_9529 : Holds upperCheck 9529 9593 :=
  checked_block (a:=9529) (n:=64) (by decide +kernel)
private theorem upper_9593 : Holds upperCheck 9593 9657 :=
  checked_block (a:=9593) (n:=64) (by decide +kernel)
private theorem upper_9657 : Holds upperCheck 9657 9721 :=
  checked_block (a:=9657) (n:=64) (by decide +kernel)
private theorem upper_9721 : Holds upperCheck 9721 9785 :=
  checked_block (a:=9721) (n:=64) (by decide +kernel)
private theorem upper_9785 : Holds upperCheck 9785 9849 :=
  checked_block (a:=9785) (n:=64) (by decide +kernel)
private theorem upper_9849 : Holds upperCheck 9849 9913 :=
  checked_block (a:=9849) (n:=64) (by decide +kernel)
private theorem upper_9913 : Holds upperCheck 9913 9977 :=
  checked_block (a:=9913) (n:=64) (by decide +kernel)
private theorem upper_9977 : Holds upperCheck 9977 10041 :=
  checked_block (a:=9977) (n:=64) (by decide +kernel)
private theorem upper_10041 : Holds upperCheck 10041 10105 :=
  checked_block (a:=10041) (n:=64) (by decide +kernel)
private theorem upper_10105 : Holds upperCheck 10105 10169 :=
  checked_block (a:=10105) (n:=64) (by decide +kernel)
private theorem upper_10169 : Holds upperCheck 10169 10233 :=
  checked_block (a:=10169) (n:=64) (by decide +kernel)
private theorem upper_10233 : Holds upperCheck 10233 10297 :=
  checked_block (a:=10233) (n:=64) (by decide +kernel)
private theorem upper_10297 : Holds upperCheck 10297 10361 :=
  checked_block (a:=10297) (n:=64) (by decide +kernel)
private theorem upper_10361 : Holds upperCheck 10361 10425 :=
  checked_block (a:=10361) (n:=64) (by decide +kernel)
private theorem upper_10425 : Holds upperCheck 10425 10489 :=
  checked_block (a:=10425) (n:=64) (by decide +kernel)
private theorem upper_10489 : Holds upperCheck 10489 10553 :=
  checked_block (a:=10489) (n:=64) (by decide +kernel)
private theorem upper_10553 : Holds upperCheck 10553 10617 :=
  checked_block (a:=10553) (n:=64) (by decide +kernel)
private theorem upper_10617 : Holds upperCheck 10617 10681 :=
  checked_block (a:=10617) (n:=64) (by decide +kernel)
private theorem upper_10681 : Holds upperCheck 10681 10745 :=
  checked_block (a:=10681) (n:=64) (by decide +kernel)
private theorem upper_10745 : Holds upperCheck 10745 10809 :=
  checked_block (a:=10745) (n:=64) (by decide +kernel)
private theorem upper_10809 : Holds upperCheck 10809 10873 :=
  checked_block (a:=10809) (n:=64) (by decide +kernel)
private theorem upper_10873 : Holds upperCheck 10873 10937 :=
  checked_block (a:=10873) (n:=64) (by decide +kernel)
private theorem upper_10937 : Holds upperCheck 10937 11001 :=
  checked_block (a:=10937) (n:=64) (by decide +kernel)
private theorem upper_11001 : Holds upperCheck 11001 11008 :=
  checked_block (a:=11001) (n:=7) (by decide +kernel)

private theorem upperSpan : Holds upperCheck 2745 11008 :=
  (joined (joined (joined (joined (joined (joined (joined (joined upper_2745 upper_2809) (joined upper_2873 upper_2937)) (joined (joined upper_3001 upper_3065) (joined upper_3129 upper_3193))) (joined (joined (joined upper_3257 upper_3321) (joined upper_3385 upper_3449)) (joined (joined upper_3513 upper_3577) (joined upper_3641 upper_3705)))) (joined (joined (joined (joined upper_3769 upper_3833) (joined upper_3897 upper_3961)) (joined (joined upper_4025 upper_4089) (joined upper_4153 upper_4217))) (joined (joined (joined upper_4281 upper_4345) (joined upper_4409 upper_4473)) (joined (joined upper_4537 upper_4601) (joined upper_4665 upper_4729))))) (joined (joined (joined (joined (joined upper_4793 upper_4857) (joined upper_4921 upper_4985)) (joined (joined upper_5049 upper_5113) (joined upper_5177 upper_5241))) (joined (joined (joined upper_5305 upper_5369) (joined upper_5433 upper_5497)) (joined (joined upper_5561 upper_5625) (joined upper_5689 upper_5753)))) (joined (joined (joined (joined upper_5817 upper_5881) (joined upper_5945 upper_6009)) (joined (joined upper_6073 upper_6137) (joined upper_6201 upper_6265))) (joined (joined (joined upper_6329 upper_6393) (joined upper_6457 upper_6521)) (joined (joined upper_6585 upper_6649) (joined upper_6713 upper_6777)))))) (joined (joined (joined (joined (joined (joined upper_6841 upper_6905) (joined upper_6969 upper_7033)) (joined (joined upper_7097 upper_7161) (joined upper_7225 upper_7289))) (joined (joined (joined upper_7353 upper_7417) (joined upper_7481 upper_7545)) (joined (joined upper_7609 upper_7673) (joined upper_7737 upper_7801)))) (joined (joined (joined (joined upper_7865 upper_7929) (joined upper_7993 upper_8057)) (joined (joined upper_8121 upper_8185) (joined upper_8249 upper_8313))) (joined (joined (joined upper_8377 upper_8441) (joined upper_8505 upper_8569)) (joined (joined upper_8633 upper_8697) (joined upper_8761 upper_8825))))) (joined (joined (joined (joined (joined upper_8889 upper_8953) (joined upper_9017 upper_9081)) (joined (joined upper_9145 upper_9209) (joined upper_9273 upper_9337))) (joined (joined (joined upper_9401 upper_9465) (joined upper_9529 upper_9593)) (joined (joined upper_9657 upper_9721) (joined upper_9785 upper_9849)))) (joined (joined (joined (joined upper_9913 upper_9977) (joined upper_10041 upper_10105)) (joined (joined upper_10169 upper_10233) (joined upper_10297 upper_10361))) (joined (joined (joined upper_10425 upper_10489) (joined upper_10553 upper_10617)) (joined (joined upper_10681 upper_10745) (joined upper_10809 upper_10873))))))) (joined upper_10937 upper_11001))

private noncomputable def carryCheck : ℕ → Bool := (fun t => decide ((localStage.upperRow 12 t).Encloses (localStage.upperSelected 11 t)))

private theorem carry_2745 : Holds carryCheck 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)
private theorem carry_2809 : Holds carryCheck 2809 2873 :=
  checked_block (a:=2809) (n:=64) (by decide +kernel)
private theorem carry_2873 : Holds carryCheck 2873 2937 :=
  checked_block (a:=2873) (n:=64) (by decide +kernel)
private theorem carry_2937 : Holds carryCheck 2937 3001 :=
  checked_block (a:=2937) (n:=64) (by decide +kernel)
private theorem carry_3001 : Holds carryCheck 3001 3065 :=
  checked_block (a:=3001) (n:=64) (by decide +kernel)
private theorem carry_3065 : Holds carryCheck 3065 3129 :=
  checked_block (a:=3065) (n:=64) (by decide +kernel)
private theorem carry_3129 : Holds carryCheck 3129 3193 :=
  checked_block (a:=3129) (n:=64) (by decide +kernel)
private theorem carry_3193 : Holds carryCheck 3193 3257 :=
  checked_block (a:=3193) (n:=64) (by decide +kernel)
private theorem carry_3257 : Holds carryCheck 3257 3321 :=
  checked_block (a:=3257) (n:=64) (by decide +kernel)
private theorem carry_3321 : Holds carryCheck 3321 3385 :=
  checked_block (a:=3321) (n:=64) (by decide +kernel)
private theorem carry_3385 : Holds carryCheck 3385 3449 :=
  checked_block (a:=3385) (n:=64) (by decide +kernel)
private theorem carry_3449 : Holds carryCheck 3449 3513 :=
  checked_block (a:=3449) (n:=64) (by decide +kernel)
private theorem carry_3513 : Holds carryCheck 3513 3577 :=
  checked_block (a:=3513) (n:=64) (by decide +kernel)
private theorem carry_3577 : Holds carryCheck 3577 3641 :=
  checked_block (a:=3577) (n:=64) (by decide +kernel)
private theorem carry_3641 : Holds carryCheck 3641 3705 :=
  checked_block (a:=3641) (n:=64) (by decide +kernel)
private theorem carry_3705 : Holds carryCheck 3705 3769 :=
  checked_block (a:=3705) (n:=64) (by decide +kernel)
private theorem carry_3769 : Holds carryCheck 3769 3833 :=
  checked_block (a:=3769) (n:=64) (by decide +kernel)
private theorem carry_3833 : Holds carryCheck 3833 3897 :=
  checked_block (a:=3833) (n:=64) (by decide +kernel)
private theorem carry_3897 : Holds carryCheck 3897 3961 :=
  checked_block (a:=3897) (n:=64) (by decide +kernel)
private theorem carry_3961 : Holds carryCheck 3961 4025 :=
  checked_block (a:=3961) (n:=64) (by decide +kernel)
private theorem carry_4025 : Holds carryCheck 4025 4089 :=
  checked_block (a:=4025) (n:=64) (by decide +kernel)
private theorem carry_4089 : Holds carryCheck 4089 4153 :=
  checked_block (a:=4089) (n:=64) (by decide +kernel)
private theorem carry_4153 : Holds carryCheck 4153 4217 :=
  checked_block (a:=4153) (n:=64) (by decide +kernel)
private theorem carry_4217 : Holds carryCheck 4217 4281 :=
  checked_block (a:=4217) (n:=64) (by decide +kernel)
private theorem carry_4281 : Holds carryCheck 4281 4345 :=
  checked_block (a:=4281) (n:=64) (by decide +kernel)
private theorem carry_4345 : Holds carryCheck 4345 4409 :=
  checked_block (a:=4345) (n:=64) (by decide +kernel)
private theorem carry_4409 : Holds carryCheck 4409 4473 :=
  checked_block (a:=4409) (n:=64) (by decide +kernel)
private theorem carry_4473 : Holds carryCheck 4473 4537 :=
  checked_block (a:=4473) (n:=64) (by decide +kernel)
private theorem carry_4537 : Holds carryCheck 4537 4601 :=
  checked_block (a:=4537) (n:=64) (by decide +kernel)
private theorem carry_4601 : Holds carryCheck 4601 4665 :=
  checked_block (a:=4601) (n:=64) (by decide +kernel)
private theorem carry_4665 : Holds carryCheck 4665 4729 :=
  checked_block (a:=4665) (n:=64) (by decide +kernel)
private theorem carry_4729 : Holds carryCheck 4729 4793 :=
  checked_block (a:=4729) (n:=64) (by decide +kernel)
private theorem carry_4793 : Holds carryCheck 4793 4857 :=
  checked_block (a:=4793) (n:=64) (by decide +kernel)
private theorem carry_4857 : Holds carryCheck 4857 4921 :=
  checked_block (a:=4857) (n:=64) (by decide +kernel)
private theorem carry_4921 : Holds carryCheck 4921 4985 :=
  checked_block (a:=4921) (n:=64) (by decide +kernel)
private theorem carry_4985 : Holds carryCheck 4985 5049 :=
  checked_block (a:=4985) (n:=64) (by decide +kernel)
private theorem carry_5049 : Holds carryCheck 5049 5113 :=
  checked_block (a:=5049) (n:=64) (by decide +kernel)
private theorem carry_5113 : Holds carryCheck 5113 5177 :=
  checked_block (a:=5113) (n:=64) (by decide +kernel)
private theorem carry_5177 : Holds carryCheck 5177 5241 :=
  checked_block (a:=5177) (n:=64) (by decide +kernel)
private theorem carry_5241 : Holds carryCheck 5241 5305 :=
  checked_block (a:=5241) (n:=64) (by decide +kernel)
private theorem carry_5305 : Holds carryCheck 5305 5369 :=
  checked_block (a:=5305) (n:=64) (by decide +kernel)
private theorem carry_5369 : Holds carryCheck 5369 5433 :=
  checked_block (a:=5369) (n:=64) (by decide +kernel)
private theorem carry_5433 : Holds carryCheck 5433 5497 :=
  checked_block (a:=5433) (n:=64) (by decide +kernel)
private theorem carry_5497 : Holds carryCheck 5497 5561 :=
  checked_block (a:=5497) (n:=64) (by decide +kernel)
private theorem carry_5561 : Holds carryCheck 5561 5625 :=
  checked_block (a:=5561) (n:=64) (by decide +kernel)
private theorem carry_5625 : Holds carryCheck 5625 5689 :=
  checked_block (a:=5625) (n:=64) (by decide +kernel)
private theorem carry_5689 : Holds carryCheck 5689 5753 :=
  checked_block (a:=5689) (n:=64) (by decide +kernel)
private theorem carry_5753 : Holds carryCheck 5753 5817 :=
  checked_block (a:=5753) (n:=64) (by decide +kernel)
private theorem carry_5817 : Holds carryCheck 5817 5881 :=
  checked_block (a:=5817) (n:=64) (by decide +kernel)
private theorem carry_5881 : Holds carryCheck 5881 5945 :=
  checked_block (a:=5881) (n:=64) (by decide +kernel)
private theorem carry_5945 : Holds carryCheck 5945 6009 :=
  checked_block (a:=5945) (n:=64) (by decide +kernel)
private theorem carry_6009 : Holds carryCheck 6009 6073 :=
  checked_block (a:=6009) (n:=64) (by decide +kernel)
private theorem carry_6073 : Holds carryCheck 6073 6137 :=
  checked_block (a:=6073) (n:=64) (by decide +kernel)
private theorem carry_6137 : Holds carryCheck 6137 6201 :=
  checked_block (a:=6137) (n:=64) (by decide +kernel)
private theorem carry_6201 : Holds carryCheck 6201 6265 :=
  checked_block (a:=6201) (n:=64) (by decide +kernel)
private theorem carry_6265 : Holds carryCheck 6265 6329 :=
  checked_block (a:=6265) (n:=64) (by decide +kernel)
private theorem carry_6329 : Holds carryCheck 6329 6393 :=
  checked_block (a:=6329) (n:=64) (by decide +kernel)
private theorem carry_6393 : Holds carryCheck 6393 6457 :=
  checked_block (a:=6393) (n:=64) (by decide +kernel)
private theorem carry_6457 : Holds carryCheck 6457 6521 :=
  checked_block (a:=6457) (n:=64) (by decide +kernel)
private theorem carry_6521 : Holds carryCheck 6521 6585 :=
  checked_block (a:=6521) (n:=64) (by decide +kernel)
private theorem carry_6585 : Holds carryCheck 6585 6649 :=
  checked_block (a:=6585) (n:=64) (by decide +kernel)
private theorem carry_6649 : Holds carryCheck 6649 6713 :=
  checked_block (a:=6649) (n:=64) (by decide +kernel)
private theorem carry_6713 : Holds carryCheck 6713 6777 :=
  checked_block (a:=6713) (n:=64) (by decide +kernel)
private theorem carry_6777 : Holds carryCheck 6777 6841 :=
  checked_block (a:=6777) (n:=64) (by decide +kernel)
private theorem carry_6841 : Holds carryCheck 6841 6905 :=
  checked_block (a:=6841) (n:=64) (by decide +kernel)
private theorem carry_6905 : Holds carryCheck 6905 6969 :=
  checked_block (a:=6905) (n:=64) (by decide +kernel)
private theorem carry_6969 : Holds carryCheck 6969 7033 :=
  checked_block (a:=6969) (n:=64) (by decide +kernel)
private theorem carry_7033 : Holds carryCheck 7033 7097 :=
  checked_block (a:=7033) (n:=64) (by decide +kernel)
private theorem carry_7097 : Holds carryCheck 7097 7161 :=
  checked_block (a:=7097) (n:=64) (by decide +kernel)
private theorem carry_7161 : Holds carryCheck 7161 7225 :=
  checked_block (a:=7161) (n:=64) (by decide +kernel)
private theorem carry_7225 : Holds carryCheck 7225 7289 :=
  checked_block (a:=7225) (n:=64) (by decide +kernel)
private theorem carry_7289 : Holds carryCheck 7289 7353 :=
  checked_block (a:=7289) (n:=64) (by decide +kernel)
private theorem carry_7353 : Holds carryCheck 7353 7417 :=
  checked_block (a:=7353) (n:=64) (by decide +kernel)
private theorem carry_7417 : Holds carryCheck 7417 7481 :=
  checked_block (a:=7417) (n:=64) (by decide +kernel)
private theorem carry_7481 : Holds carryCheck 7481 7545 :=
  checked_block (a:=7481) (n:=64) (by decide +kernel)
private theorem carry_7545 : Holds carryCheck 7545 7609 :=
  checked_block (a:=7545) (n:=64) (by decide +kernel)
private theorem carry_7609 : Holds carryCheck 7609 7673 :=
  checked_block (a:=7609) (n:=64) (by decide +kernel)
private theorem carry_7673 : Holds carryCheck 7673 7737 :=
  checked_block (a:=7673) (n:=64) (by decide +kernel)
private theorem carry_7737 : Holds carryCheck 7737 7801 :=
  checked_block (a:=7737) (n:=64) (by decide +kernel)
private theorem carry_7801 : Holds carryCheck 7801 7865 :=
  checked_block (a:=7801) (n:=64) (by decide +kernel)
private theorem carry_7865 : Holds carryCheck 7865 7929 :=
  checked_block (a:=7865) (n:=64) (by decide +kernel)
private theorem carry_7929 : Holds carryCheck 7929 7993 :=
  checked_block (a:=7929) (n:=64) (by decide +kernel)
private theorem carry_7993 : Holds carryCheck 7993 8057 :=
  checked_block (a:=7993) (n:=64) (by decide +kernel)
private theorem carry_8057 : Holds carryCheck 8057 8121 :=
  checked_block (a:=8057) (n:=64) (by decide +kernel)
private theorem carry_8121 : Holds carryCheck 8121 8185 :=
  checked_block (a:=8121) (n:=64) (by decide +kernel)
private theorem carry_8185 : Holds carryCheck 8185 8249 :=
  checked_block (a:=8185) (n:=64) (by decide +kernel)
private theorem carry_8249 : Holds carryCheck 8249 8313 :=
  checked_block (a:=8249) (n:=64) (by decide +kernel)
private theorem carry_8313 : Holds carryCheck 8313 8377 :=
  checked_block (a:=8313) (n:=64) (by decide +kernel)
private theorem carry_8377 : Holds carryCheck 8377 8441 :=
  checked_block (a:=8377) (n:=64) (by decide +kernel)
private theorem carry_8441 : Holds carryCheck 8441 8505 :=
  checked_block (a:=8441) (n:=64) (by decide +kernel)
private theorem carry_8505 : Holds carryCheck 8505 8569 :=
  checked_block (a:=8505) (n:=64) (by decide +kernel)
private theorem carry_8569 : Holds carryCheck 8569 8633 :=
  checked_block (a:=8569) (n:=64) (by decide +kernel)
private theorem carry_8633 : Holds carryCheck 8633 8697 :=
  checked_block (a:=8633) (n:=64) (by decide +kernel)
private theorem carry_8697 : Holds carryCheck 8697 8761 :=
  checked_block (a:=8697) (n:=64) (by decide +kernel)
private theorem carry_8761 : Holds carryCheck 8761 8825 :=
  checked_block (a:=8761) (n:=64) (by decide +kernel)
private theorem carry_8825 : Holds carryCheck 8825 8889 :=
  checked_block (a:=8825) (n:=64) (by decide +kernel)
private theorem carry_8889 : Holds carryCheck 8889 8953 :=
  checked_block (a:=8889) (n:=64) (by decide +kernel)
private theorem carry_8953 : Holds carryCheck 8953 9017 :=
  checked_block (a:=8953) (n:=64) (by decide +kernel)
private theorem carry_9017 : Holds carryCheck 9017 9081 :=
  checked_block (a:=9017) (n:=64) (by decide +kernel)
private theorem carry_9081 : Holds carryCheck 9081 9145 :=
  checked_block (a:=9081) (n:=64) (by decide +kernel)
private theorem carry_9145 : Holds carryCheck 9145 9209 :=
  checked_block (a:=9145) (n:=64) (by decide +kernel)
private theorem carry_9209 : Holds carryCheck 9209 9273 :=
  checked_block (a:=9209) (n:=64) (by decide +kernel)
private theorem carry_9273 : Holds carryCheck 9273 9337 :=
  checked_block (a:=9273) (n:=64) (by decide +kernel)
private theorem carry_9337 : Holds carryCheck 9337 9401 :=
  checked_block (a:=9337) (n:=64) (by decide +kernel)
private theorem carry_9401 : Holds carryCheck 9401 9465 :=
  checked_block (a:=9401) (n:=64) (by decide +kernel)
private theorem carry_9465 : Holds carryCheck 9465 9529 :=
  checked_block (a:=9465) (n:=64) (by decide +kernel)
private theorem carry_9529 : Holds carryCheck 9529 9593 :=
  checked_block (a:=9529) (n:=64) (by decide +kernel)
private theorem carry_9593 : Holds carryCheck 9593 9657 :=
  checked_block (a:=9593) (n:=64) (by decide +kernel)
private theorem carry_9657 : Holds carryCheck 9657 9721 :=
  checked_block (a:=9657) (n:=64) (by decide +kernel)
private theorem carry_9721 : Holds carryCheck 9721 9785 :=
  checked_block (a:=9721) (n:=64) (by decide +kernel)
private theorem carry_9785 : Holds carryCheck 9785 9849 :=
  checked_block (a:=9785) (n:=64) (by decide +kernel)
private theorem carry_9849 : Holds carryCheck 9849 9913 :=
  checked_block (a:=9849) (n:=64) (by decide +kernel)
private theorem carry_9913 : Holds carryCheck 9913 9977 :=
  checked_block (a:=9913) (n:=64) (by decide +kernel)
private theorem carry_9977 : Holds carryCheck 9977 10041 :=
  checked_block (a:=9977) (n:=64) (by decide +kernel)
private theorem carry_10041 : Holds carryCheck 10041 10105 :=
  checked_block (a:=10041) (n:=64) (by decide +kernel)
private theorem carry_10105 : Holds carryCheck 10105 10169 :=
  checked_block (a:=10105) (n:=64) (by decide +kernel)
private theorem carry_10169 : Holds carryCheck 10169 10233 :=
  checked_block (a:=10169) (n:=64) (by decide +kernel)
private theorem carry_10233 : Holds carryCheck 10233 10297 :=
  checked_block (a:=10233) (n:=64) (by decide +kernel)
private theorem carry_10297 : Holds carryCheck 10297 10361 :=
  checked_block (a:=10297) (n:=64) (by decide +kernel)
private theorem carry_10361 : Holds carryCheck 10361 10425 :=
  checked_block (a:=10361) (n:=64) (by decide +kernel)
private theorem carry_10425 : Holds carryCheck 10425 10489 :=
  checked_block (a:=10425) (n:=64) (by decide +kernel)
private theorem carry_10489 : Holds carryCheck 10489 10553 :=
  checked_block (a:=10489) (n:=64) (by decide +kernel)
private theorem carry_10553 : Holds carryCheck 10553 10617 :=
  checked_block (a:=10553) (n:=64) (by decide +kernel)
private theorem carry_10617 : Holds carryCheck 10617 10681 :=
  checked_block (a:=10617) (n:=64) (by decide +kernel)
private theorem carry_10681 : Holds carryCheck 10681 10745 :=
  checked_block (a:=10681) (n:=64) (by decide +kernel)
private theorem carry_10745 : Holds carryCheck 10745 10809 :=
  checked_block (a:=10745) (n:=64) (by decide +kernel)
private theorem carry_10809 : Holds carryCheck 10809 10873 :=
  checked_block (a:=10809) (n:=64) (by decide +kernel)
private theorem carry_10873 : Holds carryCheck 10873 10937 :=
  checked_block (a:=10873) (n:=64) (by decide +kernel)
private theorem carry_10937 : Holds carryCheck 10937 11001 :=
  checked_block (a:=10937) (n:=64) (by decide +kernel)
private theorem carry_11001 : Holds carryCheck 11001 11008 :=
  checked_block (a:=11001) (n:=7) (by decide +kernel)

private theorem carrySpan : Holds carryCheck 2745 11008 :=
  (joined (joined (joined (joined (joined (joined (joined (joined carry_2745 carry_2809) (joined carry_2873 carry_2937)) (joined (joined carry_3001 carry_3065) (joined carry_3129 carry_3193))) (joined (joined (joined carry_3257 carry_3321) (joined carry_3385 carry_3449)) (joined (joined carry_3513 carry_3577) (joined carry_3641 carry_3705)))) (joined (joined (joined (joined carry_3769 carry_3833) (joined carry_3897 carry_3961)) (joined (joined carry_4025 carry_4089) (joined carry_4153 carry_4217))) (joined (joined (joined carry_4281 carry_4345) (joined carry_4409 carry_4473)) (joined (joined carry_4537 carry_4601) (joined carry_4665 carry_4729))))) (joined (joined (joined (joined (joined carry_4793 carry_4857) (joined carry_4921 carry_4985)) (joined (joined carry_5049 carry_5113) (joined carry_5177 carry_5241))) (joined (joined (joined carry_5305 carry_5369) (joined carry_5433 carry_5497)) (joined (joined carry_5561 carry_5625) (joined carry_5689 carry_5753)))) (joined (joined (joined (joined carry_5817 carry_5881) (joined carry_5945 carry_6009)) (joined (joined carry_6073 carry_6137) (joined carry_6201 carry_6265))) (joined (joined (joined carry_6329 carry_6393) (joined carry_6457 carry_6521)) (joined (joined carry_6585 carry_6649) (joined carry_6713 carry_6777)))))) (joined (joined (joined (joined (joined (joined carry_6841 carry_6905) (joined carry_6969 carry_7033)) (joined (joined carry_7097 carry_7161) (joined carry_7225 carry_7289))) (joined (joined (joined carry_7353 carry_7417) (joined carry_7481 carry_7545)) (joined (joined carry_7609 carry_7673) (joined carry_7737 carry_7801)))) (joined (joined (joined (joined carry_7865 carry_7929) (joined carry_7993 carry_8057)) (joined (joined carry_8121 carry_8185) (joined carry_8249 carry_8313))) (joined (joined (joined carry_8377 carry_8441) (joined carry_8505 carry_8569)) (joined (joined carry_8633 carry_8697) (joined carry_8761 carry_8825))))) (joined (joined (joined (joined (joined carry_8889 carry_8953) (joined carry_9017 carry_9081)) (joined (joined carry_9145 carry_9209) (joined carry_9273 carry_9337))) (joined (joined (joined carry_9401 carry_9465) (joined carry_9529 carry_9593)) (joined (joined carry_9657 carry_9721) (joined carry_9785 carry_9849)))) (joined (joined (joined (joined carry_9913 carry_9977) (joined carry_10041 carry_10105)) (joined (joined carry_10169 carry_10233) (joined carry_10297 carry_10361))) (joined (joined (joined carry_10425 carry_10489) (joined carry_10553 carry_10617)) (joined (joined carry_10681 carry_10745) (joined carry_10809 carry_10873))))))) (joined carry_10937 carry_11001))

theorem checkedLower11 {t : ℕ} (ht : 2187 ≤ t) (hu : t < 11520) :
    localStage.lowerCells 11 t = SuffixCell.prepend (fun k => 2*k)
      (localStage.lowerCost 11) (localStage.lowerHeight 11) t
      (localStage.lowerCells 11 (t+1)) := of_decide_eq_true (lowerSpan t ht hu)

theorem checkedUpper11 : CheckedSuffix (fun k => 2*k) (localStage.upperCost 11)
    (localStage.upperHeight 11) 2745 11008 600001 (localStage.upperCells 11) :=
  ⟨by decide +kernel, fun t ht hu => of_decide_eq_true (upperSpan t ht hu)⟩

theorem checkedCarry11 {t : ℕ} (ht : 2745 ≤ t) (hu : t < 11008) :
    (localStage.upperRow 12 t).Encloses (localStage.upperSelected 11 t) :=
  of_decide_eq_true (carrySpan t ht hu)

end TwinJacobsthal.Pass163
