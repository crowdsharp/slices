import TwinJacobsthal.Pass163Packed

namespace TwinJacobsthal.Pass163
open Pass161 Pass162
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private noncomputable def earlyCheck : ℕ → Bool := (fun t => decide ((seedRow t).cost ≤ storedSeed t))

private theorem early_1675 : Holds earlyCheck 1675 1739 :=
  checked_block (a:=1675) (n:=64) (by decide +kernel)
private theorem early_1739 : Holds earlyCheck 1739 1803 :=
  checked_block (a:=1739) (n:=64) (by decide +kernel)
private theorem early_1803 : Holds earlyCheck 1803 1867 :=
  checked_block (a:=1803) (n:=64) (by decide +kernel)
private theorem early_1867 : Holds earlyCheck 1867 1931 :=
  checked_block (a:=1867) (n:=64) (by decide +kernel)
private theorem early_1931 : Holds earlyCheck 1931 1995 :=
  checked_block (a:=1931) (n:=64) (by decide +kernel)
private theorem early_1995 : Holds earlyCheck 1995 2059 :=
  checked_block (a:=1995) (n:=64) (by decide +kernel)
private theorem early_2059 : Holds earlyCheck 2059 2123 :=
  checked_block (a:=2059) (n:=64) (by decide +kernel)
private theorem early_2123 : Holds earlyCheck 2123 2187 :=
  checked_block (a:=2123) (n:=64) (by decide +kernel)
private theorem early_2187 : Holds earlyCheck 2187 2251 :=
  checked_block (a:=2187) (n:=64) (by decide +kernel)
private theorem early_2251 : Holds earlyCheck 2251 2315 :=
  checked_block (a:=2251) (n:=64) (by decide +kernel)
private theorem early_2315 : Holds earlyCheck 2315 2379 :=
  checked_block (a:=2315) (n:=64) (by decide +kernel)
private theorem early_2379 : Holds earlyCheck 2379 2443 :=
  checked_block (a:=2379) (n:=64) (by decide +kernel)
private theorem early_2443 : Holds earlyCheck 2443 2507 :=
  checked_block (a:=2443) (n:=64) (by decide +kernel)
private theorem early_2507 : Holds earlyCheck 2507 2571 :=
  checked_block (a:=2507) (n:=64) (by decide +kernel)
private theorem early_2571 : Holds earlyCheck 2571 2635 :=
  checked_block (a:=2571) (n:=64) (by decide +kernel)
private theorem early_2635 : Holds earlyCheck 2635 2699 :=
  checked_block (a:=2635) (n:=64) (by decide +kernel)
private theorem early_2699 : Holds earlyCheck 2699 2745 :=
  checked_block (a:=2699) (n:=46) (by decide +kernel)

private theorem earlySpan : Holds earlyCheck 1675 2745 :=
  (joined (joined (joined (joined (joined early_1675 early_1739) (joined early_1803 early_1867)) (joined (joined early_1931 early_1995) (joined early_2059 early_2123))) (joined (joined (joined early_2187 early_2251) (joined early_2315 early_2379)) (joined (joined early_2443 early_2507) (joined early_2571 early_2635)))) early_2699)

private noncomputable def lateCheck : ℕ → Bool := (fun b => decide (max 1 (Pass153.highSeedCost b) ≤ packedGet 48 lateSeeds (b-171)))

private theorem late_171 : Holds lateCheck 171 235 :=
  checked_block (a:=171) (n:=64) (by decide +kernel)
private theorem late_235 : Holds lateCheck 235 299 :=
  checked_block (a:=235) (n:=64) (by decide +kernel)
private theorem late_299 : Holds lateCheck 299 363 :=
  checked_block (a:=299) (n:=64) (by decide +kernel)
private theorem late_363 : Holds lateCheck 363 427 :=
  checked_block (a:=363) (n:=64) (by decide +kernel)
private theorem late_427 : Holds lateCheck 427 491 :=
  checked_block (a:=427) (n:=64) (by decide +kernel)
private theorem late_491 : Holds lateCheck 491 555 :=
  checked_block (a:=491) (n:=64) (by decide +kernel)
private theorem late_555 : Holds lateCheck 555 619 :=
  checked_block (a:=555) (n:=64) (by decide +kernel)
private theorem late_619 : Holds lateCheck 619 683 :=
  checked_block (a:=619) (n:=64) (by decide +kernel)
private theorem late_683 : Holds lateCheck 683 747 :=
  checked_block (a:=683) (n:=64) (by decide +kernel)
private theorem late_747 : Holds lateCheck 747 811 :=
  checked_block (a:=747) (n:=64) (by decide +kernel)
private theorem late_811 : Holds lateCheck 811 875 :=
  checked_block (a:=811) (n:=64) (by decide +kernel)
private theorem late_875 : Holds lateCheck 875 939 :=
  checked_block (a:=875) (n:=64) (by decide +kernel)
private theorem late_939 : Holds lateCheck 939 976 :=
  checked_block (a:=939) (n:=37) (by decide +kernel)

private theorem lateSpan : Holds lateCheck 171 976 :=
  (joined (joined (joined (joined late_171 late_235) (joined late_299 late_363)) (joined (joined late_427 late_491) (joined late_555 late_619))) (joined (joined (joined late_683 late_747) (joined late_811 late_875)) late_939))

private def tailCheck : ℕ → Bool := (fun t => decide (sharedCell t = SuffixCell.prepend (fun k => 2*k)
  (fun k => storedSeed (k-512)) (fun _ => 2500000) t (sharedCell (t+1))))

private theorem tail_11520 : Holds tailCheck 11520 11584 :=
  checked_block (a:=11520) (n:=64) (by decide +kernel)
private theorem tail_11584 : Holds tailCheck 11584 11648 :=
  checked_block (a:=11584) (n:=64) (by decide +kernel)
private theorem tail_11648 : Holds tailCheck 11648 11712 :=
  checked_block (a:=11648) (n:=64) (by decide +kernel)
private theorem tail_11712 : Holds tailCheck 11712 11776 :=
  checked_block (a:=11712) (n:=64) (by decide +kernel)
private theorem tail_11776 : Holds tailCheck 11776 11840 :=
  checked_block (a:=11776) (n:=64) (by decide +kernel)
private theorem tail_11840 : Holds tailCheck 11840 11904 :=
  checked_block (a:=11840) (n:=64) (by decide +kernel)
private theorem tail_11904 : Holds tailCheck 11904 11968 :=
  checked_block (a:=11904) (n:=64) (by decide +kernel)
private theorem tail_11968 : Holds tailCheck 11968 12032 :=
  checked_block (a:=11968) (n:=64) (by decide +kernel)
private theorem tail_12032 : Holds tailCheck 12032 12096 :=
  checked_block (a:=12032) (n:=64) (by decide +kernel)
private theorem tail_12096 : Holds tailCheck 12096 12160 :=
  checked_block (a:=12096) (n:=64) (by decide +kernel)
private theorem tail_12160 : Holds tailCheck 12160 12224 :=
  checked_block (a:=12160) (n:=64) (by decide +kernel)
private theorem tail_12224 : Holds tailCheck 12224 12288 :=
  checked_block (a:=12224) (n:=64) (by decide +kernel)
private theorem tail_12288 : Holds tailCheck 12288 12352 :=
  checked_block (a:=12288) (n:=64) (by decide +kernel)
private theorem tail_12352 : Holds tailCheck 12352 12416 :=
  checked_block (a:=12352) (n:=64) (by decide +kernel)
private theorem tail_12416 : Holds tailCheck 12416 12480 :=
  checked_block (a:=12416) (n:=64) (by decide +kernel)
private theorem tail_12480 : Holds tailCheck 12480 12544 :=
  checked_block (a:=12480) (n:=64) (by decide +kernel)
private theorem tail_12544 : Holds tailCheck 12544 12608 :=
  checked_block (a:=12544) (n:=64) (by decide +kernel)
private theorem tail_12608 : Holds tailCheck 12608 12672 :=
  checked_block (a:=12608) (n:=64) (by decide +kernel)
private theorem tail_12672 : Holds tailCheck 12672 12736 :=
  checked_block (a:=12672) (n:=64) (by decide +kernel)
private theorem tail_12736 : Holds tailCheck 12736 12800 :=
  checked_block (a:=12736) (n:=64) (by decide +kernel)
private theorem tail_12800 : Holds tailCheck 12800 12864 :=
  checked_block (a:=12800) (n:=64) (by decide +kernel)
private theorem tail_12864 : Holds tailCheck 12864 12928 :=
  checked_block (a:=12864) (n:=64) (by decide +kernel)
private theorem tail_12928 : Holds tailCheck 12928 12992 :=
  checked_block (a:=12928) (n:=64) (by decide +kernel)
private theorem tail_12992 : Holds tailCheck 12992 13056 :=
  checked_block (a:=12992) (n:=64) (by decide +kernel)
private theorem tail_13056 : Holds tailCheck 13056 13120 :=
  checked_block (a:=13056) (n:=64) (by decide +kernel)
private theorem tail_13120 : Holds tailCheck 13120 13184 :=
  checked_block (a:=13120) (n:=64) (by decide +kernel)
private theorem tail_13184 : Holds tailCheck 13184 13248 :=
  checked_block (a:=13184) (n:=64) (by decide +kernel)
private theorem tail_13248 : Holds tailCheck 13248 13312 :=
  checked_block (a:=13248) (n:=64) (by decide +kernel)
private theorem tail_13312 : Holds tailCheck 13312 13376 :=
  checked_block (a:=13312) (n:=64) (by decide +kernel)
private theorem tail_13376 : Holds tailCheck 13376 13440 :=
  checked_block (a:=13376) (n:=64) (by decide +kernel)
private theorem tail_13440 : Holds tailCheck 13440 13504 :=
  checked_block (a:=13440) (n:=64) (by decide +kernel)
private theorem tail_13504 : Holds tailCheck 13504 13568 :=
  checked_block (a:=13504) (n:=64) (by decide +kernel)
private theorem tail_13568 : Holds tailCheck 13568 13632 :=
  checked_block (a:=13568) (n:=64) (by decide +kernel)
private theorem tail_13632 : Holds tailCheck 13632 13696 :=
  checked_block (a:=13632) (n:=64) (by decide +kernel)
private theorem tail_13696 : Holds tailCheck 13696 13760 :=
  checked_block (a:=13696) (n:=64) (by decide +kernel)
private theorem tail_13760 : Holds tailCheck 13760 13824 :=
  checked_block (a:=13760) (n:=64) (by decide +kernel)
private theorem tail_13824 : Holds tailCheck 13824 13888 :=
  checked_block (a:=13824) (n:=64) (by decide +kernel)
private theorem tail_13888 : Holds tailCheck 13888 13952 :=
  checked_block (a:=13888) (n:=64) (by decide +kernel)
private theorem tail_13952 : Holds tailCheck 13952 14016 :=
  checked_block (a:=13952) (n:=64) (by decide +kernel)
private theorem tail_14016 : Holds tailCheck 14016 14080 :=
  checked_block (a:=14016) (n:=64) (by decide +kernel)
private theorem tail_14080 : Holds tailCheck 14080 14144 :=
  checked_block (a:=14080) (n:=64) (by decide +kernel)
private theorem tail_14144 : Holds tailCheck 14144 14208 :=
  checked_block (a:=14144) (n:=64) (by decide +kernel)
private theorem tail_14208 : Holds tailCheck 14208 14272 :=
  checked_block (a:=14208) (n:=64) (by decide +kernel)
private theorem tail_14272 : Holds tailCheck 14272 14336 :=
  checked_block (a:=14272) (n:=64) (by decide +kernel)
private theorem tail_14336 : Holds tailCheck 14336 14400 :=
  checked_block (a:=14336) (n:=64) (by decide +kernel)
private theorem tail_14400 : Holds tailCheck 14400 14464 :=
  checked_block (a:=14400) (n:=64) (by decide +kernel)
private theorem tail_14464 : Holds tailCheck 14464 14528 :=
  checked_block (a:=14464) (n:=64) (by decide +kernel)
private theorem tail_14528 : Holds tailCheck 14528 14592 :=
  checked_block (a:=14528) (n:=64) (by decide +kernel)
private theorem tail_14592 : Holds tailCheck 14592 14656 :=
  checked_block (a:=14592) (n:=64) (by decide +kernel)
private theorem tail_14656 : Holds tailCheck 14656 14720 :=
  checked_block (a:=14656) (n:=64) (by decide +kernel)
private theorem tail_14720 : Holds tailCheck 14720 14784 :=
  checked_block (a:=14720) (n:=64) (by decide +kernel)
private theorem tail_14784 : Holds tailCheck 14784 14848 :=
  checked_block (a:=14784) (n:=64) (by decide +kernel)
private theorem tail_14848 : Holds tailCheck 14848 14912 :=
  checked_block (a:=14848) (n:=64) (by decide +kernel)
private theorem tail_14912 : Holds tailCheck 14912 14976 :=
  checked_block (a:=14912) (n:=64) (by decide +kernel)
private theorem tail_14976 : Holds tailCheck 14976 15040 :=
  checked_block (a:=14976) (n:=64) (by decide +kernel)
private theorem tail_15040 : Holds tailCheck 15040 15104 :=
  checked_block (a:=15040) (n:=64) (by decide +kernel)
private theorem tail_15104 : Holds tailCheck 15104 15168 :=
  checked_block (a:=15104) (n:=64) (by decide +kernel)
private theorem tail_15168 : Holds tailCheck 15168 15232 :=
  checked_block (a:=15168) (n:=64) (by decide +kernel)
private theorem tail_15232 : Holds tailCheck 15232 15296 :=
  checked_block (a:=15232) (n:=64) (by decide +kernel)
private theorem tail_15296 : Holds tailCheck 15296 15360 :=
  checked_block (a:=15296) (n:=64) (by decide +kernel)
private theorem tail_15360 : Holds tailCheck 15360 15424 :=
  checked_block (a:=15360) (n:=64) (by decide +kernel)
private theorem tail_15424 : Holds tailCheck 15424 15488 :=
  checked_block (a:=15424) (n:=64) (by decide +kernel)
private theorem tail_15488 : Holds tailCheck 15488 15552 :=
  checked_block (a:=15488) (n:=64) (by decide +kernel)
private theorem tail_15552 : Holds tailCheck 15552 15616 :=
  checked_block (a:=15552) (n:=64) (by decide +kernel)
private theorem tail_15616 : Holds tailCheck 15616 15680 :=
  checked_block (a:=15616) (n:=64) (by decide +kernel)
private theorem tail_15680 : Holds tailCheck 15680 15744 :=
  checked_block (a:=15680) (n:=64) (by decide +kernel)
private theorem tail_15744 : Holds tailCheck 15744 15808 :=
  checked_block (a:=15744) (n:=64) (by decide +kernel)
private theorem tail_15808 : Holds tailCheck 15808 15872 :=
  checked_block (a:=15808) (n:=64) (by decide +kernel)
private theorem tail_15872 : Holds tailCheck 15872 15936 :=
  checked_block (a:=15872) (n:=64) (by decide +kernel)
private theorem tail_15936 : Holds tailCheck 15936 16000 :=
  checked_block (a:=15936) (n:=64) (by decide +kernel)
private theorem tail_16000 : Holds tailCheck 16000 16064 :=
  checked_block (a:=16000) (n:=64) (by decide +kernel)
private theorem tail_16064 : Holds tailCheck 16064 16128 :=
  checked_block (a:=16064) (n:=64) (by decide +kernel)

private theorem tailSpan : Holds tailCheck 11520 16128 :=
  (joined (joined (joined (joined (joined (joined (joined tail_11520 tail_11584) (joined tail_11648 tail_11712)) (joined (joined tail_11776 tail_11840) (joined tail_11904 tail_11968))) (joined (joined (joined tail_12032 tail_12096) (joined tail_12160 tail_12224)) (joined (joined tail_12288 tail_12352) (joined tail_12416 tail_12480)))) (joined (joined (joined (joined tail_12544 tail_12608) (joined tail_12672 tail_12736)) (joined (joined tail_12800 tail_12864) (joined tail_12928 tail_12992))) (joined (joined (joined tail_13056 tail_13120) (joined tail_13184 tail_13248)) (joined (joined tail_13312 tail_13376) (joined tail_13440 tail_13504))))) (joined (joined (joined (joined (joined tail_13568 tail_13632) (joined tail_13696 tail_13760)) (joined (joined tail_13824 tail_13888) (joined tail_13952 tail_14016))) (joined (joined (joined tail_14080 tail_14144) (joined tail_14208 tail_14272)) (joined (joined tail_14336 tail_14400) (joined tail_14464 tail_14528)))) (joined (joined (joined (joined tail_14592 tail_14656) (joined tail_14720 tail_14784)) (joined (joined tail_14848 tail_14912) (joined tail_14976 tail_15040))) (joined (joined (joined tail_15104 tail_15168) (joined tail_15232 tail_15296)) (joined (joined tail_15360 tail_15424) (joined tail_15488 tail_15552)))))) (joined (joined (joined tail_15616 tail_15680) (joined tail_15744 tail_15808)) (joined (joined tail_15872 tail_15936) (joined tail_16000 tail_16064))))

theorem checked_seed {t : ℕ} (ht : 1675 ≤ t) (ht' : t < 15616) :
    (seedRow t).cost ≤ storedSeed t := by
  by_cases he : t < 2745
  · exact of_decide_eq_true (earlySpan t ht he)
  · have hb : 171 ≤ t/16 := by omega
    have hu : t/16 < 976 := by omega
    have h := of_decide_eq_true (lateSpan (t/16) hb hu)
    unfold seedRow fineSeedExcess storedSeed
    rw [if_neg (by omega : ¬2*t ≤ 5489),if_neg he,show 2*t/32=t/16 by omega]
    exact h

theorem checked_tail :
    CheckedSuffix (fun k => 2*k) (fun k => storedSeed (k-512)) (fun _ => 2500000)
      11520 16128 30001 sharedCell := by
  exact ⟨by decide +kernel, fun t ht hu => of_decide_eq_true (tailSpan t ht hu)⟩

end TwinJacobsthal.Pass163
