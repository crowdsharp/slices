import TwinJacobsthal.Pass210MertensCells
import TwinJacobsthal.Pass210Count00
import TwinJacobsthal.Pass210Batches22097152
import TwinJacobsthal.Pass210Batches23145728
import TwinJacobsthal.Pass210Batches24194304
import TwinJacobsthal.Pass210Batches25242880
import TwinJacobsthal.Pass210Count03
import TwinJacobsthal.Pass210Batches28388608
import TwinJacobsthal.Pass210Batches29437184
import TwinJacobsthal.Pass210Batches30485760
import TwinJacobsthal.Pass210Batches31534336
import TwinJacobsthal.Pass210Batches32582912
import TwinJacobsthal.Pass210Batches33631488
import TwinJacobsthal.Pass210Batches34680064
import TwinJacobsthal.Pass210Batches35728640
import TwinJacobsthal.Pass210Batches36777216
import TwinJacobsthal.Pass210Batches37825792
import TwinJacobsthal.Pass210Batches38874368
import TwinJacobsthal.Pass210Batches39922944
import TwinJacobsthal.Pass210Batches40971520
import TwinJacobsthal.Pass210Batches42020096
import TwinJacobsthal.Pass210Batches43068672
import TwinJacobsthal.Pass210Batches44117248
import TwinJacobsthal.Pass210Batches45165824
import TwinJacobsthal.Pass210Batches46214400
import TwinJacobsthal.Pass210Batches47262976
import TwinJacobsthal.Pass210Batches48311552
import TwinJacobsthal.Pass210Batches49360128
import TwinJacobsthal.Pass210Batches50408704
import TwinJacobsthal.Pass210Batches51457280
import TwinJacobsthal.Pass210Batches52505856
import TwinJacobsthal.Pass210Batches53554432
import TwinJacobsthal.Pass210Batches54603008
import TwinJacobsthal.Pass210Batches55651584
import TwinJacobsthal.Pass210Batches56700160
import TwinJacobsthal.Pass210Batches57748736
import TwinJacobsthal.Pass210Batches58797312
import TwinJacobsthal.Pass210Batches59845888
import TwinJacobsthal.Pass210Batches60894464
import TwinJacobsthal.Pass210Batches61943040
import TwinJacobsthal.Pass210Batches62991616
import TwinJacobsthal.Pass210Batches64040192
import TwinJacobsthal.Pass210Batches65088768
import TwinJacobsthal.Pass210Batches66137344
import TwinJacobsthal.Pass210Batches67185920
import TwinJacobsthal.Pass210Batches68234496
import TwinJacobsthal.Pass210Batches69283072
import TwinJacobsthal.Pass210Batches70331648
import TwinJacobsthal.Pass210Batches71380224
import TwinJacobsthal.Pass210Batches72428800
import TwinJacobsthal.Pass210Batches73477376
import TwinJacobsthal.Pass210Batches74525952
import TwinJacobsthal.Pass210Batches75574528
import TwinJacobsthal.Pass210Batches76623104
import TwinJacobsthal.Pass210Batches77671680
import TwinJacobsthal.Pass210Batches78720256
import TwinJacobsthal.Pass210Batches79768832
import TwinJacobsthal.Pass210Batches80817408
import TwinJacobsthal.Pass210Batches81865984
import TwinJacobsthal.Pass210Batches82914560
import TwinJacobsthal.Pass210Batches83963136
import TwinJacobsthal.Pass210Batches85011712
import TwinJacobsthal.Pass210Batches86060288
import TwinJacobsthal.Pass210Batches87108864
import TwinJacobsthal.Pass210Batches88157440
import TwinJacobsthal.Pass210Batches89206016
import TwinJacobsthal.Pass210Batches90254592
import TwinJacobsthal.Pass210Batches91303168
import TwinJacobsthal.Pass210Batches92351744
import TwinJacobsthal.Pass210Batches93400320
import TwinJacobsthal.Pass210Batches94448896

namespace TwinJacobsthal.Pass210
open Oppermann
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem bound_20000000 : mertensProduct 20000000≤(33397381610285149/10^18:ℚ) := by
  push_cast
  exact initial_mertens_bound

private theorem count_20000000 : 62256≤(primeWindow 20000000 21048576).card := by
  simpa only [Nat.cast_ofNat] using
    ((packed_prime_count_eq (a:=20000000) (depth:=17) (limit:=6000)
      (by decide) (by decide) (by decide) (by decide)).trans packed_count_20000000).ge

private theorem bound_21048576 : mertensProduct 21048576≤(33298747262493036/10^18:ℚ) :=
  advance_mertens_bound (a:=20000000) (b:=21048576) (c:=62256)
    (by decide) (by decide) count_20000000 bound_20000000 (by decide +kernel)

private theorem upper_cell_20000000 {z : ℝ} (hz : 20000000≤z) (hZ : z≤21048576) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=20000000) (b:=21048576) (d:=(33397381610285149/10^18:ℚ)) (U:=(1686234347/10^8:ℚ))
    (by decide) hz hZ bound_20000000 (dyadic_log_upper (k:=0) (m:=21048576) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem count_21048576 : 62120≤(primeWindow 21048576 22097152).card := by
  simpa only [Nat.cast_ofNat] using
    ((packed_prime_count_eq (a:=21048576) (depth:=17) (limit:=6000)
      (by decide) (by decide) (by decide) (by decide)).trans packed_count_21048576).ge

private theorem bound_22097152 : mertensProduct 22097152≤(33205268670342883/10^18:ℚ) :=
  advance_mertens_bound (a:=21048576) (b:=22097152) (c:=62120)
    (by decide) (by decide) count_21048576 bound_21048576 (by decide +kernel)

private theorem upper_cell_21048576 {z : ℝ} (hz : 21048576≤z) (hZ : z≤22097152) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=21048576) (b:=22097152) (d:=(33298747262493036/10^18:ℚ)) (U:=(1691095929/10^8:ℚ))
    (by decide) hz hZ bound_21048576 (dyadic_log_upper (k:=0) (m:=22097152) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_23145728 : mertensProduct 23145728≤(33116667571450511/10^18:ℚ) :=
  advance_mertens_bound (a:=22097152) (b:=23145728) (c:=61842)
    (by decide) (by decide) batch_count_22097152 bound_22097152 (by decide +kernel)

private theorem upper_cell_22097152 {z : ℝ} (hz : 22097152≤z) (hZ : z≤23145728) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=22097152) (b:=23145728) (d:=(33205268670342883/10^18:ℚ)) (U:=(1695732079/10^8:ℚ))
    (by decide) hz hZ bound_22097152 (dyadic_log_upper (k:=0) (m:=23145728) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_24194304 : mertensProduct 24194304≤(33032250566754109/10^18:ℚ) :=
  advance_mertens_bound (a:=23145728) (b:=24194304) (c:=61752)
    (by decide) (by decide) batch_count_23145728 bound_23145728 (by decide +kernel)

private theorem upper_cell_23145728 {z : ℝ} (hz : 23145728≤z) (hZ : z≤24194304) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=23145728) (b:=24194304) (d:=(33116667571450511/10^18:ℚ)) (U:=(1700162780/10^8:ℚ))
    (by decide) hz hZ bound_23145728 (dyadic_log_upper (k:=0) (m:=24194304) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_25242880 : mertensProduct 25242880≤(32951835874292985/10^18:ℚ) :=
  advance_mertens_bound (a:=24194304) (b:=25242880) (c:=61527)
    (by decide) (by decide) batch_count_24194304 bound_24194304 (by decide +kernel)

private theorem upper_cell_24194304 {z : ℝ} (hz : 24194304≤z) (hZ : z≤25242880) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=24194304) (b:=25242880) (d:=(33032250566754109/10^18:ℚ)) (U:=(1704405470/10^8:ℚ))
    (by decide) hz hZ bound_24194304 (dyadic_log_upper (k:=0) (m:=25242880) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_26291456 : mertensProduct 26291456≤(32874922585464364/10^18:ℚ) :=
  advance_mertens_bound (a:=25242880) (b:=26291456) (c:=61439)
    (by decide) (by decide) batch_count_25242880 bound_25242880 (by decide +kernel)

private theorem upper_cell_25242880 {z : ℝ} (hz : 25242880≤z) (hZ : z≤26291456) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=25242880) (b:=26291456) (d:=(32951835874292985/10^18:ℚ)) (U:=(1708475458/10^8:ℚ))
    (by decide) hz hZ bound_25242880 (dyadic_log_upper (k:=0) (m:=26291456) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem count_26291456 : 61352≤(primeWindow 26291456 27340032).card := by
  simpa only [Nat.cast_ofNat] using
    ((packed_prime_count_eq (a:=26291456) (depth:=17) (limit:=6000)
      (by decide) (by decide) (by decide) (by decide)).trans packed_count_26291456).ge

private theorem bound_27340032 : mertensProduct 27340032≤(32801232868816240/10^18:ℚ) :=
  advance_mertens_bound (a:=26291456) (b:=27340032) (c:=61352)
    (by decide) (by decide) count_26291456 bound_26291456 (by decide +kernel)

private theorem upper_cell_26291456 {z : ℝ} (hz : 26291456≤z) (hZ : z≤27340032) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=26291456) (b:=27340032) (d:=(32874922585464364/10^18:ℚ)) (U:=(1712386257/10^8:ℚ))
    (by decide) hz hZ bound_26291456 (dyadic_log_upper (k:=0) (m:=27340032) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem count_27340032 : 61195≤(primeWindow 27340032 28388608).card := by
  simpa only [Nat.cast_ofNat] using
    ((packed_prime_count_eq (a:=27340032) (depth:=17) (limit:=6000)
      (by decide) (by decide) (by decide) (by decide)).trans packed_count_27340032).ge

private theorem bound_28388608 : mertensProduct 28388608≤(32730602142751914/10^18:ℚ) :=
  advance_mertens_bound (a:=27340032) (b:=28388608) (c:=61195)
    (by decide) (by decide) count_27340032 bound_27340032 (by decide +kernel)

private theorem upper_cell_27340032 {z : ℝ} (hz : 27340032≤z) (hZ : z≤28388608) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=27340032) (b:=28388608) (d:=(32801232868816240/10^18:ℚ)) (U:=(1716149851/10^8:ℚ))
    (by decide) hz hZ bound_27340032 (dyadic_log_upper (k:=0) (m:=28388608) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_29437184 : mertensProduct 29437184≤(32662889928943465/10^18:ℚ) :=
  advance_mertens_bound (a:=28388608) (b:=29437184) (c:=60962)
    (by decide) (by decide) batch_count_28388608 bound_28388608 (by decide +kernel)

private theorem upper_cell_28388608 {z : ℝ} (hz : 28388608≤z) (hZ : z≤29437184) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=28388608) (b:=29437184) (d:=(32730602142751914/10^18:ℚ)) (U:=(1719776923/10^8:ℚ))
    (by decide) hz hZ bound_28388608 (dyadic_log_upper (k:=0) (m:=29437184) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_30485760 : mertensProduct 30485760≤(32597555181813068/10^18:ℚ) :=
  advance_mertens_bound (a:=29437184) (b:=30485760) (c:=61041)
    (by decide) (by decide) batch_count_29437184 bound_29437184 (by decide +kernel)

private theorem upper_cell_29437184 {z : ℝ} (hz : 29437184≤z) (hZ : z≤30485760) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=29437184) (b:=30485760) (d:=(32662889928943465/10^18:ℚ)) (U:=(1723277034/10^8:ℚ))
    (by decide) hz hZ bound_29437184 (dyadic_log_upper (k:=0) (m:=30485760) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_31534336 : mertensProduct 31534336≤(32534874154680325/10^18:ℚ) :=
  advance_mertens_bound (a:=30485760) (b:=31534336) (c:=60695)
    (by decide) (by decide) batch_count_30485760 bound_30485760 (by decide +kernel)

private theorem upper_cell_30485760 {z : ℝ} (hz : 30485760≤z) (hZ : z≤31534336) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=30485760) (b:=31534336) (d:=(32597555181813068/10^18:ℚ)) (U:=(1726658776/10^8:ℚ))
    (by decide) hz hZ bound_30485760 (dyadic_log_upper (k:=0) (m:=31534336) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_32582912 : mertensProduct 32582912≤(32474257313187246/10^18:ℚ) :=
  advance_mertens_bound (a:=31534336) (b:=32582912) (c:=60763)
    (by decide) (by decide) batch_count_31534336 bound_31534336 (by decide +kernel)

private theorem upper_cell_31534336 {z : ℝ} (hz : 31534336≤z) (hZ : z≤32582912) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=31534336) (b:=32582912) (d:=(32534874154680325/10^18:ℚ)) (U:=(1729929901/10^8:ℚ))
    (by decide) hz hZ bound_31534336 (dyadic_log_upper (k:=0) (m:=32582912) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_33631488 : mertensProduct 33631488≤(32415831851949457/10^18:ℚ) :=
  advance_mertens_bound (a:=32582912) (b:=33631488) (c:=60562)
    (by decide) (by decide) batch_count_32582912 bound_32582912 (by decide +kernel)

private theorem upper_cell_32582912 {z : ℝ} (hz : 32582912≤z) (hZ : z≤33631488) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=32582912) (b:=33631488) (d:=(32474257313187246/10^18:ℚ)) (U:=(1733097333/10^8:ℚ))
    (by decide) hz hZ bound_32582912 (dyadic_log_upper (k:=1) (m:=16815744) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_34680064 : mertensProduct 34680064≤(32359607365064558/10^18:ℚ) :=
  advance_mertens_bound (a:=33631488) (b:=34680064) (c:=60204)
    (by decide) (by decide) batch_count_33631488 bound_33631488 (by decide +kernel)

private theorem upper_cell_33631488 {z : ℝ} (hz : 33631488≤z) (hZ : z≤34680064) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=33631488) (b:=34680064) (d:=(32415831851949457/10^18:ℚ)) (U:=(1736167556/10^8:ℚ))
    (by decide) hz hZ bound_33631488 (dyadic_log_upper (k:=1) (m:=17340032) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_35728640 : mertensProduct 35728640≤(32305006890677231/10^18:ℚ) :=
  advance_mertens_bound (a:=34680064) (b:=35728640) (c:=60336)
    (by decide) (by decide) batch_count_34680064 bound_34680064 (by decide +kernel)

private theorem upper_cell_34680064 {z : ℝ} (hz : 34680064≤z) (hZ : z≤35728640) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=34680064) (b:=35728640) (d:=(32359607365064558/10^18:ℚ)) (U:=(1739146317/10^8:ℚ))
    (by decide) hz hZ bound_34680064 (dyadic_log_upper (k:=1) (m:=17864320) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_36777216 : mertensProduct 36777216≤(32252119788907279/10^18:ℚ) :=
  advance_mertens_bound (a:=35728640) (b:=36777216) (c:=60258)
    (by decide) (by decide) batch_count_35728640 bound_35728640 (by decide +kernel)

private theorem upper_cell_35728640 {z : ℝ} (hz : 35728640≤z) (hZ : z≤36777216) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=35728640) (b:=36777216) (d:=(32305006890677231/10^18:ℚ)) (U:=(1742038909/10^8:ℚ))
    (by decide) hz hZ bound_35728640 (dyadic_log_upper (k:=1) (m:=18388608) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_37825792 : mertensProduct 37825792≤(32200912895034956/10^18:ℚ) :=
  advance_mertens_bound (a:=36777216) (b:=37825792) (c:=60104)
    (by decide) (by decide) batch_count_36777216 bound_36777216 (by decide +kernel)

private theorem upper_cell_36777216 {z : ℝ} (hz : 36777216≤z) (hZ : z≤37825792) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=36777216) (b:=37825792) (d:=(32252119788907279/10^18:ℚ)) (U:=(1744850176/10^8:ℚ))
    (by decide) hz hZ bound_36777216 (dyadic_log_upper (k:=1) (m:=18912896) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_38874368 : mertensProduct 38874368≤(32151075948102659/10^18:ℚ) :=
  advance_mertens_bound (a:=37825792) (b:=38874368) (c:=60212)
    (by decide) (by decide) batch_count_37825792 bound_37825792 (by decide +kernel)

private theorem upper_cell_37825792 {z : ℝ} (hz : 37825792≤z) (hZ : z≤38874368) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=37825792) (b:=38874368) (d:=(32200912895034956/10^18:ℚ)) (U:=(1747584568/10^8:ℚ))
    (by decide) hz hZ bound_37825792 (dyadic_log_upper (k:=1) (m:=19437184) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_39922944 : mertensProduct 39922944≤(32102729839655409/10^18:ℚ) :=
  advance_mertens_bound (a:=38874368) (b:=39922944) (c:=60078)
    (by decide) (by decide) batch_count_38874368 bound_38874368 (by decide +kernel)

private theorem upper_cell_38874368 {z : ℝ} (hz : 38874368≤z) (hZ : z≤39922944) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=38874368) (b:=39922944) (d:=(32151075948102659/10^18:ℚ)) (U:=(1750246176/10^8:ℚ))
    (by decide) hz hZ bound_38874368 (dyadic_log_upper (k:=1) (m:=19961472) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_40971520 : mertensProduct 40971520≤(32055903003454179/10^18:ℚ) :=
  advance_mertens_bound (a:=39922944) (b:=40971520) (c:=59807)
    (by decide) (by decide) batch_count_39922944 bound_39922944 (by decide +kernel)

private theorem upper_cell_39922944 {z : ℝ} (hz : 39922944≤z) (hZ : z≤40971520) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=39922944) (b:=40971520) (d:=(32102729839655409/10^18:ℚ)) (U:=(1752838775/10^8:ℚ))
    (by decide) hz hZ bound_39922944 (dyadic_log_upper (k:=1) (m:=20485760) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_42020096 : mertensProduct 42020096≤(32010421680993002/10^18:ℚ) :=
  advance_mertens_bound (a:=40971520) (b:=42020096) (c:=59661)
    (by decide) (by decide) batch_count_40971520 bound_40971520 (by decide +kernel)

private theorem upper_cell_40971520 {z : ℝ} (hz : 40971520≤z) (hZ : z≤42020096) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=40971520) (b:=42020096) (d:=(32055903003454179/10^18:ℚ)) (U:=(1755365854/10^8:ℚ))
    (by decide) hz hZ bound_40971520 (dyadic_log_upper (k:=1) (m:=21010048) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_43068672 : mertensProduct 43068672≤(31966132874953192/10^18:ℚ) :=
  advance_mertens_bound (a:=42020096) (b:=43068672) (c:=59630)
    (by decide) (by decide) batch_count_42020096 bound_42020096 (by decide +kernel)

private theorem upper_cell_42020096 {z : ℝ} (hz : 42020096≤z) (hZ : z≤43068672) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=42020096) (b:=43068672) (d:=(32010421680993002/10^18:ℚ)) (U:=(1757830643/10^8:ℚ))
    (by decide) hz hZ bound_42020096 (dyadic_log_upper (k:=1) (m:=21534336) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_44117248 : mertensProduct 44117248≤(31922975369047309/10^18:ℚ) :=
  advance_mertens_bound (a:=43068672) (b:=44117248) (c:=59603)
    (by decide) (by decide) batch_count_43068672 bound_43068672 (by decide +kernel)

private theorem upper_cell_43068672 {z : ℝ} (hz : 43068672≤z) (hZ : z≤44117248) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=43068672) (b:=44117248) (d:=(31966132874953192/10^18:ℚ)) (U:=(1760236138/10^8:ℚ))
    (by decide) hz hZ bound_43068672 (dyadic_log_upper (k:=1) (m:=22058624) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_45165824 : mertensProduct 45165824≤(31880893713903192/10^18:ℚ) :=
  advance_mertens_bound (a:=44117248) (b:=45165824) (c:=59578)
    (by decide) (by decide) batch_count_44117248 bound_44117248 (by decide +kernel)

private theorem upper_cell_44117248 {z : ℝ} (hz : 44117248≤z) (hZ : z≤45165824) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=44117248) (b:=45165824) (d:=(31922975369047309/10^18:ℚ)) (U:=(1762585126/10^8:ℚ))
    (by decide) hz hZ bound_44117248 (dyadic_log_upper (k:=1) (m:=22582912) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_46214400 : mertensProduct 46214400≤(31839795662242953/10^18:ℚ) :=
  advance_mertens_bound (a:=45165824) (b:=46214400) (c:=59614)
    (by decide) (by decide) batch_count_45165824 bound_45165824 (by decide +kernel)

private theorem upper_cell_45165824 {z : ℝ} (hz : 45165824≤z) (hZ : z≤46214400) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=45165824) (b:=46214400) (d:=(31880893713903192/10^18:ℚ)) (U:=(1764880200/10^8:ℚ))
    (by decide) hz hZ bound_45165824 (dyadic_log_upper (k:=1) (m:=23107200) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_47262976 : mertensProduct 47262976≤(31799853069614255/10^18:ℚ) :=
  advance_mertens_bound (a:=46214400) (b:=47262976) (c:=59328)
    (by decide) (by decide) batch_count_46214400 bound_46214400 (by decide +kernel)

private theorem upper_cell_46214400 {z : ℝ} (hz : 46214400≤z) (hZ : z≤47262976) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=46214400) (b:=47262976) (d:=(31839795662242953/10^18:ℚ)) (U:=(1767123780/10^8:ℚ))
    (by decide) hz hZ bound_46214400 (dyadic_log_upper (k:=1) (m:=23631488) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_48311552 : mertensProduct 48311552≤(31760937658148823/10^18:ℚ) :=
  advance_mertens_bound (a:=47262976) (b:=48311552) (c:=59158)
    (by decide) (by decide) batch_count_47262976 bound_47262976 (by decide +kernel)

private theorem upper_cell_47262976 {z : ℝ} (hz : 47262976≤z) (hZ : z≤48311552) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=47262976) (b:=48311552) (d:=(31799853069614255/10^18:ℚ)) (U:=(1769318127/10^8:ℚ))
    (by decide) hz hZ bound_47262976 (dyadic_log_upper (k:=1) (m:=24155776) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_49360128 : mertensProduct 49360128≤(31722858425115270/10^18:ℚ) :=
  advance_mertens_bound (a:=48311552) (b:=49360128) (c:=59215)
    (by decide) (by decide) batch_count_48311552 bound_48311552 (by decide +kernel)

private theorem upper_cell_48311552 {z : ℝ} (hz : 48311552≤z) (hZ : z≤49360128) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=48311552) (b:=49360128) (d:=(31760937658148823/10^18:ℚ)) (U:=(1771465354/10^8:ℚ))
    (by decide) hz hZ bound_48311552 (dyadic_log_upper (k:=1) (m:=24680064) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_50408704 : mertensProduct 50408704≤(31685609250816830/10^18:ℚ) :=
  advance_mertens_bound (a:=49360128) (b:=50408704) (c:=59225)
    (by decide) (by decide) batch_count_49360128 bound_49360128 (by decide +kernel)

private theorem upper_cell_49360128 {z : ℝ} (hz : 49360128≤z) (hZ : z≤50408704) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=49360128) (b:=50408704) (d:=(31722858425115270/10^18:ℚ)) (U:=(1773567442/10^8:ℚ))
    (by decide) hz hZ bound_49360128 (dyadic_log_upper (k:=1) (m:=25204352) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_51457280 : mertensProduct 51457280≤(31649229192058064/10^18:ℚ) :=
  advance_mertens_bound (a:=50408704) (b:=51457280) (c:=59115)
    (by decide) (by decide) batch_count_50408704 bound_50408704 (by decide +kernel)

private theorem upper_cell_50408704 {z : ℝ} (hz : 50408704≤z) (hZ : z≤51457280) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=50408704) (b:=51457280) (d:=(31685609250816830/10^18:ℚ)) (U:=(1775626251/10^8:ℚ))
    (by decide) hz hZ bound_50408704 (dyadic_log_upper (k:=1) (m:=25728640) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_52505856 : mertensProduct 52505856≤(31613675801379436/10^18:ℚ) :=
  advance_mertens_bound (a:=51457280) (b:=52505856) (c:=59016)
    (by decide) (by decide) batch_count_51457280 bound_51457280 (by decide +kernel)

private theorem upper_cell_51457280 {z : ℝ} (hz : 51457280≤z) (hZ : z≤52505856) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=51457280) (b:=52505856) (d:=(31649229192058064/10^18:ℚ)) (U:=(1777643527/10^8:ℚ))
    (by decide) hz hZ bound_51457280 (dyadic_log_upper (k:=1) (m:=26252928) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_53554432 : mertensProduct 53554432≤(31578914503732061/10^18:ℚ) :=
  advance_mertens_bound (a:=52505856) (b:=53554432) (c:=58919)
    (by decide) (by decide) batch_count_52505856 bound_52505856 (by decide +kernel)

private theorem upper_cell_52505856 {z : ℝ} (hz : 52505856≤z) (hZ : z≤53554432) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=52505856) (b:=53554432) (d:=(31613675801379436/10^18:ℚ)) (U:=(1779620912/10^8:ℚ))
    (by decide) hz hZ bound_52505856 (dyadic_log_upper (k:=1) (m:=26777216) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_54603008 : mertensProduct 54603008≤(31544935291125834/10^18:ℚ) :=
  advance_mertens_bound (a:=53554432) (b:=54603008) (c:=58785)
    (by decide) (by decide) batch_count_53554432 bound_53554432 (by decide +kernel)

private theorem upper_cell_53554432 {z : ℝ} (hz : 53554432≤z) (hZ : z≤54603008) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=53554432) (b:=54603008) (d:=(31578914503732061/10^18:ℚ)) (U:=(1781559954/10^8:ℚ))
    (by decide) hz hZ bound_53554432 (dyadic_log_upper (k:=1) (m:=27301504) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_55651584 : mertensProduct 55651584≤(31511634674297113/10^18:ℚ) :=
  advance_mertens_bound (a:=54603008) (b:=55651584) (c:=58780)
    (by decide) (by decide) batch_count_54603008 bound_54603008 (by decide +kernel)

private theorem upper_cell_54603008 {z : ℝ} (hz : 54603008≤z) (hZ : z≤55651584) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=54603008) (b:=55651584) (d:=(31544935291125834/10^18:ℚ)) (U:=(1783462111/10^8:ℚ))
    (by decide) hz hZ bound_54603008 (dyadic_log_upper (k:=1) (m:=27825792) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_56700160 : mertensProduct 56700160≤(31478919681172415/10^18:ℚ) :=
  advance_mertens_bound (a:=55651584) (b:=56700160) (c:=58896)
    (by decide) (by decide) batch_count_55651584 bound_55651584 (by decide +kernel)

private theorem upper_cell_55651584 {z : ℝ} (hz : 55651584≤z) (hZ : z≤56700160) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=55651584) (b:=56700160) (d:=(31511634674297113/10^18:ℚ)) (U:=(1785328761/10^8:ℚ))
    (by decide) hz hZ bound_55651584 (dyadic_log_upper (k:=1) (m:=28350080) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_57748736 : mertensProduct 57748736≤(31446932498343424/10^18:ℚ) :=
  advance_mertens_bound (a:=56700160) (b:=57748736) (c:=58711)
    (by decide) (by decide) batch_count_56700160 bound_56700160 (by decide +kernel)

private theorem upper_cell_56700160 {z : ℝ} (hz : 56700160≤z) (hZ : z≤57748736) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=56700160) (b:=57748736) (d:=(31478919681172415/10^18:ℚ)) (U:=(1787161204/10^8:ℚ))
    (by decide) hz hZ bound_56700160 (dyadic_log_upper (k:=1) (m:=28874368) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_58797312 : mertensProduct 58797312≤(31415574121079215/10^18:ℚ) :=
  advance_mertens_bound (a:=57748736) (b:=58797312) (c:=58661)
    (by decide) (by decide) batch_count_57748736 bound_57748736 (by decide +kernel)

private theorem upper_cell_57748736 {z : ℝ} (hz : 57748736≤z) (hZ : z≤58797312) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=57748736) (b:=58797312) (d:=(31446932498343424/10^18:ℚ)) (U:=(1788960674/10^8:ℚ))
    (by decide) hz hZ bound_57748736 (dyadic_log_upper (k:=1) (m:=29398656) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_59845888 : mertensProduct 59845888≤(31384858042301697/10^18:ℚ) :=
  advance_mertens_bound (a:=58797312) (b:=59845888) (c:=58542)
    (by decide) (by decide) batch_count_58797312 bound_58797312 (by decide +kernel)

private theorem upper_cell_58797312 {z : ℝ} (hz : 58797312≤z) (hZ : z≤59845888) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=58797312) (b:=59845888) (d:=(31415574121079215/10^18:ℚ)) (U:=(1790728334/10^8:ℚ))
    (by decide) hz hZ bound_58797312 (dyadic_log_upper (k:=1) (m:=29922944) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_60894464 : mertensProduct 60894464≤(31354684694789756/10^18:ℚ) :=
  advance_mertens_bound (a:=59845888) (b:=60894464) (c:=58572)
    (by decide) (by decide) batch_count_59845888 bound_59845888 (by decide +kernel)

private theorem upper_cell_59845888 {z : ℝ} (hz : 59845888≤z) (hZ : z≤60894464) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=59845888) (b:=60894464) (d:=(31384858042301697/10^18:ℚ)) (U:=(1792465292/10^8:ℚ))
    (by decide) hz hZ bound_59845888 (dyadic_log_upper (k:=1) (m:=30447232) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_61943040 : mertensProduct 61943040≤(31325179355511660/10^18:ℚ) :=
  advance_mertens_bound (a:=60894464) (b:=61943040) (c:=58317)
    (by decide) (by decide) batch_count_60894464 bound_60894464 (by decide +kernel)

private theorem upper_cell_60894464 {z : ℝ} (hz : 60894464≤z) (hZ : z≤61943040) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=60894464) (b:=61943040) (d:=(31354684694789756/10^18:ℚ)) (U:=(1794172595/10^8:ℚ))
    (by decide) hz hZ bound_60894464 (dyadic_log_upper (k:=1) (m:=30971520) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_62991616 : mertensProduct 62991616≤(31296143556590203/10^18:ℚ) :=
  advance_mertens_bound (a:=61943040) (b:=62991616) (c:=58415)
    (by decide) (by decide) batch_count_61943040 bound_61943040 (by decide +kernel)

private theorem upper_cell_61943040 {z : ℝ} (hz : 61943040≤z) (hZ : z≤62991616) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=61943040) (b:=62991616) (d:=(31325179355511660/10^18:ℚ)) (U:=(1795851241/10^8:ℚ))
    (by decide) hz hZ bound_61943040 (dyadic_log_upper (k:=1) (m:=31495808) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_64040192 : mertensProduct 64040192≤(31267596743473192/10^18:ℚ) :=
  advance_mertens_bound (a:=62991616) (b:=64040192) (c:=58441)
    (by decide) (by decide) batch_count_62991616 bound_62991616 (by decide +kernel)

private theorem upper_cell_62991616 {z : ℝ} (hz : 62991616≤z) (hZ : z≤64040192) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=62991616) (b:=64040192) (d:=(31296143556590203/10^18:ℚ)) (U:=(1797502176/10^8:ℚ))
    (by decide) hz hZ bound_62991616 (dyadic_log_upper (k:=1) (m:=32020096) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_65088768 : mertensProduct 65088768≤(31239647060048662/10^18:ℚ) :=
  advance_mertens_bound (a:=64040192) (b:=65088768) (c:=58208)
    (by decide) (by decide) batch_count_64040192 bound_64040192 (by decide +kernel)

private theorem upper_cell_64040192 {z : ℝ} (hz : 64040192≤z) (hZ : z≤65088768) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=64040192) (b:=65088768) (d:=(31267596743473192/10^18:ℚ)) (U:=(1799126302/10^8:ℚ))
    (by decide) hz hZ bound_64040192 (dyadic_log_upper (k:=1) (m:=32544384) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_66137344 : mertensProduct 66137344≤(31212133751009888/10^18:ℚ) :=
  advance_mertens_bound (a:=65088768) (b:=66137344) (c:=58274)
    (by decide) (by decide) batch_count_65088768 bound_65088768 (by decide +kernel)

private theorem upper_cell_65088768 {z : ℝ} (hz : 65088768≤z) (hZ : z≤66137344) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=65088768) (b:=66137344) (d:=(31239647060048662/10^18:ℚ)) (U:=(1800724477/10^8:ℚ))
    (by decide) hz hZ bound_65088768 (dyadic_log_upper (k:=1) (m:=33068672) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_67185920 : mertensProduct 67185920≤(31185070262385444/10^18:ℚ) :=
  advance_mertens_bound (a:=66137344) (b:=67185920) (c:=58281)
    (by decide) (by decide) batch_count_66137344 bound_66137344 (by decide +kernel)

private theorem upper_cell_66137344 {z : ℝ} (hz : 66137344≤z) (hZ : z≤67185920) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=66137344) (b:=67185920) (d:=(31212133751009888/10^18:ℚ)) (U:=(1802297426/10^8:ℚ))
    (by decide) hz hZ bound_66137344 (dyadic_log_upper (k:=2) (m:=16796480) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_68234496 : mertensProduct 68234496≤(31158446962972754/10^18:ℚ) :=
  advance_mertens_bound (a:=67185920) (b:=68234496) (c:=58278)
    (by decide) (by decide) batch_count_67185920 bound_67185920 (by decide +kernel)

private theorem upper_cell_67185920 {z : ℝ} (hz : 67185920≤z) (hZ : z≤68234496) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=67185920) (b:=68234496) (d:=(31185070262385444/10^18:ℚ)) (U:=(1803846081/10^8:ℚ))
    (by decide) hz hZ bound_67185920 (dyadic_log_upper (k:=2) (m:=17058624) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_69283072 : mertensProduct 69283072≤(31132407434076871/10^18:ℚ) :=
  advance_mertens_bound (a:=68234496) (b:=69283072) (c:=57925)
    (by decide) (by decide) batch_count_68234496 bound_68234496 (by decide +kernel)

private theorem upper_cell_68234496 {z : ℝ} (hz : 68234496≤z) (hZ : z≤69283072) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=68234496) (b:=69283072) (d:=(31158446962972754/10^18:ℚ)) (U:=(1805371117/10^8:ℚ))
    (by decide) hz hZ bound_68234496 (dyadic_log_upper (k:=2) (m:=17320768) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_70331648 : mertensProduct 70331648≤(31106663738865129/10^18:ℚ) :=
  advance_mertens_bound (a:=69283072) (b:=70331648) (c:=58182)
    (by decide) (by decide) batch_count_69283072 bound_69283072 (by decide +kernel)

private theorem upper_cell_69283072 {z : ℝ} (hz : 69283072≤z) (hZ : z≤70331648) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=69283072) (b:=70331648) (d:=(31132407434076871/10^18:ℚ)) (U:=(1806873245/10^8:ℚ))
    (by decide) hz hZ bound_69283072 (dyadic_log_upper (k:=2) (m:=17582912) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_71380224 : mertensProduct 71380224≤(31081416576814225/10^18:ℚ) :=
  advance_mertens_bound (a:=70331648) (b:=71380224) (c:=57958)
    (by decide) (by decide) batch_count_70331648 bound_70331648 (by decide +kernel)

private theorem upper_cell_70331648 {z : ℝ} (hz : 70331648≤z) (hZ : z≤71380224) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=70331648) (b:=71380224) (d:=(31106663738865129/10^18:ℚ)) (U:=(1808353142/10^8:ℚ))
    (by decide) hz hZ bound_70331648 (dyadic_log_upper (k:=2) (m:=17845056) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_72428800 : mertensProduct 72428800≤(31056491514498964/10^18:ℚ) :=
  advance_mertens_bound (a:=71380224) (b:=72428800) (c:=58106)
    (by decide) (by decide) batch_count_71380224 bound_71380224 (by decide +kernel)

private theorem upper_cell_71380224 {z : ℝ} (hz : 71380224≤z) (hZ : z≤72428800) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=71380224) (b:=72428800) (d:=(31081416576814225/10^18:ℚ)) (U:=(1809811457/10^8:ℚ))
    (by decide) hz hZ bound_71380224 (dyadic_log_upper (k:=2) (m:=18107200) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_73477376 : mertensProduct 73477376≤(31032060389208388/10^18:ℚ) :=
  advance_mertens_bound (a:=72428800) (b:=73477376) (c:=57825)
    (by decide) (by decide) batch_count_72428800 bound_72428800 (by decide +kernel)

private theorem upper_cell_72428800 {z : ℝ} (hz : 72428800≤z) (hZ : z≤73477376) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=72428800) (b:=73477376) (d:=(31056491514498964/10^18:ℚ)) (U:=(1811248811/10^8:ℚ))
    (by decide) hz hZ bound_72428800 (dyadic_log_upper (k:=2) (m:=18369344) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_74525952 : mertensProduct 74525952≤(31007995984638252/10^18:ℚ) :=
  advance_mertens_bound (a:=73477376) (b:=74525952) (c:=57815)
    (by decide) (by decide) batch_count_73477376 bound_73477376 (by decide +kernel)

private theorem upper_cell_73477376 {z : ℝ} (hz : 73477376≤z) (hZ : z≤74525952) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=73477376) (b:=74525952) (d:=(31032060389208388/10^18:ℚ)) (U:=(1812665798/10^8:ℚ))
    (by decide) hz hZ bound_73477376 (dyadic_log_upper (k:=2) (m:=18631488) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_75574528 : mertensProduct 75574528≤(30984247253281025/10^18:ℚ) :=
  advance_mertens_bound (a:=74525952) (b:=75574528) (c:=57904)
    (by decide) (by decide) batch_count_74525952 bound_74525952 (by decide +kernel)

private theorem upper_cell_74525952 {z : ℝ} (hz : 74525952≤z) (hZ : z≤75574528) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=74525952) (b:=75574528) (d:=(31007995984638252/10^18:ℚ)) (U:=(1814062986/10^8:ℚ))
    (by decide) hz hZ bound_74525952 (dyadic_log_upper (k:=2) (m:=18893632) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_76623104 : mertensProduct 76623104≤(30960908412229248/10^18:ℚ) :=
  advance_mertens_bound (a:=75574528) (b:=76623104) (c:=57738)
    (by decide) (by decide) batch_count_75574528 bound_75574528 (by decide +kernel)

private theorem upper_cell_75574528 {z : ℝ} (hz : 75574528≤z) (hZ : z≤76623104) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=75574528) (b:=76623104) (d:=(30984247253281025/10^18:ℚ)) (U:=(1815440921/10^8:ℚ))
    (by decide) hz hZ bound_75574528 (dyadic_log_upper (k:=2) (m:=19155776) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_77671680 : mertensProduct 77671680≤(30937931747320608/10^18:ℚ) :=
  advance_mertens_bound (a:=76623104) (b:=77671680) (c:=57663)
    (by decide) (by decide) batch_count_76623104 bound_76623104 (by decide +kernel)

private theorem upper_cell_76623104 {z : ℝ} (hz : 76623104≤z) (hZ : z≤77671680) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=76623104) (b:=77671680) (d:=(30960908412229248/10^18:ℚ)) (U:=(1816800128/10^8:ℚ))
    (by decide) hz hZ bound_76623104 (dyadic_log_upper (k:=2) (m:=19417920) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_78720256 : mertensProduct 78720256≤(30915287668374486/10^18:ℚ) :=
  advance_mertens_bound (a:=77671680) (b:=78720256) (c:=57638)
    (by decide) (by decide) batch_count_77671680 bound_77671680 (by decide +kernel)

private theorem upper_cell_77671680 {z : ℝ} (hz : 77671680≤z) (hZ : z≤78720256) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=77671680) (b:=78720256) (d:=(30937931747320608/10^18:ℚ)) (U:=(1818141107/10^8:ℚ))
    (by decide) hz hZ bound_77671680 (dyadic_log_upper (k:=2) (m:=19680064) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_79768832 : mertensProduct 79768832≤(30892968342170618/10^18:ℚ) :=
  advance_mertens_bound (a:=78720256) (b:=79768832) (c:=57610)
    (by decide) (by decide) batch_count_78720256 bound_78720256 (by decide +kernel)

private theorem upper_cell_78720256 {z : ℝ} (hz : 78720256≤z) (hZ : z≤79768832) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=78720256) (b:=79768832) (d:=(30915287668374486/10^18:ℚ)) (U:=(1819464341/10^8:ℚ))
    (by decide) hz hZ bound_78720256 (dyadic_log_upper (k:=2) (m:=19942208) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_80817408 : mertensProduct 80817408≤(30870948672437126/10^18:ℚ) :=
  advance_mertens_bound (a:=79768832) (b:=80817408) (c:=57625)
    (by decide) (by decide) batch_count_79768832 bound_79768832 (by decide +kernel)

private theorem upper_cell_79768832 {z : ℝ} (hz : 79768832≤z) (hZ : z≤80817408) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=79768832) (b:=80817408) (d:=(30892968342170618/10^18:ℚ)) (U:=(1820770295/10^8:ℚ))
    (by decide) hz hZ bound_79768832 (dyadic_log_upper (k:=2) (m:=20204352) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_81865984 : mertensProduct 81865984≤(30849191767253816/10^18:ℚ) :=
  advance_mertens_bound (a:=80817408) (b:=81865984) (c:=57717)
    (by decide) (by decide) batch_count_80817408 bound_80817408 (by decide +kernel)

private theorem upper_cell_80817408 {z : ℝ} (hz : 80817408≤z) (hZ : z≤81865984) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=80817408) (b:=81865984) (d:=(30870948672437126/10^18:ℚ)) (U:=(1822059413/10^8:ℚ))
    (by decide) hz hZ bound_80817408 (dyadic_log_upper (k:=2) (m:=20466496) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_82914560 : mertensProduct 82914560≤(30827772644512967/10^18:ℚ) :=
  advance_mertens_bound (a:=81865984) (b:=82914560) (c:=57589)
    (by decide) (by decide) batch_count_81865984 bound_81865984 (by decide +kernel)

private theorem upper_cell_81865984 {z : ℝ} (hz : 81865984≤z) (hZ : z≤82914560) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=81865984) (b:=82914560) (d:=(30849191767253816/10^18:ℚ)) (U:=(1823332124/10^8:ℚ))
    (by decide) hz hZ bound_81865984 (dyadic_log_upper (k:=2) (m:=20728640) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_83963136 : mertensProduct 83963136≤(30806667163312094/10^18:ℚ) :=
  advance_mertens_bound (a:=82914560) (b:=83963136) (c:=57503)
    (by decide) (by decide) batch_count_82914560 bound_82914560 (by decide +kernel)

private theorem upper_cell_82914560 {z : ℝ} (hz : 82914560≤z) (hZ : z≤83963136) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=82914560) (b:=83963136) (d:=(30827772644512967/10^18:ℚ)) (U:=(1824588841/10^8:ℚ))
    (by decide) hz hZ bound_82914560 (dyadic_log_upper (k:=2) (m:=20990784) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_85011712 : mertensProduct 85011712≤(30785931432544928/10^18:ℚ) :=
  advance_mertens_bound (a:=83963136) (b:=85011712) (c:=57240)
    (by decide) (by decide) batch_count_83963136 bound_83963136 (by decide +kernel)

private theorem upper_cell_83963136 {z : ℝ} (hz : 83963136≤z) (hZ : z≤85011712) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=83963136) (b:=85011712) (d:=(30806667163312094/10^18:ℚ)) (U:=(1825829960/10^8:ℚ))
    (by decide) hz hZ bound_83963136 (dyadic_log_upper (k:=2) (m:=21252928) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_86060288 : mertensProduct 86060288≤(30765401280368056/10^18:ℚ) :=
  advance_mertens_bound (a:=85011712) (b:=86060288) (c:=57410)
    (by decide) (by decide) batch_count_85011712 bound_85011712 (by decide +kernel)

private theorem upper_cell_85011712 {z : ℝ} (hz : 85011712≤z) (hZ : z≤86060288) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=85011712) (b:=86060288) (d:=(30785931432544928/10^18:ℚ)) (U:=(1827055864/10^8:ℚ))
    (by decide) hz hZ bound_85011712 (dyadic_log_upper (k:=2) (m:=21515072) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_87108864 : mertensProduct 87108864≤(30745145823329841/10^18:ℚ) :=
  advance_mertens_bound (a:=86060288) (b:=87108864) (c:=57370)
    (by decide) (by decide) batch_count_86060288 bound_86060288 (by decide +kernel)

private theorem upper_cell_86060288 {z : ℝ} (hz : 86060288≤z) (hZ : z≤87108864) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=86060288) (b:=87108864) (d:=(30765401280368056/10^18:ℚ)) (U:=(1828266921/10^8:ℚ))
    (by decide) hz hZ bound_86060288 (dyadic_log_upper (k:=2) (m:=21777216) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_88157440 : mertensProduct 88157440≤(30725171924346551/10^18:ℚ) :=
  advance_mertens_bound (a:=87108864) (b:=88157440) (c:=57291)
    (by decide) (by decide) batch_count_87108864 bound_87108864 (by decide +kernel)

private theorem upper_cell_87108864 {z : ℝ} (hz : 87108864≤z) (hZ : z≤88157440) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=87108864) (b:=88157440) (d:=(30745145823329841/10^18:ℚ)) (U:=(1829463487/10^8:ℚ))
    (by decide) hz hZ bound_87108864 (dyadic_log_upper (k:=2) (m:=22039360) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_89206016 : mertensProduct 89206016≤(30705414923266982/10^18:ℚ) :=
  advance_mertens_bound (a:=88157440) (b:=89206016) (c:=57380)
    (by decide) (by decide) batch_count_88157440 bound_88157440 (by decide +kernel)

private theorem upper_cell_88157440 {z : ℝ} (hz : 88157440≤z) (hZ : z≤89206016) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=88157440) (b:=89206016) (d:=(30725171924346551/10^18:ℚ)) (U:=(1830645904/10^8:ℚ))
    (by decide) hz hZ bound_88157440 (dyadic_log_upper (k:=2) (m:=22301504) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_90254592 : mertensProduct 90254592≤(30685989700473112/10^18:ℚ) :=
  advance_mertens_bound (a:=89206016) (b:=90254592) (c:=57116)
    (by decide) (by decide) batch_count_89206016 bound_89206016 (by decide +kernel)

private theorem upper_cell_89206016 {z : ℝ} (hz : 89206016≤z) (hZ : z≤90254592) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=89206016) (b:=90254592) (d:=(30705414923266982/10^18:ℚ)) (U:=(1831814504/10^8:ℚ))
    (by decide) hz hZ bound_89206016 (dyadic_log_upper (k:=2) (m:=22563648) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_91303168 : mertensProduct 91303168≤(30666718699117502/10^18:ℚ) :=
  advance_mertens_bound (a:=90254592) (b:=91303168) (c:=57357)
    (by decide) (by decide) batch_count_90254592 bound_90254592 (by decide +kernel)

private theorem upper_cell_90254592 {z : ℝ} (hz : 90254592≤z) (hZ : z≤91303168) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=90254592) (b:=91303168) (d:=(30685989700473112/10^18:ℚ)) (U:=(1832969605/10^8:ℚ))
    (by decide) hz hZ bound_90254592 (dyadic_log_upper (k:=2) (m:=22825792) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_92351744 : mertensProduct 92351744≤(30647778621976392/10^18:ℚ) :=
  advance_mertens_bound (a:=91303168) (b:=92351744) (c:=57055)
    (by decide) (by decide) batch_count_91303168 bound_91303168 (by decide +kernel)

private theorem upper_cell_91303168 {z : ℝ} (hz : 91303168≤z) (hZ : z≤92351744) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=91303168) (b:=92351744) (d:=(30666718699117502/10^18:ℚ)) (U:=(1834111515/10^8:ℚ))
    (by decide) hz hZ bound_91303168 (dyadic_log_upper (k:=2) (m:=23087936) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_93400320 : mertensProduct 93400320≤(30629031198892771/10^18:ℚ) :=
  advance_mertens_bound (a:=92351744) (b:=93400320) (c:=57151)
    (by decide) (by decide) batch_count_92351744 bound_92351744 (by decide +kernel)

private theorem upper_cell_92351744 {z : ℝ} (hz : 92351744≤z) (hZ : z≤93400320) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=92351744) (b:=93400320) (d:=(30647778621976392/10^18:ℚ)) (U:=(1835240533/10^8:ℚ))
    (by decide) hz hZ bound_92351744 (dyadic_log_upper (k:=2) (m:=23350080) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_94448896 : mertensProduct 94448896≤(30610531384556929/10^18:ℚ) :=
  advance_mertens_bound (a:=93400320) (b:=94448896) (c:=57064)
    (by decide) (by decide) batch_count_93400320 bound_93400320 (by decide +kernel)

private theorem upper_cell_93400320 {z : ℝ} (hz : 93400320≤z) (hZ : z≤94448896) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=93400320) (b:=94448896) (d:=(30629031198892771/10^18:ℚ)) (U:=(1836356947/10^8:ℚ))
    (by decide) hz hZ bound_93400320 (dyadic_log_upper (k:=2) (m:=23612224) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_95497472 : mertensProduct 95497472≤(30592179700081093/10^18:ℚ) :=
  advance_mertens_bound (a:=94448896) (b:=95497472) (c:=57270)
    (by decide) (by decide) batch_count_94448896 bound_94448896 (by decide +kernel)

private theorem upper_cell_94448896 {z : ℝ} (hz : 94448896≤z) (hZ : z≤95497472) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=94448896) (b:=95497472) (d:=(30610531384556929/10^18:ℚ)) (U:=(1837461034/10^8:ℚ))
    (by decide) hz hZ bound_94448896 (dyadic_log_upper (k:=2) (m:=23874368) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

/-- Lower bound on the complete prime count covered by the verified cells. -/
theorem verified_prime_count :
    4246230≤(primeWindow 20000000 95497472).card :=
  ((join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (20000000:ℕ)≤21048576 ∧ 62256≤(primeWindow 20000000 21048576).card from ⟨by decide,count_20000000⟩)
      (show (21048576:ℕ)≤22097152 ∧ 62120≤(primeWindow 21048576 22097152).card from ⟨by decide,count_21048576⟩))
      (join_prime_count_bounds (show (22097152:ℕ)≤23145728 ∧ 61842≤(primeWindow 22097152 23145728).card from ⟨by decide,batch_count_22097152⟩)
      (show (23145728:ℕ)≤24194304 ∧ 61752≤(primeWindow 23145728 24194304).card from ⟨by decide,batch_count_23145728⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (24194304:ℕ)≤25242880 ∧ 61527≤(primeWindow 24194304 25242880).card from ⟨by decide,batch_count_24194304⟩)
      (show (25242880:ℕ)≤26291456 ∧ 61439≤(primeWindow 25242880 26291456).card from ⟨by decide,batch_count_25242880⟩))
      (join_prime_count_bounds (show (26291456:ℕ)≤27340032 ∧ 61352≤(primeWindow 26291456 27340032).card from ⟨by decide,count_26291456⟩)
      (join_prime_count_bounds (show (27340032:ℕ)≤28388608 ∧ 61195≤(primeWindow 27340032 28388608).card from ⟨by decide,count_27340032⟩)
      (show (28388608:ℕ)≤29437184 ∧ 60962≤(primeWindow 28388608 29437184).card from ⟨by decide,batch_count_28388608⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (29437184:ℕ)≤30485760 ∧ 61041≤(primeWindow 29437184 30485760).card from ⟨by decide,batch_count_29437184⟩)
      (show (30485760:ℕ)≤31534336 ∧ 60695≤(primeWindow 30485760 31534336).card from ⟨by decide,batch_count_30485760⟩))
      (join_prime_count_bounds (show (31534336:ℕ)≤32582912 ∧ 60763≤(primeWindow 31534336 32582912).card from ⟨by decide,batch_count_31534336⟩)
      (show (32582912:ℕ)≤33631488 ∧ 60562≤(primeWindow 32582912 33631488).card from ⟨by decide,batch_count_32582912⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (33631488:ℕ)≤34680064 ∧ 60204≤(primeWindow 33631488 34680064).card from ⟨by decide,batch_count_33631488⟩)
      (show (34680064:ℕ)≤35728640 ∧ 60336≤(primeWindow 34680064 35728640).card from ⟨by decide,batch_count_34680064⟩))
      (join_prime_count_bounds (show (35728640:ℕ)≤36777216 ∧ 60258≤(primeWindow 35728640 36777216).card from ⟨by decide,batch_count_35728640⟩)
      (join_prime_count_bounds (show (36777216:ℕ)≤37825792 ∧ 60104≤(primeWindow 36777216 37825792).card from ⟨by decide,batch_count_36777216⟩)
      (show (37825792:ℕ)≤38874368 ∧ 60212≤(primeWindow 37825792 38874368).card from ⟨by decide,batch_count_37825792⟩))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (38874368:ℕ)≤39922944 ∧ 60078≤(primeWindow 38874368 39922944).card from ⟨by decide,batch_count_38874368⟩)
      (show (39922944:ℕ)≤40971520 ∧ 59807≤(primeWindow 39922944 40971520).card from ⟨by decide,batch_count_39922944⟩))
      (join_prime_count_bounds (show (40971520:ℕ)≤42020096 ∧ 59661≤(primeWindow 40971520 42020096).card from ⟨by decide,batch_count_40971520⟩)
      (show (42020096:ℕ)≤43068672 ∧ 59630≤(primeWindow 42020096 43068672).card from ⟨by decide,batch_count_42020096⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (43068672:ℕ)≤44117248 ∧ 59603≤(primeWindow 43068672 44117248).card from ⟨by decide,batch_count_43068672⟩)
      (show (44117248:ℕ)≤45165824 ∧ 59578≤(primeWindow 44117248 45165824).card from ⟨by decide,batch_count_44117248⟩))
      (join_prime_count_bounds (show (45165824:ℕ)≤46214400 ∧ 59614≤(primeWindow 45165824 46214400).card from ⟨by decide,batch_count_45165824⟩)
      (join_prime_count_bounds (show (46214400:ℕ)≤47262976 ∧ 59328≤(primeWindow 46214400 47262976).card from ⟨by decide,batch_count_46214400⟩)
      (show (47262976:ℕ)≤48311552 ∧ 59158≤(primeWindow 47262976 48311552).card from ⟨by decide,batch_count_47262976⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (48311552:ℕ)≤49360128 ∧ 59215≤(primeWindow 48311552 49360128).card from ⟨by decide,batch_count_48311552⟩)
      (show (49360128:ℕ)≤50408704 ∧ 59225≤(primeWindow 49360128 50408704).card from ⟨by decide,batch_count_49360128⟩))
      (join_prime_count_bounds (show (50408704:ℕ)≤51457280 ∧ 59115≤(primeWindow 50408704 51457280).card from ⟨by decide,batch_count_50408704⟩)
      (show (51457280:ℕ)≤52505856 ∧ 59016≤(primeWindow 51457280 52505856).card from ⟨by decide,batch_count_51457280⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (52505856:ℕ)≤53554432 ∧ 58919≤(primeWindow 52505856 53554432).card from ⟨by decide,batch_count_52505856⟩)
      (show (53554432:ℕ)≤54603008 ∧ 58785≤(primeWindow 53554432 54603008).card from ⟨by decide,batch_count_53554432⟩))
      (join_prime_count_bounds (show (54603008:ℕ)≤55651584 ∧ 58780≤(primeWindow 54603008 55651584).card from ⟨by decide,batch_count_54603008⟩)
      (join_prime_count_bounds (show (55651584:ℕ)≤56700160 ∧ 58896≤(primeWindow 55651584 56700160).card from ⟨by decide,batch_count_55651584⟩)
      (show (56700160:ℕ)≤57748736 ∧ 58711≤(primeWindow 56700160 57748736).card from ⟨by decide,batch_count_56700160⟩)))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (57748736:ℕ)≤58797312 ∧ 58661≤(primeWindow 57748736 58797312).card from ⟨by decide,batch_count_57748736⟩)
      (show (58797312:ℕ)≤59845888 ∧ 58542≤(primeWindow 58797312 59845888).card from ⟨by decide,batch_count_58797312⟩))
      (join_prime_count_bounds (show (59845888:ℕ)≤60894464 ∧ 58572≤(primeWindow 59845888 60894464).card from ⟨by decide,batch_count_59845888⟩)
      (show (60894464:ℕ)≤61943040 ∧ 58317≤(primeWindow 60894464 61943040).card from ⟨by decide,batch_count_60894464⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (61943040:ℕ)≤62991616 ∧ 58415≤(primeWindow 61943040 62991616).card from ⟨by decide,batch_count_61943040⟩)
      (show (62991616:ℕ)≤64040192 ∧ 58441≤(primeWindow 62991616 64040192).card from ⟨by decide,batch_count_62991616⟩))
      (join_prime_count_bounds (show (64040192:ℕ)≤65088768 ∧ 58208≤(primeWindow 64040192 65088768).card from ⟨by decide,batch_count_64040192⟩)
      (join_prime_count_bounds (show (65088768:ℕ)≤66137344 ∧ 58274≤(primeWindow 65088768 66137344).card from ⟨by decide,batch_count_65088768⟩)
      (show (66137344:ℕ)≤67185920 ∧ 58281≤(primeWindow 66137344 67185920).card from ⟨by decide,batch_count_66137344⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (67185920:ℕ)≤68234496 ∧ 58278≤(primeWindow 67185920 68234496).card from ⟨by decide,batch_count_67185920⟩)
      (show (68234496:ℕ)≤69283072 ∧ 57925≤(primeWindow 68234496 69283072).card from ⟨by decide,batch_count_68234496⟩))
      (join_prime_count_bounds (show (69283072:ℕ)≤70331648 ∧ 58182≤(primeWindow 69283072 70331648).card from ⟨by decide,batch_count_69283072⟩)
      (show (70331648:ℕ)≤71380224 ∧ 57958≤(primeWindow 70331648 71380224).card from ⟨by decide,batch_count_70331648⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (71380224:ℕ)≤72428800 ∧ 58106≤(primeWindow 71380224 72428800).card from ⟨by decide,batch_count_71380224⟩)
      (show (72428800:ℕ)≤73477376 ∧ 57825≤(primeWindow 72428800 73477376).card from ⟨by decide,batch_count_72428800⟩))
      (join_prime_count_bounds (show (73477376:ℕ)≤74525952 ∧ 57815≤(primeWindow 73477376 74525952).card from ⟨by decide,batch_count_73477376⟩)
      (join_prime_count_bounds (show (74525952:ℕ)≤75574528 ∧ 57904≤(primeWindow 74525952 75574528).card from ⟨by decide,batch_count_74525952⟩)
      (show (75574528:ℕ)≤76623104 ∧ 57738≤(primeWindow 75574528 76623104).card from ⟨by decide,batch_count_75574528⟩))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (76623104:ℕ)≤77671680 ∧ 57663≤(primeWindow 76623104 77671680).card from ⟨by decide,batch_count_76623104⟩)
      (show (77671680:ℕ)≤78720256 ∧ 57638≤(primeWindow 77671680 78720256).card from ⟨by decide,batch_count_77671680⟩))
      (join_prime_count_bounds (show (78720256:ℕ)≤79768832 ∧ 57610≤(primeWindow 78720256 79768832).card from ⟨by decide,batch_count_78720256⟩)
      (show (79768832:ℕ)≤80817408 ∧ 57625≤(primeWindow 79768832 80817408).card from ⟨by decide,batch_count_79768832⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (80817408:ℕ)≤81865984 ∧ 57717≤(primeWindow 80817408 81865984).card from ⟨by decide,batch_count_80817408⟩)
      (show (81865984:ℕ)≤82914560 ∧ 57589≤(primeWindow 81865984 82914560).card from ⟨by decide,batch_count_81865984⟩))
      (join_prime_count_bounds (show (82914560:ℕ)≤83963136 ∧ 57503≤(primeWindow 82914560 83963136).card from ⟨by decide,batch_count_82914560⟩)
      (join_prime_count_bounds (show (83963136:ℕ)≤85011712 ∧ 57240≤(primeWindow 83963136 85011712).card from ⟨by decide,batch_count_83963136⟩)
      (show (85011712:ℕ)≤86060288 ∧ 57410≤(primeWindow 85011712 86060288).card from ⟨by decide,batch_count_85011712⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (86060288:ℕ)≤87108864 ∧ 57370≤(primeWindow 86060288 87108864).card from ⟨by decide,batch_count_86060288⟩)
      (show (87108864:ℕ)≤88157440 ∧ 57291≤(primeWindow 87108864 88157440).card from ⟨by decide,batch_count_87108864⟩))
      (join_prime_count_bounds (show (88157440:ℕ)≤89206016 ∧ 57380≤(primeWindow 88157440 89206016).card from ⟨by decide,batch_count_88157440⟩)
      (show (89206016:ℕ)≤90254592 ∧ 57116≤(primeWindow 89206016 90254592).card from ⟨by decide,batch_count_89206016⟩)))
      (join_prime_count_bounds (join_prime_count_bounds (show (90254592:ℕ)≤91303168 ∧ 57357≤(primeWindow 90254592 91303168).card from ⟨by decide,batch_count_90254592⟩)
      (show (91303168:ℕ)≤92351744 ∧ 57055≤(primeWindow 91303168 92351744).card from ⟨by decide,batch_count_91303168⟩))
      (join_prime_count_bounds (show (92351744:ℕ)≤93400320 ∧ 57151≤(primeWindow 92351744 93400320).card from ⟨by decide,batch_count_92351744⟩)
      (join_prime_count_bounds (show (93400320:ℕ)≤94448896 ∧ 57064≤(primeWindow 93400320 94448896).card from ⟨by decide,batch_count_93400320⟩)
      (show (94448896:ℕ)≤95497472 ∧ 57270≤(primeWindow 94448896 95497472).card from ⟨by decide,batch_count_94448896⟩))))))))).2

private theorem covered_to_21048576 {z : ℝ} (hz : 20000000≤z) (hZ : z≤21048576) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  exact upper_cell_20000000 hz hZ

private theorem covered_to_22097152 {z : ℝ} (hz : 20000000≤z) (hZ : z≤22097152) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤21048576
  · exact covered_to_21048576 hz h
  · exact upper_cell_21048576 (le_of_not_ge h) hZ

private theorem covered_to_23145728 {z : ℝ} (hz : 20000000≤z) (hZ : z≤23145728) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤22097152
  · exact covered_to_22097152 hz h
  · exact upper_cell_22097152 (le_of_not_ge h) hZ

private theorem covered_to_24194304 {z : ℝ} (hz : 20000000≤z) (hZ : z≤24194304) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤23145728
  · exact covered_to_23145728 hz h
  · exact upper_cell_23145728 (le_of_not_ge h) hZ

private theorem covered_to_25242880 {z : ℝ} (hz : 20000000≤z) (hZ : z≤25242880) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤24194304
  · exact covered_to_24194304 hz h
  · exact upper_cell_24194304 (le_of_not_ge h) hZ

private theorem covered_to_26291456 {z : ℝ} (hz : 20000000≤z) (hZ : z≤26291456) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤25242880
  · exact covered_to_25242880 hz h
  · exact upper_cell_25242880 (le_of_not_ge h) hZ

private theorem covered_to_27340032 {z : ℝ} (hz : 20000000≤z) (hZ : z≤27340032) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤26291456
  · exact covered_to_26291456 hz h
  · exact upper_cell_26291456 (le_of_not_ge h) hZ

private theorem covered_to_28388608 {z : ℝ} (hz : 20000000≤z) (hZ : z≤28388608) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤27340032
  · exact covered_to_27340032 hz h
  · exact upper_cell_27340032 (le_of_not_ge h) hZ

private theorem covered_to_29437184 {z : ℝ} (hz : 20000000≤z) (hZ : z≤29437184) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤28388608
  · exact covered_to_28388608 hz h
  · exact upper_cell_28388608 (le_of_not_ge h) hZ

private theorem covered_to_30485760 {z : ℝ} (hz : 20000000≤z) (hZ : z≤30485760) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤29437184
  · exact covered_to_29437184 hz h
  · exact upper_cell_29437184 (le_of_not_ge h) hZ

private theorem covered_to_31534336 {z : ℝ} (hz : 20000000≤z) (hZ : z≤31534336) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤30485760
  · exact covered_to_30485760 hz h
  · exact upper_cell_30485760 (le_of_not_ge h) hZ

private theorem covered_to_32582912 {z : ℝ} (hz : 20000000≤z) (hZ : z≤32582912) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤31534336
  · exact covered_to_31534336 hz h
  · exact upper_cell_31534336 (le_of_not_ge h) hZ

private theorem covered_to_33631488 {z : ℝ} (hz : 20000000≤z) (hZ : z≤33631488) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤32582912
  · exact covered_to_32582912 hz h
  · exact upper_cell_32582912 (le_of_not_ge h) hZ

private theorem covered_to_34680064 {z : ℝ} (hz : 20000000≤z) (hZ : z≤34680064) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤33631488
  · exact covered_to_33631488 hz h
  · exact upper_cell_33631488 (le_of_not_ge h) hZ

private theorem covered_to_35728640 {z : ℝ} (hz : 20000000≤z) (hZ : z≤35728640) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤34680064
  · exact covered_to_34680064 hz h
  · exact upper_cell_34680064 (le_of_not_ge h) hZ

private theorem covered_to_36777216 {z : ℝ} (hz : 20000000≤z) (hZ : z≤36777216) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤35728640
  · exact covered_to_35728640 hz h
  · exact upper_cell_35728640 (le_of_not_ge h) hZ

private theorem covered_to_37825792 {z : ℝ} (hz : 20000000≤z) (hZ : z≤37825792) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤36777216
  · exact covered_to_36777216 hz h
  · exact upper_cell_36777216 (le_of_not_ge h) hZ

private theorem covered_to_38874368 {z : ℝ} (hz : 20000000≤z) (hZ : z≤38874368) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤37825792
  · exact covered_to_37825792 hz h
  · exact upper_cell_37825792 (le_of_not_ge h) hZ

private theorem covered_to_39922944 {z : ℝ} (hz : 20000000≤z) (hZ : z≤39922944) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤38874368
  · exact covered_to_38874368 hz h
  · exact upper_cell_38874368 (le_of_not_ge h) hZ

private theorem covered_to_40971520 {z : ℝ} (hz : 20000000≤z) (hZ : z≤40971520) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤39922944
  · exact covered_to_39922944 hz h
  · exact upper_cell_39922944 (le_of_not_ge h) hZ

private theorem covered_to_42020096 {z : ℝ} (hz : 20000000≤z) (hZ : z≤42020096) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤40971520
  · exact covered_to_40971520 hz h
  · exact upper_cell_40971520 (le_of_not_ge h) hZ

private theorem covered_to_43068672 {z : ℝ} (hz : 20000000≤z) (hZ : z≤43068672) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤42020096
  · exact covered_to_42020096 hz h
  · exact upper_cell_42020096 (le_of_not_ge h) hZ

private theorem covered_to_44117248 {z : ℝ} (hz : 20000000≤z) (hZ : z≤44117248) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤43068672
  · exact covered_to_43068672 hz h
  · exact upper_cell_43068672 (le_of_not_ge h) hZ

private theorem covered_to_45165824 {z : ℝ} (hz : 20000000≤z) (hZ : z≤45165824) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤44117248
  · exact covered_to_44117248 hz h
  · exact upper_cell_44117248 (le_of_not_ge h) hZ

private theorem covered_to_46214400 {z : ℝ} (hz : 20000000≤z) (hZ : z≤46214400) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤45165824
  · exact covered_to_45165824 hz h
  · exact upper_cell_45165824 (le_of_not_ge h) hZ

private theorem covered_to_47262976 {z : ℝ} (hz : 20000000≤z) (hZ : z≤47262976) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤46214400
  · exact covered_to_46214400 hz h
  · exact upper_cell_46214400 (le_of_not_ge h) hZ

private theorem covered_to_48311552 {z : ℝ} (hz : 20000000≤z) (hZ : z≤48311552) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤47262976
  · exact covered_to_47262976 hz h
  · exact upper_cell_47262976 (le_of_not_ge h) hZ

private theorem covered_to_49360128 {z : ℝ} (hz : 20000000≤z) (hZ : z≤49360128) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤48311552
  · exact covered_to_48311552 hz h
  · exact upper_cell_48311552 (le_of_not_ge h) hZ

private theorem covered_to_50408704 {z : ℝ} (hz : 20000000≤z) (hZ : z≤50408704) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤49360128
  · exact covered_to_49360128 hz h
  · exact upper_cell_49360128 (le_of_not_ge h) hZ

private theorem covered_to_51457280 {z : ℝ} (hz : 20000000≤z) (hZ : z≤51457280) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤50408704
  · exact covered_to_50408704 hz h
  · exact upper_cell_50408704 (le_of_not_ge h) hZ

private theorem covered_to_52505856 {z : ℝ} (hz : 20000000≤z) (hZ : z≤52505856) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤51457280
  · exact covered_to_51457280 hz h
  · exact upper_cell_51457280 (le_of_not_ge h) hZ

private theorem covered_to_53554432 {z : ℝ} (hz : 20000000≤z) (hZ : z≤53554432) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤52505856
  · exact covered_to_52505856 hz h
  · exact upper_cell_52505856 (le_of_not_ge h) hZ

private theorem covered_to_54603008 {z : ℝ} (hz : 20000000≤z) (hZ : z≤54603008) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤53554432
  · exact covered_to_53554432 hz h
  · exact upper_cell_53554432 (le_of_not_ge h) hZ

private theorem covered_to_55651584 {z : ℝ} (hz : 20000000≤z) (hZ : z≤55651584) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤54603008
  · exact covered_to_54603008 hz h
  · exact upper_cell_54603008 (le_of_not_ge h) hZ

private theorem covered_to_56700160 {z : ℝ} (hz : 20000000≤z) (hZ : z≤56700160) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤55651584
  · exact covered_to_55651584 hz h
  · exact upper_cell_55651584 (le_of_not_ge h) hZ

private theorem covered_to_57748736 {z : ℝ} (hz : 20000000≤z) (hZ : z≤57748736) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤56700160
  · exact covered_to_56700160 hz h
  · exact upper_cell_56700160 (le_of_not_ge h) hZ

private theorem covered_to_58797312 {z : ℝ} (hz : 20000000≤z) (hZ : z≤58797312) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤57748736
  · exact covered_to_57748736 hz h
  · exact upper_cell_57748736 (le_of_not_ge h) hZ

private theorem covered_to_59845888 {z : ℝ} (hz : 20000000≤z) (hZ : z≤59845888) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤58797312
  · exact covered_to_58797312 hz h
  · exact upper_cell_58797312 (le_of_not_ge h) hZ

private theorem covered_to_60894464 {z : ℝ} (hz : 20000000≤z) (hZ : z≤60894464) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤59845888
  · exact covered_to_59845888 hz h
  · exact upper_cell_59845888 (le_of_not_ge h) hZ

private theorem covered_to_61943040 {z : ℝ} (hz : 20000000≤z) (hZ : z≤61943040) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤60894464
  · exact covered_to_60894464 hz h
  · exact upper_cell_60894464 (le_of_not_ge h) hZ

private theorem covered_to_62991616 {z : ℝ} (hz : 20000000≤z) (hZ : z≤62991616) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤61943040
  · exact covered_to_61943040 hz h
  · exact upper_cell_61943040 (le_of_not_ge h) hZ

private theorem covered_to_64040192 {z : ℝ} (hz : 20000000≤z) (hZ : z≤64040192) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤62991616
  · exact covered_to_62991616 hz h
  · exact upper_cell_62991616 (le_of_not_ge h) hZ

private theorem covered_to_65088768 {z : ℝ} (hz : 20000000≤z) (hZ : z≤65088768) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤64040192
  · exact covered_to_64040192 hz h
  · exact upper_cell_64040192 (le_of_not_ge h) hZ

private theorem covered_to_66137344 {z : ℝ} (hz : 20000000≤z) (hZ : z≤66137344) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤65088768
  · exact covered_to_65088768 hz h
  · exact upper_cell_65088768 (le_of_not_ge h) hZ

private theorem covered_to_67185920 {z : ℝ} (hz : 20000000≤z) (hZ : z≤67185920) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤66137344
  · exact covered_to_66137344 hz h
  · exact upper_cell_66137344 (le_of_not_ge h) hZ

private theorem covered_to_68234496 {z : ℝ} (hz : 20000000≤z) (hZ : z≤68234496) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤67185920
  · exact covered_to_67185920 hz h
  · exact upper_cell_67185920 (le_of_not_ge h) hZ

private theorem covered_to_69283072 {z : ℝ} (hz : 20000000≤z) (hZ : z≤69283072) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤68234496
  · exact covered_to_68234496 hz h
  · exact upper_cell_68234496 (le_of_not_ge h) hZ

private theorem covered_to_70331648 {z : ℝ} (hz : 20000000≤z) (hZ : z≤70331648) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤69283072
  · exact covered_to_69283072 hz h
  · exact upper_cell_69283072 (le_of_not_ge h) hZ

private theorem covered_to_71380224 {z : ℝ} (hz : 20000000≤z) (hZ : z≤71380224) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤70331648
  · exact covered_to_70331648 hz h
  · exact upper_cell_70331648 (le_of_not_ge h) hZ

private theorem covered_to_72428800 {z : ℝ} (hz : 20000000≤z) (hZ : z≤72428800) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤71380224
  · exact covered_to_71380224 hz h
  · exact upper_cell_71380224 (le_of_not_ge h) hZ

private theorem covered_to_73477376 {z : ℝ} (hz : 20000000≤z) (hZ : z≤73477376) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤72428800
  · exact covered_to_72428800 hz h
  · exact upper_cell_72428800 (le_of_not_ge h) hZ

private theorem covered_to_74525952 {z : ℝ} (hz : 20000000≤z) (hZ : z≤74525952) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤73477376
  · exact covered_to_73477376 hz h
  · exact upper_cell_73477376 (le_of_not_ge h) hZ

private theorem covered_to_75574528 {z : ℝ} (hz : 20000000≤z) (hZ : z≤75574528) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤74525952
  · exact covered_to_74525952 hz h
  · exact upper_cell_74525952 (le_of_not_ge h) hZ

private theorem covered_to_76623104 {z : ℝ} (hz : 20000000≤z) (hZ : z≤76623104) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤75574528
  · exact covered_to_75574528 hz h
  · exact upper_cell_75574528 (le_of_not_ge h) hZ

private theorem covered_to_77671680 {z : ℝ} (hz : 20000000≤z) (hZ : z≤77671680) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤76623104
  · exact covered_to_76623104 hz h
  · exact upper_cell_76623104 (le_of_not_ge h) hZ

private theorem covered_to_78720256 {z : ℝ} (hz : 20000000≤z) (hZ : z≤78720256) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤77671680
  · exact covered_to_77671680 hz h
  · exact upper_cell_77671680 (le_of_not_ge h) hZ

private theorem covered_to_79768832 {z : ℝ} (hz : 20000000≤z) (hZ : z≤79768832) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤78720256
  · exact covered_to_78720256 hz h
  · exact upper_cell_78720256 (le_of_not_ge h) hZ

private theorem covered_to_80817408 {z : ℝ} (hz : 20000000≤z) (hZ : z≤80817408) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤79768832
  · exact covered_to_79768832 hz h
  · exact upper_cell_79768832 (le_of_not_ge h) hZ

private theorem covered_to_81865984 {z : ℝ} (hz : 20000000≤z) (hZ : z≤81865984) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤80817408
  · exact covered_to_80817408 hz h
  · exact upper_cell_80817408 (le_of_not_ge h) hZ

private theorem covered_to_82914560 {z : ℝ} (hz : 20000000≤z) (hZ : z≤82914560) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤81865984
  · exact covered_to_81865984 hz h
  · exact upper_cell_81865984 (le_of_not_ge h) hZ

private theorem covered_to_83963136 {z : ℝ} (hz : 20000000≤z) (hZ : z≤83963136) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤82914560
  · exact covered_to_82914560 hz h
  · exact upper_cell_82914560 (le_of_not_ge h) hZ

private theorem covered_to_85011712 {z : ℝ} (hz : 20000000≤z) (hZ : z≤85011712) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤83963136
  · exact covered_to_83963136 hz h
  · exact upper_cell_83963136 (le_of_not_ge h) hZ

private theorem covered_to_86060288 {z : ℝ} (hz : 20000000≤z) (hZ : z≤86060288) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤85011712
  · exact covered_to_85011712 hz h
  · exact upper_cell_85011712 (le_of_not_ge h) hZ

private theorem covered_to_87108864 {z : ℝ} (hz : 20000000≤z) (hZ : z≤87108864) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤86060288
  · exact covered_to_86060288 hz h
  · exact upper_cell_86060288 (le_of_not_ge h) hZ

private theorem covered_to_88157440 {z : ℝ} (hz : 20000000≤z) (hZ : z≤88157440) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤87108864
  · exact covered_to_87108864 hz h
  · exact upper_cell_87108864 (le_of_not_ge h) hZ

private theorem covered_to_89206016 {z : ℝ} (hz : 20000000≤z) (hZ : z≤89206016) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤88157440
  · exact covered_to_88157440 hz h
  · exact upper_cell_88157440 (le_of_not_ge h) hZ

private theorem covered_to_90254592 {z : ℝ} (hz : 20000000≤z) (hZ : z≤90254592) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤89206016
  · exact covered_to_89206016 hz h
  · exact upper_cell_89206016 (le_of_not_ge h) hZ

private theorem covered_to_91303168 {z : ℝ} (hz : 20000000≤z) (hZ : z≤91303168) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤90254592
  · exact covered_to_90254592 hz h
  · exact upper_cell_90254592 (le_of_not_ge h) hZ

private theorem covered_to_92351744 {z : ℝ} (hz : 20000000≤z) (hZ : z≤92351744) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤91303168
  · exact covered_to_91303168 hz h
  · exact upper_cell_91303168 (le_of_not_ge h) hZ

private theorem covered_to_93400320 {z : ℝ} (hz : 20000000≤z) (hZ : z≤93400320) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤92351744
  · exact covered_to_92351744 hz h
  · exact upper_cell_92351744 (le_of_not_ge h) hZ

private theorem covered_to_94448896 {z : ℝ} (hz : 20000000≤z) (hZ : z≤94448896) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤93400320
  · exact covered_to_93400320 hz h
  · exact upper_cell_93400320 (le_of_not_ge h) hZ

private theorem covered_to_95497472 {z : ℝ} (hz : 20000000≤z) (hZ : z≤95497472) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤94448896
  · exact covered_to_94448896 hz h
  · exact upper_cell_94448896 (le_of_not_ge h) hZ

/-- The packed prime counts establish both sieve-density bounds through
the final interval checked from the Mertens ledger. -/
theorem v_upper_20000000_to_101000000 {z : ℝ} (hz : 20000000≤z) (hZ : z≤101000000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤95497472
  · exact covered_to_95497472 hz h
  · exact upper_on_mertens_cell (a:=95497472) (b:=101000000)
      (d:=(30592179700081093/10^18:ℚ)) (U:=(1843063108/10^8:ℚ))
      (by decide) (le_of_not_ge h) hZ bound_95497472
      (dyadic_log_upper (k:=2) (m:=25250000) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem v_band_finite_or_exp49_div_two {z : ℝ} (hz : 19≤z)
    (h : z≤101000000 ∨ Real.exp (49/2)+1≤z) : Pass96.VBand z := by
  rcases h with h | h
  · by_cases hZ : z≤20000000
    · exact Pass199.v_band_19_to_20000000 hz hZ
    · exact ⟨(Pass100.lower_both_global hz).2,
        (v_upper_20000000_to_101000000 (le_of_not_ge hZ) h).1⟩
  · exact Pass209.v_band_finite_or_exp49_div_two hz (Or.inr h)

theorem v_band_all_ge_19_of_mid_gap
    (hMid : ∀ z : ℝ, 101000000<z → z<Real.exp (49/2)+1 →
      sieveV z*(Real.log z)^2≤2518824/1000000)
    {z : ℝ} (hz : 19≤z) : Pass96.VBand z := by
  by_cases h : z≤101000000 ∨ Real.exp (49/2)+1≤z
  · exact v_band_finite_or_exp49_div_two hz h
  · exact ⟨(Pass100.lower_both_global hz).2,
      hMid z (lt_of_not_ge (fun hh => h (Or.inl hh))) (lt_of_not_ge (fun hh => h (Or.inr hh)))⟩

end
end TwinJacobsthal.Pass210
