import TwinJacobsthal.Pass210FiniteDensity
import TwinJacobsthal.Pass211Batches95497472
import TwinJacobsthal.Pass211Batches96546048
import TwinJacobsthal.Pass211Batches97594624
import TwinJacobsthal.Pass211Batches98643200
import TwinJacobsthal.Pass211Batches99691776
import TwinJacobsthal.Pass211Batches100740352
import TwinJacobsthal.Pass211Batches101788928
import TwinJacobsthal.Pass211Batches102837504
import TwinJacobsthal.Pass211Batches103886080
import TwinJacobsthal.Pass211Batches104934656
import TwinJacobsthal.Pass211Batches105983232
import TwinJacobsthal.Pass211Batches107031808
import TwinJacobsthal.Pass211Batches108080384
import TwinJacobsthal.Pass211Batches109128960
import TwinJacobsthal.Pass211Batches110177536
import TwinJacobsthal.Pass211Batches111226112
import TwinJacobsthal.Pass211Batches112274688
import TwinJacobsthal.Pass211Batches113323264
import TwinJacobsthal.Pass211Batches114371840
import TwinJacobsthal.Pass211Batches115420416
import TwinJacobsthal.Pass211Batches116468992
import TwinJacobsthal.Pass211Batches117517568
import TwinJacobsthal.Pass211Batches118566144
import TwinJacobsthal.Pass211Batches119614720
import TwinJacobsthal.Pass211Batches120663296
import TwinJacobsthal.Pass211Batches121711872
import TwinJacobsthal.Pass211Batches122760448
import TwinJacobsthal.Pass211Batches123809024
import TwinJacobsthal.Pass211Batches124857600
import TwinJacobsthal.Pass211Batches125906176
import TwinJacobsthal.Pass211Batches126954752
import TwinJacobsthal.Pass211Batches128003328
import TwinJacobsthal.Pass211Batches129051904
import TwinJacobsthal.Pass211Batches130100480
import TwinJacobsthal.Pass211Batches131149056
import TwinJacobsthal.Pass211Batches132197632
import TwinJacobsthal.Pass211Batches133246208
import TwinJacobsthal.Pass211Batches134294784
import TwinJacobsthal.Pass211Batches135343360
import TwinJacobsthal.Pass211Batches136391936
import TwinJacobsthal.Pass211Batches137440512
import TwinJacobsthal.Pass211Batches138489088
import TwinJacobsthal.Pass211Batches139537664
import TwinJacobsthal.Pass211Batches140586240
import TwinJacobsthal.Pass211Batches141634816
import TwinJacobsthal.Pass211Batches142683392
import TwinJacobsthal.Pass211Batches143731968
import TwinJacobsthal.Pass211Batches144780544

open private bound_95497472 from TwinJacobsthal.Pass210FiniteDensity

namespace TwinJacobsthal.Pass211
open Oppermann Pass210
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem bound_96546048 : mertensProduct 96546048≤(30574141075477226/10^18:ℚ) :=
  advance_mertens_bound (a:=95497472) (b:=96546048) (c:=56945)
    (by decide) (by decide) batch_count_95497472 bound_95497472 (by decide +kernel)

private theorem upper_cell_95497472 {z : ℝ} (hz : 95497472≤z) (hZ : z≤96546048) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=95497472) (b:=96546048) (d:=(30592179700081093/10^18:ℚ)) (U:=(1838553064/10^8:ℚ))
    (by decide) hz hZ bound_95497472 (dyadic_log_upper (k:=2) (m:=24136512) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_97594624 : mertensProduct 97594624≤(30556238159539152/10^18:ℚ) :=
  advance_mertens_bound (a:=96546048) (b:=97594624) (c:=57164)
    (by decide) (by decide) batch_count_96546048 bound_96546048 (by decide +kernel)

private theorem upper_cell_96546048 {z : ℝ} (hz : 96546048≤z) (hZ : z≤97594624) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=96546048) (b:=97594624) (d:=(30574141075477226/10^18:ℚ)) (U:=(1839633297/10^8:ℚ))
    (by decide) hz hZ bound_96546048 (dyadic_log_upper (k:=2) (m:=24398656) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_98643200 : mertensProduct 98643200≤(30538592831834936/10^18:ℚ) :=
  advance_mertens_bound (a:=97594624) (b:=98643200) (c:=56980)
    (by decide) (by decide) batch_count_97594624 bound_97594624 (by decide +kernel)

private theorem upper_cell_97594624 {z : ℝ} (hz : 97594624≤z) (hZ : z≤98643200) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=97594624) (b:=98643200) (d:=(30556238159539152/10^18:ℚ)) (U:=(1840701986/10^8:ℚ))
    (by decide) hz hZ bound_97594624 (dyadic_log_upper (k:=2) (m:=24660800) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_99691776 : mertensProduct 99691776≤(30521194564399148/10^18:ℚ) :=
  advance_mertens_bound (a:=98643200) (b:=99691776) (c:=56812)
    (by decide) (by decide) batch_count_98643200 bound_98643200 (by decide +kernel)

private theorem upper_cell_98643200 {z : ℝ} (hz : 98643200≤z) (hZ : z≤99691776) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=98643200) (b:=99691776) (d:=(30538592831834936/10^18:ℚ)) (U:=(1841759375/10^8:ℚ))
    (by decide) hz hZ bound_98643200 (dyadic_log_upper (k:=2) (m:=24922944) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_100740352 : mertensProduct 100740352≤(30503988359302641/10^18:ℚ) :=
  advance_mertens_bound (a:=99691776) (b:=100740352) (c:=56808)
    (by decide) (by decide) batch_count_99691776 bound_99691776 (by decide +kernel)

private theorem upper_cell_99691776 {z : ℝ} (hz : 99691776≤z) (hZ : z≤100740352) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=99691776) (b:=100740352) (d:=(30521194564399148/10^18:ℚ)) (U:=(1842805700/10^8:ℚ))
    (by decide) hz hZ bound_99691776 (dyadic_log_upper (k:=2) (m:=25185088) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_101788928 : mertensProduct 101788928≤(30486936906318251/10^18:ℚ) :=
  advance_mertens_bound (a:=100740352) (b:=101788928) (c:=56915)
    (by decide) (by decide) batch_count_100740352 bound_100740352 (by decide +kernel)

private theorem upper_cell_100740352 {z : ℝ} (hz : 100740352≤z) (hZ : z≤101788928) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=100740352) (b:=101788928) (d:=(30503988359302641/10^18:ℚ)) (U:=(1843841190/10^8:ℚ))
    (by decide) hz hZ bound_100740352 (dyadic_log_upper (k:=2) (m:=25447232) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_102837504 : mertensProduct 102837504≤(30470031370765142/10^18:ℚ) :=
  advance_mertens_bound (a:=101788928) (b:=102837504) (c:=57041)
    (by decide) (by decide) batch_count_101788928 bound_101788928 (by decide +kernel)

private theorem upper_cell_101788928 {z : ℝ} (hz : 101788928≤z) (hZ : z≤102837504) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=101788928) (b:=102837504) (d:=(30486936906318251/10^18:ℚ)) (U:=(1844866067/10^8:ℚ))
    (by decide) hz hZ bound_101788928 (dyadic_log_upper (k:=2) (m:=25709376) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_103886080 : mertensProduct 103886080≤(30453391008735052/10^18:ℚ) :=
  advance_mertens_bound (a:=102837504) (b:=103886080) (c:=56750)
    (by decide) (by decide) batch_count_102837504 bound_102837504 (by decide +kernel)

private theorem upper_cell_102837504 {z : ℝ} (hz : 102837504≤z) (hZ : z≤103886080) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=102837504) (b:=103886080) (d:=(30470031370765142/10^18:ℚ)) (U:=(1845880548/10^8:ℚ))
    (by decide) hz hZ bound_102837504 (dyadic_log_upper (k:=2) (m:=25971520) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_104934656 : mertensProduct 104934656≤(30436884982180233/10^18:ℚ) :=
  advance_mertens_bound (a:=103886080) (b:=104934656) (c:=56891)
    (by decide) (by decide) batch_count_103886080 bound_103886080 (by decide +kernel)

private theorem upper_cell_103886080 {z : ℝ} (hz : 103886080≤z) (hZ : z≤104934656) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=103886080) (b:=104934656) (d:=(30453391008735052/10^18:ℚ)) (U:=(1846884840/10^8:ℚ))
    (by decide) hz hZ bound_103886080 (dyadic_log_upper (k:=2) (m:=26233664) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_105983232 : mertensProduct 105983232≤(30420595566845548/10^18:ℚ) :=
  advance_mertens_bound (a:=104934656) (b:=105983232) (c:=56736)
    (by decide) (by decide) batch_count_104934656 bound_104934656 (by decide +kernel)

private theorem upper_cell_104934656 {z : ℝ} (hz : 104934656≤z) (hZ : z≤105983232) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=104934656) (b:=105983232) (d:=(30436884982180233/10^18:ℚ)) (U:=(1847879146/10^8:ℚ))
    (by decide) hz hZ bound_104934656 (dyadic_log_upper (k:=2) (m:=26495808) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_107031808 : mertensProduct 107031808≤(30404483701166337/10^18:ℚ) :=
  advance_mertens_bound (a:=105983232) (b:=107031808) (c:=56703)
    (by decide) (by decide) batch_count_105983232 bound_105983232 (by decide +kernel)

private theorem upper_cell_105983232 {z : ℝ} (hz : 105983232≤z) (hZ : z≤107031808) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=105983232) (b:=107031808) (d:=(30420595566845548/10^18:ℚ)) (U:=(1848863663/10^8:ℚ))
    (by decide) hz hZ bound_105983232 (dyadic_log_upper (k:=2) (m:=26757952) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_108080384 : mertensProduct 108080384≤(30388520251871457/10^18:ℚ) :=
  advance_mertens_bound (a:=107031808) (b:=108080384) (c:=56761)
    (by decide) (by decide) batch_count_107031808 bound_107031808 (by decide +kernel)

private theorem upper_cell_107031808 {z : ℝ} (hz : 107031808≤z) (hZ : z≤108080384) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=107031808) (b:=108080384) (d:=(30404483701166337/10^18:ℚ)) (U:=(1849838581/10^8:ℚ))
    (by decide) hz hZ bound_107031808 (dyadic_log_upper (k:=2) (m:=27020096) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_109128960 : mertensProduct 109128960≤(30372714275079780/10^18:ℚ) :=
  advance_mertens_bound (a:=108080384) (b:=109128960) (c:=56776)
    (by decide) (by decide) batch_count_108080384 bound_108080384 (by decide +kernel)

private theorem upper_cell_108080384 {z : ℝ} (hz : 108080384≤z) (hZ : z≤109128960) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=108080384) (b:=109128960) (d:=(30388520251871457/10^18:ℚ)) (U:=(1850804087/10^8:ℚ))
    (by decide) hz hZ bound_108080384 (dyadic_log_upper (k:=2) (m:=27282240) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_110177536 : mertensProduct 110177536≤(30357063248418676/10^18:ℚ) :=
  advance_mertens_bound (a:=109128960) (b:=110177536) (c:=56789)
    (by decide) (by decide) batch_count_109128960 bound_109128960 (by decide +kernel)

private theorem upper_cell_109128960 {z : ℝ} (hz : 109128960≤z) (hZ : z≤110177536) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=109128960) (b:=110177536) (d:=(30372714275079780/10^18:ℚ)) (U:=(1851760360/10^8:ℚ))
    (by decide) hz hZ bound_109128960 (dyadic_log_upper (k:=2) (m:=27544384) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_111226112 : mertensProduct 111226112≤(30341645467672778/10^18:ℚ) :=
  advance_mertens_bound (a:=110177536) (b:=111226112) (c:=56504)
    (by decide) (by decide) batch_count_110177536 bound_110177536 (by decide +kernel)

private theorem upper_cell_110177536 {z : ℝ} (hz : 110177536≤z) (hZ : z≤111226112) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=110177536) (b:=111226112) (d:=(30357063248418676/10^18:ℚ)) (U:=(1852707574/10^8:ℚ))
    (by decide) hz hZ bound_110177536 (dyadic_log_upper (k:=2) (m:=27806528) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_112274688 : mertensProduct 112274688≤(30326375348857778/10^18:ℚ) :=
  advance_mertens_bound (a:=111226112) (b:=112274688) (c:=56519)
    (by decide) (by decide) batch_count_111226112 bound_111226112 (by decide +kernel)

private theorem upper_cell_111226112 {z : ℝ} (hz : 111226112≤z) (hZ : z≤112274688) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=111226112) (b:=112274688) (d:=(30341645467672778/10^18:ℚ)) (U:=(1853645901/10^8:ℚ))
    (by decide) hz hZ bound_111226112 (dyadic_log_upper (k:=2) (m:=28068672) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_113323264 : mertensProduct 113323264≤(30311226285100345/10^18:ℚ) :=
  advance_mertens_bound (a:=112274688) (b:=113323264) (c:=56623)
    (by decide) (by decide) batch_count_112274688 bound_112274688 (by decide +kernel)

private theorem upper_cell_112274688 {z : ℝ} (hz : 112274688≤z) (hZ : z≤113323264) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=112274688) (b:=113323264) (d:=(30326375348857778/10^18:ℚ)) (U:=(1854575505/10^8:ℚ))
    (by decide) hz hZ bound_112274688 (dyadic_log_upper (k:=2) (m:=28330816) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_114371840 : mertensProduct 114371840≤(30296279995780196/10^18:ℚ) :=
  advance_mertens_bound (a:=113323264) (b:=114371840) (c:=56410)
    (by decide) (by decide) batch_count_113323264 bound_113323264 (by decide +kernel)

private theorem upper_cell_113323264 {z : ℝ} (hz : 113323264≤z) (hZ : z≤114371840) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=113323264) (b:=114371840) (d:=(30311226285100345/10^18:ℚ)) (U:=(1855496547/10^8:ℚ))
    (by decide) hz hZ bound_113323264 (dyadic_log_upper (k:=2) (m:=28592960) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_115420416 : mertensProduct 115420416≤(30281507981527928/10^18:ℚ) :=
  advance_mertens_bound (a:=114371840) (b:=115420416) (c:=56291)
    (by decide) (by decide) batch_count_114371840 bound_114371840 (by decide +kernel)

private theorem upper_cell_114371840 {z : ℝ} (hz : 114371840≤z) (hZ : z≤115420416) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=114371840) (b:=115420416) (d:=(30296279995780196/10^18:ℚ)) (U:=(1856409184/10^8:ℚ))
    (by decide) hz hZ bound_114371840 (dyadic_log_upper (k:=2) (m:=28855104) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_116468992 : mertensProduct 116468992≤(30266788489794060/10^18:ℚ) :=
  advance_mertens_bound (a:=115420416) (b:=116468992) (c:=56628)
    (by decide) (by decide) batch_count_115420416 bound_115420416 (by decide +kernel)

private theorem upper_cell_115420416 {z : ℝ} (hz : 115420416≤z) (hZ : z≤116468992) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=115420416) (b:=116468992) (d:=(30281507981527928/10^18:ℚ)) (U:=(1857313566/10^8:ℚ))
    (by decide) hz hZ bound_115420416 (dyadic_log_upper (k:=2) (m:=29117248) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_117517568 : mertensProduct 117517568≤(30252279217655784/10^18:ℚ) :=
  advance_mertens_bound (a:=116468992) (b:=117517568) (c:=56349)
    (by decide) (by decide) batch_count_116468992 bound_116468992 (by decide +kernel)

private theorem upper_cell_116468992 {z : ℝ} (hz : 116468992≤z) (hZ : z≤117517568) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=116468992) (b:=117517568) (d:=(30266788489794060/10^18:ℚ)) (U:=(1858209843/10^8:ℚ))
    (by decide) hz hZ bound_116468992 (dyadic_log_upper (k:=2) (m:=29379392) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_118566144 : mertensProduct 118566144≤(30237880643304142/10^18:ℚ) :=
  advance_mertens_bound (a:=117517568) (b:=118566144) (c:=56445)
    (by decide) (by decide) batch_count_117517568 bound_117517568 (by decide +kernel)

private theorem upper_cell_117517568 {z : ℝ} (hz : 117517568≤z) (hZ : z≤118566144) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=117517568) (b:=118566144) (d:=(30252279217655784/10^18:ℚ)) (U:=(1859098159/10^8:ℚ))
    (by decide) hz hZ bound_117517568 (dyadic_log_upper (k:=2) (m:=29641536) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_119614720 : mertensProduct 119614720≤(30223668621104976/10^18:ℚ) :=
  advance_mertens_bound (a:=118566144) (b:=119614720) (c:=56233)
    (by decide) (by decide) batch_count_118566144 bound_118566144 (by decide +kernel)

private theorem upper_cell_118566144 {z : ℝ} (hz : 118566144≤z) (hZ : z≤119614720) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=118566144) (b:=119614720) (d:=(30237880643304142/10^18:ℚ)) (U:=(1859978653/10^8:ℚ))
    (by decide) hz hZ bound_118566144 (dyadic_log_upper (k:=2) (m:=29903680) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_120663296 : mertensProduct 120663296≤(30209559656565950/10^18:ℚ) :=
  advance_mertens_bound (a:=119614720) (b:=120663296) (c:=56341)
    (by decide) (by decide) batch_count_119614720 bound_119614720 (by decide +kernel)

private theorem upper_cell_119614720 {z : ℝ} (hz : 119614720≤z) (hZ : z≤120663296) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=119614720) (b:=120663296) (d:=(30223668621104976/10^18:ℚ)) (U:=(1860851462/10^8:ℚ))
    (by decide) hz hZ bound_119614720 (dyadic_log_upper (k:=2) (m:=30165824) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_121711872 : mertensProduct 121711872≤(30195591646198347/10^18:ℚ) :=
  advance_mertens_bound (a:=120663296) (b:=121711872) (c:=56289)
    (by decide) (by decide) batch_count_120663296 bound_120663296 (by decide +kernel)

private theorem upper_cell_120663296 {z : ℝ} (hz : 120663296≤z) (hZ : z≤121711872) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=120663296) (b:=121711872) (d:=(30209559656565950/10^18:ℚ)) (U:=(1861716719/10^8:ℚ))
    (by decide) hz hZ bound_120663296 (dyadic_log_upper (k:=2) (m:=30427968) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_122760448 : mertensProduct 122760448≤(30181757188966936/10^18:ℚ) :=
  advance_mertens_bound (a:=121711872) (b:=122760448) (c:=56257)
    (by decide) (by decide) batch_count_121711872 bound_121711872 (by decide +kernel)

private theorem upper_cell_121711872 {z : ℝ} (hz : 121711872≤z) (hZ : z≤122760448) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=121711872) (b:=122760448) (d:=(30195591646198347/10^18:ℚ)) (U:=(1862574555/10^8:ℚ))
    (by decide) hz hZ bound_121711872 (dyadic_log_upper (k:=2) (m:=30690112) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_123809024 : mertensProduct 123809024≤(30168017649147830/10^18:ℚ) :=
  advance_mertens_bound (a:=122760448) (b:=123809024) (c:=56374)
    (by decide) (by decide) batch_count_122760448 bound_122760448 (by decide +kernel)

private theorem upper_cell_122760448 {z : ℝ} (hz : 122760448≤z) (hZ : z≤123809024) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=122760448) (b:=123809024) (d:=(30181757188966936/10^18:ℚ)) (U:=(1863425095/10^8:ℚ))
    (by decide) hz hZ bound_122760448 (dyadic_log_upper (k:=2) (m:=30952256) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_124857600 : mertensProduct 124857600≤(30154418268724429/10^18:ℚ) :=
  advance_mertens_bound (a:=123809024) (b:=124857600) (c:=56297)
    (by decide) (by decide) batch_count_123809024 bound_123809024 (by decide +kernel)

private theorem upper_cell_123809024 {z : ℝ} (hz : 123809024≤z) (hZ : z≤124857600) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=123809024) (b:=124857600) (d:=(30168017649147830/10^18:ℚ)) (U:=(1864268462/10^8:ℚ))
    (by decide) hz hZ bound_123809024 (dyadic_log_upper (k:=2) (m:=31214400) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_125906176 : mertensProduct 125906176≤(30140937243611573/10^18:ℚ) :=
  advance_mertens_bound (a:=124857600) (b:=125906176) (c:=56301)
    (by decide) (by decide) batch_count_124857600 bound_124857600 (by decide +kernel)

private theorem upper_cell_124857600 {z : ℝ} (hz : 124857600≤z) (hZ : z≤125906176) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=124857600) (b:=125906176) (d:=(30154418268724429/10^18:ℚ)) (U:=(1865104776/10^8:ℚ))
    (by decide) hz hZ bound_124857600 (dyadic_log_upper (k:=2) (m:=31476544) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_126954752 : mertensProduct 126954752≤(30127595586548799/10^18:ℚ) :=
  advance_mertens_bound (a:=125906176) (b:=126954752) (c:=56208)
    (by decide) (by decide) batch_count_125906176 bound_125906176 (by decide +kernel)

private theorem upper_cell_125906176 {z : ℝ} (hz : 125906176≤z) (hZ : z≤126954752) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=125906176) (b:=126954752) (d:=(30140937243611573/10^18:ℚ)) (U:=(1865934155/10^8:ℚ))
    (by decide) hz hZ bound_125906176 (dyadic_log_upper (k:=2) (m:=31738688) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_128003328 : mertensProduct 128003328≤(30114362232106623/10^18:ℚ) :=
  advance_mertens_bound (a:=126954752) (b:=128003328) (c:=56237)
    (by decide) (by decide) batch_count_126954752 bound_126954752 (by decide +kernel)

private theorem upper_cell_126954752 {z : ℝ} (hz : 126954752≤z) (hZ : z≤128003328) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=126954752) (b:=128003328) (d:=(30127595586548799/10^18:ℚ)) (U:=(1866756713/10^8:ℚ))
    (by decide) hz hZ bound_126954752 (dyadic_log_upper (k:=2) (m:=32000832) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_129051904 : mertensProduct 129051904≤(30101240744191899/10^18:ℚ) :=
  advance_mertens_bound (a:=128003328) (b:=129051904) (c:=56243)
    (by decide) (by decide) batch_count_128003328 bound_128003328 (by decide +kernel)

private theorem upper_cell_128003328 {z : ℝ} (hz : 128003328≤z) (hZ : z≤129051904) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=128003328) (b:=129051904) (d:=(30114362232106623/10^18:ℚ)) (U:=(1867572561/10^8:ℚ))
    (by decide) hz hZ bound_128003328 (dyadic_log_upper (k:=2) (m:=32262976) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_130100480 : mertensProduct 130100480≤(30088272982724228/10^18:ℚ) :=
  advance_mertens_bound (a:=129051904) (b:=130100480) (c:=56060)
    (by decide) (by decide) batch_count_129051904 bound_129051904 (by decide +kernel)

private theorem upper_cell_129051904 {z : ℝ} (hz : 129051904≤z) (hZ : z≤130100480) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=129051904) (b:=130100480) (d:=(30101240744191899/10^18:ℚ)) (U:=(1868381809/10^8:ℚ))
    (by decide) hz hZ bound_129051904 (dyadic_log_upper (k:=2) (m:=32525120) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_131149056 : mertensProduct 131149056≤(30075382087713071/10^18:ℚ) :=
  advance_mertens_bound (a:=130100480) (b:=131149056) (c:=56201)
    (by decide) (by decide) batch_count_130100480 bound_130100480 (by decide +kernel)

private theorem upper_cell_130100480 {z : ℝ} (hz : 130100480≤z) (hZ : z≤131149056) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=130100480) (b:=131149056) (d:=(30088272982724228/10^18:ℚ)) (U:=(1869184561/10^8:ℚ))
    (by decide) hz hZ bound_130100480 (dyadic_log_upper (k:=2) (m:=32787264) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_132197632 : mertensProduct 132197632≤(30062639150114211/10^18:ℚ) :=
  advance_mertens_bound (a:=131149056) (b:=132197632) (c:=56024)
    (by decide) (by decide) batch_count_131149056 bound_131149056 (by decide +kernel)

private theorem upper_cell_131149056 {z : ℝ} (hz : 131149056≤z) (hZ : z≤132197632) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=131149056) (b:=132197632) (d:=(30075382087713071/10^18:ℚ)) (U:=(1869980923/10^8:ℚ))
    (by decide) hz hZ bound_131149056 (dyadic_log_upper (k:=2) (m:=33049408) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_133246208 : mertensProduct 133246208≤(30050018742379173/10^18:ℚ) :=
  advance_mertens_bound (a:=132197632) (b:=133246208) (c:=55949)
    (by decide) (by decide) batch_count_132197632 bound_132197632 (by decide +kernel)

private theorem upper_cell_132197632 {z : ℝ} (hz : 132197632≤z) (hZ : z≤133246208) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=132197632) (b:=133246208) (d:=(30062639150114211/10^18:ℚ)) (U:=(1870770994/10^8:ℚ))
    (by decide) hz hZ bound_132197632 (dyadic_log_upper (k:=2) (m:=33311552) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_134294784 : mertensProduct 134294784≤(30037486901763196/10^18:ℚ) :=
  advance_mertens_bound (a:=133246208) (b:=134294784) (c:=56017)
    (by decide) (by decide) batch_count_133246208 bound_133246208 (by decide +kernel)

private theorem upper_cell_133246208 {z : ℝ} (hz : 133246208≤z) (hZ : z≤134294784) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=133246208) (b:=134294784) (d:=(30050018742379173/10^18:ℚ)) (U:=(1871554783/10^8:ℚ))
    (by decide) hz hZ bound_133246208 (dyadic_log_upper (k:=3) (m:=16786848) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_135343360 : mertensProduct 135343360≤(30025037573427256/10^18:ℚ) :=
  advance_mertens_bound (a:=134294784) (b:=135343360) (c:=56106)
    (by decide) (by decide) batch_count_134294784 bound_134294784 (by decide +kernel)

private theorem upper_cell_134294784 {z : ℝ} (hz : 134294784≤z) (hZ : z≤135343360) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=134294784) (b:=135343360) (d:=(30037486901763196/10^18:ℚ)) (U:=(1872332552/10^8:ℚ))
    (by decide) hz hZ bound_134294784 (dyadic_log_upper (k:=3) (m:=16917920) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_136391936 : mertensProduct 136391936≤(30012748248248628/10^18:ℚ) :=
  advance_mertens_bound (a:=135343360) (b:=136391936) (c:=55837)
    (by decide) (by decide) batch_count_135343360 bound_135343360 (by decide +kernel)

private theorem upper_cell_135343360 {z : ℝ} (hz : 135343360≤z) (hZ : z≤136391936) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=135343360) (b:=136391936) (d:=(30025037573427256/10^18:ℚ)) (U:=(1873104319/10^8:ℚ))
    (by decide) hz hZ bound_135343360 (dyadic_log_upper (k:=3) (m:=17048992) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_137440512 : mertensProduct 137440512≤(30000505922367469/10^18:ℚ) :=
  advance_mertens_bound (a:=136391936) (b:=137440512) (c:=56074)
    (by decide) (by decide) batch_count_136391936 bound_136391936 (by decide +kernel)

private theorem upper_cell_136391936 {z : ℝ} (hz : 136391936≤z) (hZ : z≤137440512) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=136391936) (b:=137440512) (d:=(30012748248248628/10^18:ℚ)) (U:=(1873870175/10^8:ℚ))
    (by decide) hz hZ bound_136391936 (dyadic_log_upper (k:=3) (m:=17180064) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_138489088 : mertensProduct 138489088≤(29988429653462031/10^18:ℚ) :=
  advance_mertens_bound (a:=137440512) (b:=138489088) (c:=55758)
    (by decide) (by decide) batch_count_137440512 bound_137440512 (by decide +kernel)

private theorem upper_cell_137440512 {z : ℝ} (hz : 137440512≤z) (hZ : z≤138489088) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=137440512) (b:=138489088) (d:=(30000505922367469/10^18:ℚ)) (U:=(1874630210/10^8:ℚ))
    (by decide) hz hZ bound_137440512 (dyadic_log_upper (k:=3) (m:=17311136) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_139537664 : mertensProduct 139537664≤(29976401463187737/10^18:ℚ) :=
  advance_mertens_bound (a:=138489088) (b:=139537664) (c:=55979)
    (by decide) (by decide) batch_count_138489088 bound_138489088 (by decide +kernel)

private theorem upper_cell_138489088 {z : ℝ} (hz : 138489088≤z) (hZ : z≤139537664) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=138489088) (b:=139537664) (d:=(29988429653462031/10^18:ℚ)) (U:=(1875384512/10^8:ℚ))
    (by decide) hz hZ bound_138489088 (dyadic_log_upper (k:=3) (m:=17442208) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_140586240 : mertensProduct 140586240≤(29964489497152006/10^18:ℚ) :=
  advance_mertens_bound (a:=139537664) (b:=140586240) (c:=55877)
    (by decide) (by decide) batch_count_139537664 bound_139537664 (by decide +kernel)

private theorem upper_cell_139537664 {z : ℝ} (hz : 139537664≤z) (hZ : z≤140586240) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=139537664) (b:=140586240) (d:=(29976401463187737/10^18:ℚ)) (U:=(1876133167/10^8:ℚ))
    (by decide) hz hZ bound_139537664 (dyadic_log_upper (k:=3) (m:=17573280) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_141634816 : mertensProduct 141634816≤(29952685415966731/10^18:ℚ) :=
  advance_mertens_bound (a:=140586240) (b:=141634816) (c:=55806)
    (by decide) (by decide) batch_count_140586240 bound_140586240 (by decide +kernel)

private theorem upper_cell_140586240 {z : ℝ} (hz : 140586240≤z) (hZ : z≤141634816) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=140586240) (b:=141634816) (d:=(29964489497152006/10^18:ℚ)) (U:=(1876876259/10^8:ℚ))
    (by decide) hz hZ bound_140586240 (dyadic_log_upper (k:=3) (m:=17704352) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_142683392 : mertensProduct 142683392≤(29940936798574299/10^18:ℚ) :=
  advance_mertens_bound (a:=141634816) (b:=142683392) (c:=55977)
    (by decide) (by decide) batch_count_141634816 bound_141634816 (by decide +kernel)

private theorem upper_cell_141634816 {z : ℝ} (hz : 141634816≤z) (hZ : z≤142683392) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=141634816) (b:=142683392) (d:=(29952685415966731/10^18:ℚ)) (U:=(1877613870/10^8:ℚ))
    (by decide) hz hZ bound_141634816 (dyadic_log_upper (k:=3) (m:=17835424) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_143731968 : mertensProduct 143731968≤(29929268454473143/10^18:ℚ) :=
  advance_mertens_bound (a:=142683392) (b:=143731968) (c:=56025)
    (by decide) (by decide) batch_count_142683392 bound_142683392 (by decide +kernel)

private theorem upper_cell_142683392 {z : ℝ} (hz : 142683392≤z) (hZ : z≤143731968) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=142683392) (b:=143731968) (d:=(29940936798574299/10^18:ℚ)) (U:=(1878346080/10^8:ℚ))
    (by decide) hz hZ bound_142683392 (dyadic_log_upper (k:=3) (m:=17966496) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_144780544 : mertensProduct 144780544≤(29917725278907760/10^18:ℚ) :=
  advance_mertens_bound (a:=143731968) (b:=144780544) (c:=55850)
    (by decide) (by decide) batch_count_143731968 bound_143731968 (by decide +kernel)

private theorem upper_cell_143731968 {z : ℝ} (hz : 143731968≤z) (hZ : z≤144780544) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=143731968) (b:=144780544) (d:=(29929268454473143/10^18:ℚ)) (U:=(1879072967/10^8:ℚ))
    (by decide) hz hZ bound_143731968 (dyadic_log_upper (k:=3) (m:=18097568) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_145829120 : mertensProduct 145829120≤(29906303755938448/10^18:ℚ) :=
  advance_mertens_bound (a:=144780544) (b:=145829120) (c:=55683)
    (by decide) (by decide) batch_count_144780544 bound_144780544 (by decide +kernel)

private theorem upper_cell_144780544 {z : ℝ} (hz : 144780544≤z) (hZ : z≤145829120) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=144780544) (b:=145829120) (d:=(29917725278907760/10^18:ℚ)) (U:=(1879794609/10^8:ℚ))
    (by decide) hz hZ bound_144780544 (dyadic_log_upper (k:=3) (m:=18228640) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

/-- Lower bound on the complete prime count covered by the verified cells. -/
theorem verified_prime_count :
    2705843≤(primeWindow 95497472 145829120).card :=
  ((join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (95497472:ℕ)≤96546048 ∧ 56945≤(primeWindow 95497472 96546048).card from ⟨by decide,batch_count_95497472⟩)
      (join_prime_count_bounds (show (96546048:ℕ)≤97594624 ∧ 57164≤(primeWindow 96546048 97594624).card from ⟨by decide,batch_count_96546048⟩)
      (show (97594624:ℕ)≤98643200 ∧ 56980≤(primeWindow 97594624 98643200).card from ⟨by decide,batch_count_97594624⟩)))
      (join_prime_count_bounds (show (98643200:ℕ)≤99691776 ∧ 56812≤(primeWindow 98643200 99691776).card from ⟨by decide,batch_count_98643200⟩)
      (join_prime_count_bounds (show (99691776:ℕ)≤100740352 ∧ 56808≤(primeWindow 99691776 100740352).card from ⟨by decide,batch_count_99691776⟩)
      (show (100740352:ℕ)≤101788928 ∧ 56915≤(primeWindow 100740352 101788928).card from ⟨by decide,batch_count_100740352⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (101788928:ℕ)≤102837504 ∧ 57041≤(primeWindow 101788928 102837504).card from ⟨by decide,batch_count_101788928⟩)
      (join_prime_count_bounds (show (102837504:ℕ)≤103886080 ∧ 56750≤(primeWindow 102837504 103886080).card from ⟨by decide,batch_count_102837504⟩)
      (show (103886080:ℕ)≤104934656 ∧ 56891≤(primeWindow 103886080 104934656).card from ⟨by decide,batch_count_103886080⟩)))
      (join_prime_count_bounds (show (104934656:ℕ)≤105983232 ∧ 56736≤(primeWindow 104934656 105983232).card from ⟨by decide,batch_count_104934656⟩)
      (join_prime_count_bounds (show (105983232:ℕ)≤107031808 ∧ 56703≤(primeWindow 105983232 107031808).card from ⟨by decide,batch_count_105983232⟩)
      (show (107031808:ℕ)≤108080384 ∧ 56761≤(primeWindow 107031808 108080384).card from ⟨by decide,batch_count_107031808⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (108080384:ℕ)≤109128960 ∧ 56776≤(primeWindow 108080384 109128960).card from ⟨by decide,batch_count_108080384⟩)
      (join_prime_count_bounds (show (109128960:ℕ)≤110177536 ∧ 56789≤(primeWindow 109128960 110177536).card from ⟨by decide,batch_count_109128960⟩)
      (show (110177536:ℕ)≤111226112 ∧ 56504≤(primeWindow 110177536 111226112).card from ⟨by decide,batch_count_110177536⟩)))
      (join_prime_count_bounds (show (111226112:ℕ)≤112274688 ∧ 56519≤(primeWindow 111226112 112274688).card from ⟨by decide,batch_count_111226112⟩)
      (join_prime_count_bounds (show (112274688:ℕ)≤113323264 ∧ 56623≤(primeWindow 112274688 113323264).card from ⟨by decide,batch_count_112274688⟩)
      (show (113323264:ℕ)≤114371840 ∧ 56410≤(primeWindow 113323264 114371840).card from ⟨by decide,batch_count_113323264⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (114371840:ℕ)≤115420416 ∧ 56291≤(primeWindow 114371840 115420416).card from ⟨by decide,batch_count_114371840⟩)
      (join_prime_count_bounds (show (115420416:ℕ)≤116468992 ∧ 56628≤(primeWindow 115420416 116468992).card from ⟨by decide,batch_count_115420416⟩)
      (show (116468992:ℕ)≤117517568 ∧ 56349≤(primeWindow 116468992 117517568).card from ⟨by decide,batch_count_116468992⟩)))
      (join_prime_count_bounds (show (117517568:ℕ)≤118566144 ∧ 56445≤(primeWindow 117517568 118566144).card from ⟨by decide,batch_count_117517568⟩)
      (join_prime_count_bounds (show (118566144:ℕ)≤119614720 ∧ 56233≤(primeWindow 118566144 119614720).card from ⟨by decide,batch_count_118566144⟩)
      (show (119614720:ℕ)≤120663296 ∧ 56341≤(primeWindow 119614720 120663296).card from ⟨by decide,batch_count_119614720⟩))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (120663296:ℕ)≤121711872 ∧ 56289≤(primeWindow 120663296 121711872).card from ⟨by decide,batch_count_120663296⟩)
      (join_prime_count_bounds (show (121711872:ℕ)≤122760448 ∧ 56257≤(primeWindow 121711872 122760448).card from ⟨by decide,batch_count_121711872⟩)
      (show (122760448:ℕ)≤123809024 ∧ 56374≤(primeWindow 122760448 123809024).card from ⟨by decide,batch_count_122760448⟩)))
      (join_prime_count_bounds (show (123809024:ℕ)≤124857600 ∧ 56297≤(primeWindow 123809024 124857600).card from ⟨by decide,batch_count_123809024⟩)
      (join_prime_count_bounds (show (124857600:ℕ)≤125906176 ∧ 56301≤(primeWindow 124857600 125906176).card from ⟨by decide,batch_count_124857600⟩)
      (show (125906176:ℕ)≤126954752 ∧ 56208≤(primeWindow 125906176 126954752).card from ⟨by decide,batch_count_125906176⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (126954752:ℕ)≤128003328 ∧ 56237≤(primeWindow 126954752 128003328).card from ⟨by decide,batch_count_126954752⟩)
      (join_prime_count_bounds (show (128003328:ℕ)≤129051904 ∧ 56243≤(primeWindow 128003328 129051904).card from ⟨by decide,batch_count_128003328⟩)
      (show (129051904:ℕ)≤130100480 ∧ 56060≤(primeWindow 129051904 130100480).card from ⟨by decide,batch_count_129051904⟩)))
      (join_prime_count_bounds (show (130100480:ℕ)≤131149056 ∧ 56201≤(primeWindow 130100480 131149056).card from ⟨by decide,batch_count_130100480⟩)
      (join_prime_count_bounds (show (131149056:ℕ)≤132197632 ∧ 56024≤(primeWindow 131149056 132197632).card from ⟨by decide,batch_count_131149056⟩)
      (show (132197632:ℕ)≤133246208 ∧ 55949≤(primeWindow 132197632 133246208).card from ⟨by decide,batch_count_132197632⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (133246208:ℕ)≤134294784 ∧ 56017≤(primeWindow 133246208 134294784).card from ⟨by decide,batch_count_133246208⟩)
      (join_prime_count_bounds (show (134294784:ℕ)≤135343360 ∧ 56106≤(primeWindow 134294784 135343360).card from ⟨by decide,batch_count_134294784⟩)
      (show (135343360:ℕ)≤136391936 ∧ 55837≤(primeWindow 135343360 136391936).card from ⟨by decide,batch_count_135343360⟩)))
      (join_prime_count_bounds (show (136391936:ℕ)≤137440512 ∧ 56074≤(primeWindow 136391936 137440512).card from ⟨by decide,batch_count_136391936⟩)
      (join_prime_count_bounds (show (137440512:ℕ)≤138489088 ∧ 55758≤(primeWindow 137440512 138489088).card from ⟨by decide,batch_count_137440512⟩)
      (show (138489088:ℕ)≤139537664 ∧ 55979≤(primeWindow 138489088 139537664).card from ⟨by decide,batch_count_138489088⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (139537664:ℕ)≤140586240 ∧ 55877≤(primeWindow 139537664 140586240).card from ⟨by decide,batch_count_139537664⟩)
      (join_prime_count_bounds (show (140586240:ℕ)≤141634816 ∧ 55806≤(primeWindow 140586240 141634816).card from ⟨by decide,batch_count_140586240⟩)
      (show (141634816:ℕ)≤142683392 ∧ 55977≤(primeWindow 141634816 142683392).card from ⟨by decide,batch_count_141634816⟩)))
      (join_prime_count_bounds (show (142683392:ℕ)≤143731968 ∧ 56025≤(primeWindow 142683392 143731968).card from ⟨by decide,batch_count_142683392⟩)
      (join_prime_count_bounds (show (143731968:ℕ)≤144780544 ∧ 55850≤(primeWindow 143731968 144780544).card from ⟨by decide,batch_count_143731968⟩)
      (show (144780544:ℕ)≤145829120 ∧ 55683≤(primeWindow 144780544 145829120).card from ⟨by decide,batch_count_144780544⟩)))))))).2

private theorem covered_to_96546048 {z : ℝ} (hz : 95497472≤z) (hZ : z≤96546048) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  exact upper_cell_95497472 hz hZ

private theorem covered_to_97594624 {z : ℝ} (hz : 95497472≤z) (hZ : z≤97594624) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤96546048
  · exact covered_to_96546048 hz h
  · exact upper_cell_96546048 (le_of_not_ge h) hZ

private theorem covered_to_98643200 {z : ℝ} (hz : 95497472≤z) (hZ : z≤98643200) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤97594624
  · exact covered_to_97594624 hz h
  · exact upper_cell_97594624 (le_of_not_ge h) hZ

private theorem covered_to_99691776 {z : ℝ} (hz : 95497472≤z) (hZ : z≤99691776) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤98643200
  · exact covered_to_98643200 hz h
  · exact upper_cell_98643200 (le_of_not_ge h) hZ

private theorem covered_to_100740352 {z : ℝ} (hz : 95497472≤z) (hZ : z≤100740352) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤99691776
  · exact covered_to_99691776 hz h
  · exact upper_cell_99691776 (le_of_not_ge h) hZ

private theorem covered_to_101788928 {z : ℝ} (hz : 95497472≤z) (hZ : z≤101788928) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤100740352
  · exact covered_to_100740352 hz h
  · exact upper_cell_100740352 (le_of_not_ge h) hZ

private theorem covered_to_102837504 {z : ℝ} (hz : 95497472≤z) (hZ : z≤102837504) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤101788928
  · exact covered_to_101788928 hz h
  · exact upper_cell_101788928 (le_of_not_ge h) hZ

private theorem covered_to_103886080 {z : ℝ} (hz : 95497472≤z) (hZ : z≤103886080) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤102837504
  · exact covered_to_102837504 hz h
  · exact upper_cell_102837504 (le_of_not_ge h) hZ

private theorem covered_to_104934656 {z : ℝ} (hz : 95497472≤z) (hZ : z≤104934656) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤103886080
  · exact covered_to_103886080 hz h
  · exact upper_cell_103886080 (le_of_not_ge h) hZ

private theorem covered_to_105983232 {z : ℝ} (hz : 95497472≤z) (hZ : z≤105983232) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤104934656
  · exact covered_to_104934656 hz h
  · exact upper_cell_104934656 (le_of_not_ge h) hZ

private theorem covered_to_107031808 {z : ℝ} (hz : 95497472≤z) (hZ : z≤107031808) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤105983232
  · exact covered_to_105983232 hz h
  · exact upper_cell_105983232 (le_of_not_ge h) hZ

private theorem covered_to_108080384 {z : ℝ} (hz : 95497472≤z) (hZ : z≤108080384) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤107031808
  · exact covered_to_107031808 hz h
  · exact upper_cell_107031808 (le_of_not_ge h) hZ

private theorem covered_to_109128960 {z : ℝ} (hz : 95497472≤z) (hZ : z≤109128960) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤108080384
  · exact covered_to_108080384 hz h
  · exact upper_cell_108080384 (le_of_not_ge h) hZ

private theorem covered_to_110177536 {z : ℝ} (hz : 95497472≤z) (hZ : z≤110177536) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤109128960
  · exact covered_to_109128960 hz h
  · exact upper_cell_109128960 (le_of_not_ge h) hZ

private theorem covered_to_111226112 {z : ℝ} (hz : 95497472≤z) (hZ : z≤111226112) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤110177536
  · exact covered_to_110177536 hz h
  · exact upper_cell_110177536 (le_of_not_ge h) hZ

private theorem covered_to_112274688 {z : ℝ} (hz : 95497472≤z) (hZ : z≤112274688) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤111226112
  · exact covered_to_111226112 hz h
  · exact upper_cell_111226112 (le_of_not_ge h) hZ

private theorem covered_to_113323264 {z : ℝ} (hz : 95497472≤z) (hZ : z≤113323264) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤112274688
  · exact covered_to_112274688 hz h
  · exact upper_cell_112274688 (le_of_not_ge h) hZ

private theorem covered_to_114371840 {z : ℝ} (hz : 95497472≤z) (hZ : z≤114371840) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤113323264
  · exact covered_to_113323264 hz h
  · exact upper_cell_113323264 (le_of_not_ge h) hZ

private theorem covered_to_115420416 {z : ℝ} (hz : 95497472≤z) (hZ : z≤115420416) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤114371840
  · exact covered_to_114371840 hz h
  · exact upper_cell_114371840 (le_of_not_ge h) hZ

private theorem covered_to_116468992 {z : ℝ} (hz : 95497472≤z) (hZ : z≤116468992) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤115420416
  · exact covered_to_115420416 hz h
  · exact upper_cell_115420416 (le_of_not_ge h) hZ

private theorem covered_to_117517568 {z : ℝ} (hz : 95497472≤z) (hZ : z≤117517568) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤116468992
  · exact covered_to_116468992 hz h
  · exact upper_cell_116468992 (le_of_not_ge h) hZ

private theorem covered_to_118566144 {z : ℝ} (hz : 95497472≤z) (hZ : z≤118566144) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤117517568
  · exact covered_to_117517568 hz h
  · exact upper_cell_117517568 (le_of_not_ge h) hZ

private theorem covered_to_119614720 {z : ℝ} (hz : 95497472≤z) (hZ : z≤119614720) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤118566144
  · exact covered_to_118566144 hz h
  · exact upper_cell_118566144 (le_of_not_ge h) hZ

private theorem covered_to_120663296 {z : ℝ} (hz : 95497472≤z) (hZ : z≤120663296) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤119614720
  · exact covered_to_119614720 hz h
  · exact upper_cell_119614720 (le_of_not_ge h) hZ

private theorem covered_to_121711872 {z : ℝ} (hz : 95497472≤z) (hZ : z≤121711872) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤120663296
  · exact covered_to_120663296 hz h
  · exact upper_cell_120663296 (le_of_not_ge h) hZ

private theorem covered_to_122760448 {z : ℝ} (hz : 95497472≤z) (hZ : z≤122760448) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤121711872
  · exact covered_to_121711872 hz h
  · exact upper_cell_121711872 (le_of_not_ge h) hZ

private theorem covered_to_123809024 {z : ℝ} (hz : 95497472≤z) (hZ : z≤123809024) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤122760448
  · exact covered_to_122760448 hz h
  · exact upper_cell_122760448 (le_of_not_ge h) hZ

private theorem covered_to_124857600 {z : ℝ} (hz : 95497472≤z) (hZ : z≤124857600) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤123809024
  · exact covered_to_123809024 hz h
  · exact upper_cell_123809024 (le_of_not_ge h) hZ

private theorem covered_to_125906176 {z : ℝ} (hz : 95497472≤z) (hZ : z≤125906176) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤124857600
  · exact covered_to_124857600 hz h
  · exact upper_cell_124857600 (le_of_not_ge h) hZ

private theorem covered_to_126954752 {z : ℝ} (hz : 95497472≤z) (hZ : z≤126954752) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤125906176
  · exact covered_to_125906176 hz h
  · exact upper_cell_125906176 (le_of_not_ge h) hZ

private theorem covered_to_128003328 {z : ℝ} (hz : 95497472≤z) (hZ : z≤128003328) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤126954752
  · exact covered_to_126954752 hz h
  · exact upper_cell_126954752 (le_of_not_ge h) hZ

private theorem covered_to_129051904 {z : ℝ} (hz : 95497472≤z) (hZ : z≤129051904) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤128003328
  · exact covered_to_128003328 hz h
  · exact upper_cell_128003328 (le_of_not_ge h) hZ

private theorem covered_to_130100480 {z : ℝ} (hz : 95497472≤z) (hZ : z≤130100480) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤129051904
  · exact covered_to_129051904 hz h
  · exact upper_cell_129051904 (le_of_not_ge h) hZ

private theorem covered_to_131149056 {z : ℝ} (hz : 95497472≤z) (hZ : z≤131149056) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤130100480
  · exact covered_to_130100480 hz h
  · exact upper_cell_130100480 (le_of_not_ge h) hZ

private theorem covered_to_132197632 {z : ℝ} (hz : 95497472≤z) (hZ : z≤132197632) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤131149056
  · exact covered_to_131149056 hz h
  · exact upper_cell_131149056 (le_of_not_ge h) hZ

private theorem covered_to_133246208 {z : ℝ} (hz : 95497472≤z) (hZ : z≤133246208) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤132197632
  · exact covered_to_132197632 hz h
  · exact upper_cell_132197632 (le_of_not_ge h) hZ

private theorem covered_to_134294784 {z : ℝ} (hz : 95497472≤z) (hZ : z≤134294784) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤133246208
  · exact covered_to_133246208 hz h
  · exact upper_cell_133246208 (le_of_not_ge h) hZ

private theorem covered_to_135343360 {z : ℝ} (hz : 95497472≤z) (hZ : z≤135343360) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤134294784
  · exact covered_to_134294784 hz h
  · exact upper_cell_134294784 (le_of_not_ge h) hZ

private theorem covered_to_136391936 {z : ℝ} (hz : 95497472≤z) (hZ : z≤136391936) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤135343360
  · exact covered_to_135343360 hz h
  · exact upper_cell_135343360 (le_of_not_ge h) hZ

private theorem covered_to_137440512 {z : ℝ} (hz : 95497472≤z) (hZ : z≤137440512) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤136391936
  · exact covered_to_136391936 hz h
  · exact upper_cell_136391936 (le_of_not_ge h) hZ

private theorem covered_to_138489088 {z : ℝ} (hz : 95497472≤z) (hZ : z≤138489088) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤137440512
  · exact covered_to_137440512 hz h
  · exact upper_cell_137440512 (le_of_not_ge h) hZ

private theorem covered_to_139537664 {z : ℝ} (hz : 95497472≤z) (hZ : z≤139537664) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤138489088
  · exact covered_to_138489088 hz h
  · exact upper_cell_138489088 (le_of_not_ge h) hZ

private theorem covered_to_140586240 {z : ℝ} (hz : 95497472≤z) (hZ : z≤140586240) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤139537664
  · exact covered_to_139537664 hz h
  · exact upper_cell_139537664 (le_of_not_ge h) hZ

private theorem covered_to_141634816 {z : ℝ} (hz : 95497472≤z) (hZ : z≤141634816) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤140586240
  · exact covered_to_140586240 hz h
  · exact upper_cell_140586240 (le_of_not_ge h) hZ

private theorem covered_to_142683392 {z : ℝ} (hz : 95497472≤z) (hZ : z≤142683392) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤141634816
  · exact covered_to_141634816 hz h
  · exact upper_cell_141634816 (le_of_not_ge h) hZ

private theorem covered_to_143731968 {z : ℝ} (hz : 95497472≤z) (hZ : z≤143731968) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤142683392
  · exact covered_to_142683392 hz h
  · exact upper_cell_142683392 (le_of_not_ge h) hZ

private theorem covered_to_144780544 {z : ℝ} (hz : 95497472≤z) (hZ : z≤144780544) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤143731968
  · exact covered_to_143731968 hz h
  · exact upper_cell_143731968 (le_of_not_ge h) hZ

private theorem covered_to_145829120 {z : ℝ} (hz : 95497472≤z) (hZ : z≤145829120) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤144780544
  · exact covered_to_144780544 hz h
  · exact upper_cell_144780544 (le_of_not_ge h) hZ

theorem mertens_upper_at_145829120 : mertensProduct 145829120≤(29906303755938448/10^18:ℚ) :=
  bound_145829120

/-- The packed prime counts establish both sieve-density bounds through
the final interval checked from the Mertens ledger. -/
theorem v_upper_95497472_to_154300000 {z : ℝ} (hz : 95497472≤z) (hZ : z≤154300000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤145829120
  · exact covered_to_145829120 hz h
  · exact upper_on_mertens_cell (a:=145829120) (b:=154300000)
      (d:=(29906303755938448/10^18:ℚ)) (U:=(1885440932/10^8:ℚ))
      (by decide) (le_of_not_ge h) hZ bound_145829120
      (dyadic_log_upper (k:=3) (m:=19287500) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem v_band_finite_through_154300000 {z : ℝ} (hz : 19≤z) (hZ : z≤154300000) : Pass96.VBand z := by
  by_cases h : z≤101000000
  · exact Pass210.v_band_finite_or_exp49_div_two hz (Or.inl h)
  · exact ⟨(Pass100.lower_both_global hz).2,
      (v_upper_95497472_to_154300000 (by linarith only [lt_of_not_ge h]) hZ).1⟩

end
end TwinJacobsthal.Pass211
