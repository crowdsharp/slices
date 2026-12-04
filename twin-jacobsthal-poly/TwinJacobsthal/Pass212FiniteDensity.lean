import TwinJacobsthal.Pass211FiniteDensity
import TwinJacobsthal.Pass212Batches145829120
import TwinJacobsthal.Pass212Batches146877696
import TwinJacobsthal.Pass212Batches147926272
import TwinJacobsthal.Pass212Batches148974848
import TwinJacobsthal.Pass212Batches150023424
import TwinJacobsthal.Pass212Batches151072000
import TwinJacobsthal.Pass212Batches152120576
import TwinJacobsthal.Pass212Batches153169152
import TwinJacobsthal.Pass212Batches154217728
import TwinJacobsthal.Pass212Batches155266304
import TwinJacobsthal.Pass212Batches156314880
import TwinJacobsthal.Pass212Batches157363456
import TwinJacobsthal.Pass212Batches158412032
import TwinJacobsthal.Pass212Batches159460608
import TwinJacobsthal.Pass212Batches160509184
import TwinJacobsthal.Pass212Batches161557760
import TwinJacobsthal.Pass212Batches162606336
import TwinJacobsthal.Pass212Batches163654912
import TwinJacobsthal.Pass212Batches164703488
import TwinJacobsthal.Pass212Batches165752064
import TwinJacobsthal.Pass212Batches166800640
import TwinJacobsthal.Pass212Batches167849216
import TwinJacobsthal.Pass212Batches168897792
import TwinJacobsthal.Pass212Batches169946368
import TwinJacobsthal.Pass212Batches170994944
import TwinJacobsthal.Pass212Batches172043520
import TwinJacobsthal.Pass212Batches173092096
import TwinJacobsthal.Pass212Batches174140672
import TwinJacobsthal.Pass212Batches175189248
import TwinJacobsthal.Pass212Batches176237824
import TwinJacobsthal.Pass212Batches177286400
import TwinJacobsthal.Pass212Batches178334976
import TwinJacobsthal.Pass212Batches179383552
import TwinJacobsthal.Pass212Batches180432128
import TwinJacobsthal.Pass212Batches181480704
import TwinJacobsthal.Pass212Batches182529280
import TwinJacobsthal.Pass212Batches183577856
import TwinJacobsthal.Pass212Batches184626432
import TwinJacobsthal.Pass212Batches185675008
import TwinJacobsthal.Pass212Batches186723584
import TwinJacobsthal.Pass212Batches187772160
import TwinJacobsthal.Pass212Batches188820736
import TwinJacobsthal.Pass212Batches189869312
import TwinJacobsthal.Pass212Batches190917888
import TwinJacobsthal.Pass212Batches191966464
import TwinJacobsthal.Pass212Batches193015040
import TwinJacobsthal.Pass212Batches194063616
import TwinJacobsthal.Pass212Batches195112192
import TwinJacobsthal.Pass212Batches196160768
import TwinJacobsthal.Pass212Batches197209344
import TwinJacobsthal.Pass212Batches198257920
import TwinJacobsthal.Pass212Batches199306496
import TwinJacobsthal.Pass212Batches200355072
import TwinJacobsthal.Pass212Batches201403648
import TwinJacobsthal.Pass212Batches202452224
import TwinJacobsthal.Pass212Batches203500800
import TwinJacobsthal.Pass212Batches204549376
import TwinJacobsthal.Pass212Batches205597952
import TwinJacobsthal.Pass212Batches206646528
import TwinJacobsthal.Pass212Batches207695104
import TwinJacobsthal.Pass212Batches208743680
import TwinJacobsthal.Pass212Batches209792256
import TwinJacobsthal.Pass212Batches210840832
import TwinJacobsthal.Pass212Batches211889408
import TwinJacobsthal.Pass212Batches212937984
import TwinJacobsthal.Pass212Batches213986560
import TwinJacobsthal.Pass212Batches215035136
import TwinJacobsthal.Pass212Batches216083712
import TwinJacobsthal.Pass212Batches217132288
import TwinJacobsthal.Pass212Batches218180864
import TwinJacobsthal.Pass212Batches219229440
import TwinJacobsthal.Pass212Batches220278016
import TwinJacobsthal.Pass212Batches221326592
import TwinJacobsthal.Pass212Batches222375168
import TwinJacobsthal.Pass212Batches223423744
import TwinJacobsthal.Pass212Batches224472320
import TwinJacobsthal.Pass212Batches225520896
import TwinJacobsthal.Pass212Batches226569472
import TwinJacobsthal.Pass212Batches227618048
import TwinJacobsthal.Pass212Batches228666624
import TwinJacobsthal.Pass212Batches229715200
import TwinJacobsthal.Pass212Batches230763776
import TwinJacobsthal.Pass212Batches231812352
import TwinJacobsthal.Pass212Batches232860928
import TwinJacobsthal.Pass212Batches233909504
import TwinJacobsthal.Pass212Batches234958080
import TwinJacobsthal.Pass212Batches236006656
import TwinJacobsthal.Pass212Batches237055232
import TwinJacobsthal.Pass212Batches238103808
import TwinJacobsthal.Pass212Batches239152384
import TwinJacobsthal.Pass212Batches240200960
import TwinJacobsthal.Pass212Batches241249536
import TwinJacobsthal.Pass212Batches242298112
import TwinJacobsthal.Pass212Batches243346688
import TwinJacobsthal.Pass212Batches244395264
import TwinJacobsthal.Pass212Batches245443840

namespace TwinJacobsthal.Pass212
open Oppermann Pass210
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem bound_145829120 : mertensProduct 145829120≤(29906303755938448/10^18:ℚ) :=
  Pass211.mertens_upper_at_145829120

private theorem bound_146877696 : mertensProduct 146877696≤(29894939794670434/10^18:ℚ) :=
  advance_mertens_bound (a:=145829120) (b:=146877696) (c:=55822)
    (by decide) (by decide) batch_count_145829120 bound_145829120 (by decide +kernel)

private theorem upper_cell_145829120 {z : ℝ} (hz : 145829120≤z) (hZ : z≤146877696) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=145829120) (b:=146877696) (d:=(29906303755938448/10^18:ℚ)) (U:=(1880511080/10^8:ℚ))
    (by decide) hz hZ bound_145829120 (dyadic_log_upper (k:=3) (m:=18359712) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_147926272 : mertensProduct 147926272≤(29883661669310895/10^18:ℚ) :=
  advance_mertens_bound (a:=146877696) (b:=147926272) (c:=55817)
    (by decide) (by decide) batch_count_146877696 bound_146877696 (by decide +kernel)

private theorem upper_cell_146877696 {z : ℝ} (hz : 146877696≤z) (hZ : z≤147926272) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=146877696) (b:=147926272) (d:=(29894939794670434/10^18:ℚ)) (U:=(1881222455/10^8:ℚ))
    (by decide) hz hZ bound_146877696 (dyadic_log_upper (k:=3) (m:=18490784) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_148974848 : mertensProduct 148974848≤(29872490196073706/10^18:ℚ) :=
  advance_mertens_bound (a:=147926272) (b:=148974848) (c:=55702)
    (by decide) (by decide) batch_count_147926272 bound_147926272 (by decide +kernel)

private theorem upper_cell_147926272 {z : ℝ} (hz : 147926272≤z) (hZ : z≤148974848) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=147926272) (b:=148974848) (d:=(29883661669310895/10^18:ℚ)) (U:=(1881928805/10^8:ℚ))
    (by decide) hz hZ bound_147926272 (dyadic_log_upper (k:=3) (m:=18621856) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_150023424 : mertensProduct 150023424≤(29861419647702134/10^18:ℚ) :=
  advance_mertens_bound (a:=148974848) (b:=150023424) (c:=55608)
    (by decide) (by decide) batch_count_148974848 bound_148974848 (by decide +kernel)

private theorem upper_cell_148974848 {z : ℝ} (hz : 148974848≤z) (hZ : z≤150023424) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=148974848) (b:=150023424) (d:=(29872490196073706/10^18:ℚ)) (U:=(1882630201/10^8:ℚ))
    (by decide) hz hZ bound_148974848 (dyadic_log_upper (k:=3) (m:=18752928) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_151072000 : mertensProduct 151072000≤(29850435333933049/10^18:ℚ) :=
  advance_mertens_bound (a:=150023424) (b:=151072000) (c:=55581)
    (by decide) (by decide) batch_count_150023424 bound_150023424 (by decide +kernel)

private theorem upper_cell_150023424 {z : ℝ} (hz : 150023424≤z) (hZ : z≤151072000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=150023424) (b:=151072000) (d:=(29861419647702134/10^18:ℚ)) (U:=(1883326711/10^8:ℚ))
    (by decide) hz hZ bound_150023424 (dyadic_log_upper (k:=3) (m:=18884000) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_152120576 : mertensProduct 152120576≤(29839533480700184/10^18:ℚ) :=
  advance_mertens_bound (a:=151072000) (b:=152120576) (c:=55567)
    (by decide) (by decide) batch_count_151072000 bound_151072000 (by decide +kernel)

private theorem upper_cell_151072000 {z : ℝ} (hz : 151072000≤z) (hZ : z≤152120576) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=151072000) (b:=152120576) (d:=(29850435333933049/10^18:ℚ)) (U:=(1884018403/10^8:ℚ))
    (by decide) hz hZ bound_151072000 (dyadic_log_upper (k:=3) (m:=19015072) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_153169152 : mertensProduct 153169152≤(29828680794602438/10^18:ℚ) :=
  advance_mertens_bound (a:=152120576) (b:=153169152) (c:=55718)
    (by decide) (by decide) batch_count_152120576 bound_152120576 (by decide +kernel)

private theorem upper_cell_152120576 {z : ℝ} (hz : 152120576≤z) (hZ : z≤153169152) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=152120576) (b:=153169152) (d:=(29839533480700184/10^18:ℚ)) (U:=(1884705344/10^8:ℚ))
    (by decide) hz hZ bound_152120576 (dyadic_log_upper (k:=3) (m:=19146144) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_154217728 : mertensProduct 154217728≤(29817933842061374/10^18:ℚ) :=
  advance_mertens_bound (a:=153169152) (b:=154217728) (c:=55573)
    (by decide) (by decide) batch_count_153169152 bound_153169152 (by decide +kernel)

private theorem upper_cell_153169152 {z : ℝ} (hz : 153169152≤z) (hZ : z≤154217728) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=153169152) (b:=154217728) (d:=(29828680794602438/10^18:ℚ)) (U:=(1885387599/10^8:ℚ))
    (by decide) hz hZ bound_153169152 (dyadic_log_upper (k:=3) (m:=19277216) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_155266304 : mertensProduct 155266304≤(29807257541650974/10^18:ℚ) :=
  advance_mertens_bound (a:=154217728) (b:=155266304) (c:=55603)
    (by decide) (by decide) batch_count_154217728 bound_154217728 (by decide +kernel)

private theorem upper_cell_154217728 {z : ℝ} (hz : 154217728≤z) (hZ : z≤155266304) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=154217728) (b:=155266304) (d:=(29817933842061374/10^18:ℚ)) (U:=(1886065230/10^8:ℚ))
    (by decide) hz hZ bound_154217728 (dyadic_log_upper (k:=3) (m:=19408288) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_156314880 : mertensProduct 156314880≤(29796639296845391/10^18:ℚ) :=
  advance_mertens_bound (a:=155266304) (b:=156314880) (c:=55694)
    (by decide) (by decide) batch_count_155266304 bound_155266304 (by decide +kernel)

private theorem upper_cell_155266304 {z : ℝ} (hz : 155266304≤z) (hZ : z≤156314880) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=155266304) (b:=156314880) (d:=(29807257541650974/10^18:ℚ)) (U:=(1886738300/10^8:ℚ))
    (by decide) hz hZ bound_155266304 (dyadic_log_upper (k:=3) (m:=19539360) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_157363456 : mertensProduct 157363456≤(29786129999863767/10^18:ℚ) :=
  advance_mertens_bound (a:=156314880) (b:=157363456) (c:=55512)
    (by decide) (by decide) batch_count_156314880 bound_156314880 (by decide +kernel)

private theorem upper_cell_156314880 {z : ℝ} (hz : 156314880≤z) (hZ : z≤157363456) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=156314880) (b:=157363456) (d:=(29796639296845391/10^18:ℚ)) (U:=(1887406870/10^8:ℚ))
    (by decide) hz hZ bound_156314880 (dyadic_log_upper (k:=3) (m:=19670432) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_158412032 : mertensProduct 158412032≤(29775682659123679/10^18:ℚ) :=
  advance_mertens_bound (a:=157363456) (b:=158412032) (c:=55572)
    (by decide) (by decide) batch_count_157363456 bound_157363456 (by decide +kernel)

private theorem upper_cell_157363456 {z : ℝ} (hz : 157363456≤z) (hZ : z≤158412032) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=157363456) (b:=158412032) (d:=(29786129999863767/10^18:ℚ)) (U:=(1888071000/10^8:ℚ))
    (by decide) hz hZ bound_157363456 (dyadic_log_upper (k:=3) (m:=19801504) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_159460608 : mertensProduct 159460608≤(29765333778717142/10^18:ℚ) :=
  advance_mertens_bound (a:=158412032) (b:=159460608) (c:=55432)
    (by decide) (by decide) batch_count_158412032 bound_158412032 (by decide +kernel)

private theorem upper_cell_158412032 {z : ℝ} (hz : 158412032≤z) (hZ : z≤159460608) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=158412032) (b:=159460608) (d:=(29775682659123679/10^18:ℚ)) (U:=(1888730748/10^8:ℚ))
    (by decide) hz hZ bound_158412032 (dyadic_log_upper (k:=3) (m:=19932576) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_160509184 : mertensProduct 160509184≤(29755025479740141/10^18:ℚ) :=
  advance_mertens_bound (a:=159460608) (b:=160509184) (c:=55597)
    (by decide) (by decide) batch_count_159460608 bound_159460608 (by decide +kernel)

private theorem upper_cell_159460608 {z : ℝ} (hz : 159460608≤z) (hZ : z≤160509184) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=159460608) (b:=160509184) (d:=(29765333778717142/10^18:ℚ)) (U:=(1889386173/10^8:ℚ))
    (by decide) hz hZ bound_159460608 (dyadic_log_upper (k:=3) (m:=20063648) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_161557760 : mertensProduct 161557760≤(29744819656695828/10^18:ℚ) :=
  advance_mertens_bound (a:=160509184) (b:=161557760) (c:=55423)
    (by decide) (by decide) batch_count_160509184 bound_160509184 (by decide +kernel)

private theorem upper_cell_160509184 {z : ℝ} (hz : 160509184≤z) (hZ : z≤161557760) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=160509184) (b:=161557760) (d:=(29755025479740141/10^18:ℚ)) (U:=(1890037329/10^8:ℚ))
    (by decide) hz hZ bound_160509184 (dyadic_log_upper (k:=3) (m:=20194720) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_162606336 : mertensProduct 162606336≤(29734684576131139/10^18:ℚ) :=
  advance_mertens_bound (a:=161557760) (b:=162606336) (c:=55415)
    (by decide) (by decide) batch_count_161557760 bound_161557760 (by decide +kernel)

private theorem upper_cell_161557760 {z : ℝ} (hz : 161557760≤z) (hZ : z≤162606336) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=161557760) (b:=162606336) (d:=(29744819656695828/10^18:ℚ)) (U:=(1890684273/10^8:ℚ))
    (by decide) hz hZ bound_161557760 (dyadic_log_upper (k:=3) (m:=20325792) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_163654912 : mertensProduct 163654912≤(29724585523597625/10^18:ℚ) :=
  advance_mertens_bound (a:=162606336) (b:=163654912) (c:=55593)
    (by decide) (by decide) batch_count_162606336 bound_162606336 (by decide +kernel)

private theorem upper_cell_162606336 {z : ℝ} (hz : 162606336≤z) (hZ : z≤163654912) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=162606336) (b:=163654912) (d:=(29734684576131139/10^18:ℚ)) (U:=(1891327058/10^8:ℚ))
    (by decide) hz hZ bound_162606336 (dyadic_log_upper (k:=3) (m:=20456864) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_164703488 : mertensProduct 164703488≤(29714581405774808/10^18:ℚ) :=
  advance_mertens_bound (a:=163654912) (b:=164703488) (c:=55442)
    (by decide) (by decide) batch_count_163654912 bound_163654912 (by decide +kernel)

private theorem upper_cell_163654912 {z : ℝ} (hz : 163654912≤z) (hZ : z≤164703488) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=163654912) (b:=164703488) (d:=(29724585523597625/10^18:ℚ)) (U:=(1891965738/10^8:ℚ))
    (by decide) hz hZ bound_163654912 (dyadic_log_upper (k:=3) (m:=20587936) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_165752064 : mertensProduct 165752064≤(29704690685010064/10^18:ℚ) :=
  advance_mertens_bound (a:=164703488) (b:=165752064) (c:=55181)
    (by decide) (by decide) batch_count_164703488 bound_164703488 (by decide +kernel)

private theorem upper_cell_164703488 {z : ℝ} (hz : 164703488≤z) (hZ : z≤165752064) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=164703488) (b:=165752064) (d:=(29714581405774808/10^18:ℚ)) (U:=(1892600364/10^8:ℚ))
    (by decide) hz hZ bound_164703488 (dyadic_log_upper (k:=3) (m:=20719008) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_166800640 : mertensProduct 166800640≤(29694803271484472/10^18:ℚ) :=
  advance_mertens_bound (a:=165752064) (b:=166800640) (c:=55530)
    (by decide) (by decide) batch_count_165752064 bound_165752064 (by decide +kernel)

private theorem upper_cell_165752064 {z : ℝ} (hz : 165752064≤z) (hZ : z≤166800640) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=165752064) (b:=166800640) (d:=(29704690685010064/10^18:ℚ)) (U:=(1893230989/10^8:ℚ))
    (by decide) hz hZ bound_165752064 (dyadic_log_upper (k:=3) (m:=20850080) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_167849216 : mertensProduct 167849216≤(29685011305324889/10^18:ℚ) :=
  advance_mertens_bound (a:=166800640) (b:=167849216) (c:=55358)
    (by decide) (by decide) batch_count_166800640 bound_166800640 (by decide +kernel)

private theorem upper_cell_166800640 {z : ℝ} (hz : 166800640≤z) (hZ : z≤167849216) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=166800640) (b:=167849216) (d:=(29694803271484472/10^18:ℚ)) (U:=(1893857662/10^8:ℚ))
    (by decide) hz hZ bound_166800640 (dyadic_log_upper (k:=3) (m:=20981152) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_168897792 : mertensProduct 168897792≤(29675276302026439/10^18:ℚ) :=
  advance_mertens_bound (a:=167849216) (b:=168897792) (c:=55398)
    (by decide) (by decide) batch_count_167849216 bound_167849216 (by decide +kernel)

private theorem upper_cell_167849216 {z : ℝ} (hz : 167849216≤z) (hZ : z≤168897792) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=167849216) (b:=168897792) (d:=(29685011305324889/10^18:ℚ)) (U:=(1894480431/10^8:ℚ))
    (by decide) hz hZ bound_167849216 (dyadic_log_upper (k:=3) (m:=21112224) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_169946368 : mertensProduct 169946368≤(29665594402739791/10^18:ℚ) :=
  advance_mertens_bound (a:=168897792) (b:=169946368) (c:=55456)
    (by decide) (by decide) batch_count_168897792 bound_168897792 (by decide +kernel)

private theorem upper_cell_168897792 {z : ℝ} (hz : 168897792≤z) (hZ : z≤169946368) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=168897792) (b:=169946368) (d:=(29675276302026439/10^18:ℚ)) (U:=(1895099347/10^8:ℚ))
    (by decide) hz hZ bound_168897792 (dyadic_log_upper (k:=3) (m:=21243296) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_170994944 : mertensProduct 170994944≤(29656005181836988/10^18:ℚ) :=
  advance_mertens_bound (a:=169946368) (b:=170994944) (c:=55282)
    (by decide) (by decide) batch_count_169946368 bound_169946368 (by decide +kernel)

private theorem upper_cell_169946368 {z : ℝ} (hz : 169946368≤z) (hZ : z≤170994944) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=169946368) (b:=170994944) (d:=(29665594402739791/10^18:ℚ)) (U:=(1895714455/10^8:ℚ))
    (by decide) hz hZ bound_169946368 (dyadic_log_upper (k:=3) (m:=21374368) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_172043520 : mertensProduct 172043520≤(29646447321061302/10^18:ℚ) :=
  advance_mertens_bound (a:=170994944) (b:=172043520) (c:=55457)
    (by decide) (by decide) batch_count_170994944 bound_170994944 (by decide +kernel)

private theorem upper_cell_170994944 {z : ℝ} (hz : 170994944≤z) (hZ : z≤172043520) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=170994944) (b:=172043520) (d:=(29656005181836988/10^18:ℚ)) (U:=(1896325803/10^8:ℚ))
    (by decide) hz hZ bound_170994944 (dyadic_log_upper (k:=3) (m:=21505440) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_173092096 : mertensProduct 173092096≤(29636983287795696/10^18:ℚ) :=
  advance_mertens_bound (a:=172043520) (b:=173092096) (c:=55265)
    (by decide) (by decide) batch_count_172043520 bound_172043520 (by decide +kernel)

private theorem upper_cell_172043520 {z : ℝ} (hz : 172043520≤z) (hZ : z≤173092096) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=172043520) (b:=173092096) (d:=(29646447321061302/10^18:ℚ)) (U:=(1896933436/10^8:ℚ))
    (by decide) hz hZ bound_172043520 (dyadic_log_upper (k:=3) (m:=21636512) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_174140672 : mertensProduct 174140672≤(29627563242751572/10^18:ℚ) :=
  advance_mertens_bound (a:=173092096) (b:=174140672) (c:=55359)
    (by decide) (by decide) batch_count_173092096 bound_173092096 (by decide +kernel)

private theorem upper_cell_173092096 {z : ℝ} (hz : 173092096≤z) (hZ : z≤174140672) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=173092096) (b:=174140672) (d:=(29636983287795696/10^18:ℚ)) (U:=(1897537400/10^8:ℚ))
    (by decide) hz hZ bound_173092096 (dyadic_log_upper (k:=3) (m:=21767584) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_175189248 : mertensProduct 175189248≤(29618247687794961/10^18:ℚ) :=
  advance_mertens_bound (a:=174140672) (b:=175189248) (c:=55092)
    (by decide) (by decide) batch_count_174140672 bound_174140672 (by decide +kernel)

private theorem upper_cell_174140672 {z : ℝ} (hz : 174140672≤z) (hZ : z≤175189248) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=174140672) (b:=175189248) (d:=(29627563242751572/10^18:ℚ)) (U:=(1898137737/10^8:ℚ))
    (by decide) hz hZ bound_174140672 (dyadic_log_upper (k:=3) (m:=21898656) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_176237824 : mertensProduct 176237824≤(29608951147904456/10^18:ℚ) :=
  advance_mertens_bound (a:=175189248) (b:=176237824) (c:=55326)
    (by decide) (by decide) batch_count_175189248 bound_175189248 (by decide +kernel)

private theorem upper_cell_175189248 {z : ℝ} (hz : 175189248≤z) (hZ : z≤176237824) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=175189248) (b:=176237824) (d:=(29618247687794961/10^18:ℚ)) (U:=(1898734492/10^8:ℚ))
    (by decide) hz hZ bound_175189248 (dyadic_log_upper (k:=3) (m:=22029728) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_177286400 : mertensProduct 177286400≤(29599714655844390/10^18:ℚ) :=
  advance_mertens_bound (a:=176237824) (b:=177286400) (c:=55313)
    (by decide) (by decide) batch_count_176237824 bound_176237824 (by decide +kernel)

private theorem upper_cell_176237824 {z : ℝ} (hz : 176237824≤z) (hZ : z≤177286400) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=176237824) (b:=177286400) (d:=(29608951147904456/10^18:ℚ)) (U:=(1899327707/10^8:ℚ))
    (by decide) hz hZ bound_176237824 (dyadic_log_upper (k:=3) (m:=22160800) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_178334976 : mertensProduct 178334976≤(29590543624905249/10^18:ℚ) :=
  advance_mertens_bound (a:=177286400) (b:=178334976) (c:=55263)
    (by decide) (by decide) batch_count_177286400 bound_177286400 (by decide +kernel)

private theorem upper_cell_177286400 {z : ℝ} (hz : 177286400≤z) (hZ : z≤178334976) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=177286400) (b:=178334976) (d:=(29599714655844390/10^18:ℚ)) (U:=(1899917423/10^8:ℚ))
    (by decide) hz hZ bound_177286400 (dyadic_log_upper (k:=3) (m:=22291872) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_179383552 : mertensProduct 179383552≤(29581438254067649/10^18:ℚ) :=
  advance_mertens_bound (a:=178334976) (b:=179383552) (c:=55207)
    (by decide) (by decide) batch_count_178334976 bound_178334976 (by decide +kernel)

private theorem upper_cell_178334976 {z : ℝ} (hz : 178334976≤z) (hZ : z≤179383552) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=178334976) (b:=179383552) (d:=(29590543624905249/10^18:ℚ)) (U:=(1900503683/10^8:ℚ))
    (by decide) hz hZ bound_178334976 (dyadic_log_upper (k:=3) (m:=22422944) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_180432128 : mertensProduct 180432128≤(29572387756793488/10^18:ℚ) :=
  advance_mertens_bound (a:=179383552) (b:=180432128) (c:=55212)
    (by decide) (by decide) batch_count_179383552 bound_179383552 (by decide +kernel)

private theorem upper_cell_179383552 {z : ℝ} (hz : 179383552≤z) (hZ : z≤180432128) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=179383552) (b:=180432128) (d:=(29581438254067649/10^18:ℚ)) (U:=(1901086525/10^8:ℚ))
    (by decide) hz hZ bound_179383552 (dyadic_log_upper (k:=3) (m:=22554016) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_181480704 : mertensProduct 181480704≤(29563429927542647/10^18:ℚ) :=
  advance_mertens_bound (a:=180432128) (b:=181480704) (c:=54981)
    (by decide) (by decide) batch_count_180432128 bound_180432128 (by decide +kernel)

private theorem upper_cell_180432128 {z : ℝ} (hz : 180432128≤z) (hZ : z≤181480704) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=180432128) (b:=181480704) (d:=(29572387756793488/10^18:ℚ)) (U:=(1901665990/10^8:ℚ))
    (by decide) hz hZ bound_180432128 (dyadic_log_upper (k:=3) (m:=22685088) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_182529280 : mertensProduct 182529280≤(29554529810598067/10^18:ℚ) :=
  advance_mertens_bound (a:=181480704) (b:=182529280) (c:=54959)
    (by decide) (by decide) batch_count_181480704 bound_181480704 (by decide +kernel)

private theorem upper_cell_181480704 {z : ℝ} (hz : 181480704≤z) (hZ : z≤182529280) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=181480704) (b:=182529280) (d:=(29563429927542647/10^18:ℚ)) (U:=(1902242116/10^8:ℚ))
    (by decide) hz hZ bound_181480704 (dyadic_log_upper (k:=3) (m:=22816160) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_183577856 : mertensProduct 183577856≤(29545670793943582/10^18:ℚ) :=
  advance_mertens_bound (a:=182529280) (b:=183577856) (c:=55036)
    (by decide) (by decide) batch_count_182529280 bound_182529280 (by decide +kernel)

private theorem upper_cell_182529280 {z : ℝ} (hz : 182529280≤z) (hZ : z≤183577856) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=182529280) (b:=183577856) (d:=(29554529810598067/10^18:ℚ)) (U:=(1902814942/10^8:ℚ))
    (by decide) hz hZ bound_182529280 (dyadic_log_upper (k:=3) (m:=22947232) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_184626432 : mertensProduct 184626432≤(29536828568669310/10^18:ℚ) :=
  advance_mertens_bound (a:=183577856) (b:=184626432) (c:=55262)
    (by decide) (by decide) batch_count_183577856 bound_183577856 (by decide +kernel)

private theorem upper_cell_183577856 {z : ℝ} (hz : 183577856≤z) (hZ : z≤184626432) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=183577856) (b:=184626432) (d:=(29545670793943582/10^18:ℚ)) (U:=(1903384506/10^8:ℚ))
    (by decide) hz hZ bound_183577856 (dyadic_log_upper (k:=3) (m:=23078304) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_185675008 : mertensProduct 185675008≤(29528055282776973/10^18:ℚ) :=
  advance_mertens_bound (a:=184626432) (b:=185675008) (c:=55159)
    (by decide) (by decide) batch_count_184626432 bound_184626432 (by decide +kernel)

private theorem upper_cell_184626432 {z : ℝ} (hz : 184626432≤z) (hZ : z≤185675008) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=184626432) (b:=185675008) (d:=(29536828568669310/10^18:ℚ)) (U:=(1903950844/10^8:ℚ))
    (by decide) hz hZ bound_184626432 (dyadic_log_upper (k:=3) (m:=23209376) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_186723584 : mertensProduct 186723584≤(29519340014228257/10^18:ℚ) :=
  advance_mertens_bound (a:=185675008) (b:=186723584) (c:=55120)
    (by decide) (by decide) batch_count_185675008 bound_185675008 (by decide +kernel)

private theorem upper_cell_185675008 {z : ℝ} (hz : 185675008≤z) (hZ : z≤186723584) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=185675008) (b:=186723584) (d:=(29528055282776973/10^18:ℚ)) (U:=(1904513993/10^8:ℚ))
    (by decide) hz hZ bound_185675008 (dyadic_log_upper (k:=3) (m:=23340448) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_187772160 : mertensProduct 187772160≤(29510696710583450/10^18:ℚ) :=
  advance_mertens_bound (a:=186723584) (b:=187772160) (c:=54988)
    (by decide) (by decide) batch_count_186723584 bound_186723584 (by decide +kernel)

private theorem upper_cell_186723584 {z : ℝ} (hz : 186723584≤z) (hZ : z≤187772160) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=186723584) (b:=187772160) (d:=(29519340014228257/10^18:ℚ)) (U:=(1905073988/10^8:ℚ))
    (by decide) hz hZ bound_186723584 (dyadic_log_upper (k:=3) (m:=23471520) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_188820736 : mertensProduct 188820736≤(29502108134013198/10^18:ℚ) :=
  advance_mertens_bound (a:=187772160) (b:=188820736) (c:=54961)
    (by decide) (by decide) batch_count_187772160 bound_187772160 (by decide +kernel)

private theorem upper_cell_187772160 {z : ℝ} (hz : 187772160≤z) (hZ : z≤188820736) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=187772160) (b:=188820736) (d:=(29510696710583450/10^18:ℚ)) (U:=(1905630864/10^8:ℚ))
    (by decide) hz hZ bound_187772160 (dyadic_log_upper (k:=3) (m:=23602592) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_189869312 : mertensProduct 189869312≤(29493554555506453/10^18:ℚ) :=
  advance_mertens_bound (a:=188820736) (b:=189869312) (c:=55057)
    (by decide) (by decide) batch_count_188820736 bound_188820736 (by decide +kernel)

private theorem upper_cell_188820736 {z : ℝ} (hz : 188820736≤z) (hZ : z≤189869312) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=188820736) (b:=189869312) (d:=(29502108134013198/10^18:ℚ)) (U:=(1906184657/10^8:ℚ))
    (by decide) hz hZ bound_188820736 (dyadic_log_upper (k:=3) (m:=23733664) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_190917888 : mertensProduct 190917888≤(29485068021250556/10^18:ℚ) :=
  advance_mertens_bound (a:=189869312) (b:=190917888) (c:=54943)
    (by decide) (by decide) batch_count_189869312 bound_189869312 (by decide +kernel)

private theorem upper_cell_189869312 {z : ℝ} (hz : 189869312≤z) (hZ : z≤190917888) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=189869312) (b:=190917888) (d:=(29493554555506453/10^18:ℚ)) (U:=(1906735399/10^8:ℚ))
    (by decide) hz hZ bound_189869312 (dyadic_log_upper (k:=3) (m:=23864736) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_191966464 : mertensProduct 191966464≤(29476654986554920/10^18:ℚ) :=
  advance_mertens_bound (a:=190917888) (b:=191966464) (c:=54782)
    (by decide) (by decide) batch_count_190917888 bound_190917888 (by decide +kernel)

private theorem upper_cell_190917888 {z : ℝ} (hz : 190917888≤z) (hZ : z≤191966464) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=190917888) (b:=191966464) (d:=(29485068021250556/10^18:ℚ)) (U:=(1907283125/10^8:ℚ))
    (by decide) hz hZ bound_190917888 (dyadic_log_upper (k:=3) (m:=23995808) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_193015040 : mertensProduct 193015040≤(29468246067656675/10^18:ℚ) :=
  advance_mertens_bound (a:=191966464) (b:=193015040) (c:=55070)
    (by decide) (by decide) batch_count_191966464 bound_191966464 (by decide +kernel)

private theorem upper_cell_191966464 {z : ℝ} (hz : 191966464≤z) (hZ : z≤193015040) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=191966464) (b:=193015040) (d:=(29476654986554920/10^18:ℚ)) (U:=(1907827868/10^8:ℚ))
    (by decide) hz hZ bound_191966464 (dyadic_log_upper (k:=3) (m:=24126880) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_194063616 : mertensProduct 194063616≤(29459891643196935/10^18:ℚ) :=
  advance_mertens_bound (a:=193015040) (b:=194063616) (c:=55026)
    (by decide) (by decide) batch_count_193015040 bound_193015040 (by decide +kernel)

private theorem upper_cell_193015040 {z : ℝ} (hz : 193015040≤z) (hZ : z≤194063616) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=193015040) (b:=194063616) (d:=(29468246067656675/10^18:ℚ)) (U:=(1908369659/10^8:ℚ))
    (by decide) hz hZ bound_193015040 (dyadic_log_upper (k:=3) (m:=24257952) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_195112192 : mertensProduct 195112192≤(29451580994950188/10^18:ℚ) :=
  advance_mertens_bound (a:=194063616) (b:=195112192) (c:=55049)
    (by decide) (by decide) batch_count_194063616 bound_194063616 (by decide +kernel)

private theorem upper_cell_194063616 {z : ℝ} (hz : 194063616≤z) (hZ : z≤195112192) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=194063616) (b:=195112192) (d:=(29459891643196935/10^18:ℚ)) (U:=(1908908530/10^8:ℚ))
    (by decide) hz hZ bound_194063616 (dyadic_log_upper (k:=3) (m:=24389024) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_196160768 : mertensProduct 196160768≤(29443354321186109/10^18:ℚ) :=
  advance_mertens_bound (a:=195112192) (b:=196160768) (c:=54801)
    (by decide) (by decide) batch_count_195112192 bound_195112192 (by decide +kernel)

private theorem upper_cell_195112192 {z : ℝ} (hz : 195112192≤z) (hZ : z≤196160768) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=195112192) (b:=196160768) (d:=(29451580994950188/10^18:ℚ)) (U:=(1909444513/10^8:ℚ))
    (by decide) hz hZ bound_195112192 (dyadic_log_upper (k:=3) (m:=24520096) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_197209344 : mertensProduct 197209344≤(29435175907756333/10^18:ℚ) :=
  advance_mertens_bound (a:=196160768) (b:=197209344) (c:=54786)
    (by decide) (by decide) batch_count_196160768 bound_196160768 (by decide +kernel)

private theorem upper_cell_196160768 {z : ℝ} (hz : 196160768≤z) (hZ : z≤197209344) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=196160768) (b:=197209344) (d:=(29443354321186109/10^18:ℚ)) (U:=(1909977639/10^8:ℚ))
    (by decide) hz hZ bound_196160768 (dyadic_log_upper (k:=3) (m:=24651168) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_198257920 : mertensProduct 198257920≤(29427057697628951/10^18:ℚ) :=
  advance_mertens_bound (a:=197209344) (b:=198257920) (c:=54687)
    (by decide) (by decide) batch_count_197209344 bound_197209344 (by decide +kernel)

private theorem upper_cell_197209344 {z : ℝ} (hz : 197209344≤z) (hZ : z≤198257920) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=197209344) (b:=198257920) (d:=(29435175907756333/10^18:ℚ)) (U:=(1910507937/10^8:ℚ))
    (by decide) hz hZ bound_197209344 (dyadic_log_upper (k:=3) (m:=24782240) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_199306496 : mertensProduct 199306496≤(29418952979544641/10^18:ℚ) :=
  advance_mertens_bound (a:=198257920) (b:=199306496) (c:=54900)
    (by decide) (by decide) batch_count_198257920 bound_198257920 (by decide +kernel)

private theorem upper_cell_198257920 {z : ℝ} (hz : 198257920≤z) (hZ : z≤199306496) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=198257920) (b:=199306496) (d:=(29427057697628951/10^18:ℚ)) (U:=(1911035438/10^8:ℚ))
    (by decide) hz hZ bound_198257920 (dyadic_log_upper (k:=3) (m:=24913312) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_200355072 : mertensProduct 200355072≤(29410881149400189/10^18:ℚ) :=
  advance_mertens_bound (a:=199306496) (b:=200355072) (c:=54980)
    (by decide) (by decide) batch_count_199306496 bound_199306496 (by decide +kernel)

private theorem upper_cell_199306496 {z : ℝ} (hz : 199306496≤z) (hZ : z≤200355072) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=199306496) (b:=200355072) (d:=(29418952979544641/10^18:ℚ)) (U:=(1911560172/10^8:ℚ))
    (by decide) hz hZ bound_199306496 (dyadic_log_upper (k:=3) (m:=25044384) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_201403648 : mertensProduct 201403648≤(29402875731835586/10^18:ℚ) :=
  advance_mertens_bound (a:=200355072) (b:=201403648) (c:=54828)
    (by decide) (by decide) batch_count_200355072 bound_200355072 (by decide +kernel)

private theorem upper_cell_200355072 {z : ℝ} (hz : 200355072≤z) (hZ : z≤201403648) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=200355072) (b:=201403648) (d:=(29410881149400189/10^18:ℚ)) (U:=(1912082166/10^8:ℚ))
    (by decide) hz hZ bound_200355072 (dyadic_log_upper (k:=3) (m:=25175456) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_202452224 : mertensProduct 202452224≤(29394914084639335/10^18:ℚ) :=
  advance_mertens_bound (a:=201403648) (b:=202452224) (c:=54827)
    (by decide) (by decide) batch_count_201403648 bound_201403648 (by decide +kernel)

private theorem upper_cell_201403648 {z : ℝ} (hz : 201403648≤z) (hZ : z≤202452224) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=201403648) (b:=202452224) (d:=(29402875731835586/10^18:ℚ)) (U:=(1912601449/10^8:ℚ))
    (by decide) hz hZ bound_201403648 (dyadic_log_upper (k:=3) (m:=25306528) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_203500800 : mertensProduct 203500800≤(29387001088002370/10^18:ℚ) :=
  advance_mertens_bound (a:=202452224) (b:=203500800) (c:=54789)
    (by decide) (by decide) batch_count_202452224 bound_202452224 (by decide +kernel)

private theorem upper_cell_202452224 {z : ℝ} (hz : 202452224≤z) (hZ : z≤203500800) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=202452224) (b:=203500800) (d:=(29394914084639335/10^18:ℚ)) (U:=(1913118050/10^8:ℚ))
    (by decide) hz hZ bound_202452224 (dyadic_log_upper (k:=3) (m:=25437600) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_204549376 : mertensProduct 204549376≤(29379126747745910/10^18:ℚ) :=
  advance_mertens_bound (a:=203500800) (b:=204549376) (c:=54817)
    (by decide) (by decide) batch_count_203500800 bound_203500800 (by decide +kernel)

private theorem upper_cell_203500800 {z : ℝ} (hz : 203500800≤z) (hZ : z≤204549376) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=203500800) (b:=204549376) (d:=(29387001088002370/10^18:ℚ)) (U:=(1913631996/10^8:ℚ))
    (by decide) hz hZ bound_203500800 (dyadic_log_upper (k:=3) (m:=25568672) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_205597952 : mertensProduct 205597952≤(29371296518630826/10^18:ℚ) :=
  advance_mertens_bound (a:=204549376) (b:=205597952) (c:=54804)
    (by decide) (by decide) batch_count_204549376 bound_204549376 (by decide +kernel)

private theorem upper_cell_204549376 {z : ℝ} (hz : 204549376≤z) (hZ : z≤205597952) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=204549376) (b:=205597952) (d:=(29379126747745910/10^18:ℚ)) (U:=(1914143314/10^8:ℚ))
    (by decide) hz hZ bound_204549376 (dyadic_log_upper (k:=3) (m:=25699744) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_206646528 : mertensProduct 206646528≤(29363519034475805/10^18:ℚ) :=
  advance_mertens_bound (a:=205597952) (b:=206646528) (c:=54727)
    (by decide) (by decide) batch_count_205597952 bound_205597952 (by decide +kernel)

private theorem upper_cell_205597952 {z : ℝ} (hz : 205597952≤z) (hZ : z≤206646528) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=205597952) (b:=206646528) (d:=(29371296518630826/10^18:ℚ)) (U:=(1914652030/10^8:ℚ))
    (by decide) hz hZ bound_205597952 (dyadic_log_upper (k:=3) (m:=25830816) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_207695104 : mertensProduct 207695104≤(29355757983907592/10^18:ℚ) :=
  advance_mertens_bound (a:=206646528) (b:=207695104) (c:=54903)
    (by decide) (by decide) batch_count_206646528 bound_206646528 (by decide +kernel)

private theorem upper_cell_206646528 {z : ℝ} (hz : 206646528≤z) (hZ : z≤207695104) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=206646528) (b:=207695104) (d:=(29363519034475805/10^18:ℚ)) (U:=(1915158172/10^8:ℚ))
    (by decide) hz hZ bound_206646528 (dyadic_log_upper (k:=3) (m:=25961888) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_208743680 : mertensProduct 208743680≤(29348080695586218/10^18:ℚ) :=
  advance_mertens_bound (a:=207695104) (b:=208743680) (c:=54599)
    (by decide) (by decide) batch_count_207695104 bound_207695104 (by decide +kernel)

private theorem upper_cell_207695104 {z : ℝ} (hz : 207695104≤z) (hZ : z≤208743680) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=207695104) (b:=208743680) (d:=(29355757983907592/10^18:ℚ)) (U:=(1915661765/10^8:ℚ))
    (by decide) hz hZ bound_207695104 (dyadic_log_upper (k:=3) (m:=26092960) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_209792256 : mertensProduct 209792256≤(29340402515267110/10^18:ℚ) :=
  advance_mertens_bound (a:=208743680) (b:=209792256) (c:=54894)
    (by decide) (by decide) batch_count_208743680 bound_208743680 (by decide +kernel)

private theorem upper_cell_208743680 {z : ℝ} (hz : 208743680≤z) (hZ : z≤209792256) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=208743680) (b:=209792256) (d:=(29348080695586218/10^18:ℚ)) (U:=(1916162835/10^8:ℚ))
    (by decide) hz hZ bound_208743680 (dyadic_log_upper (k:=3) (m:=26224032) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_210840832 : mertensProduct 210840832≤(29332811120899073/10^18:ℚ) :=
  advance_mertens_bound (a:=209792256) (b:=210840832) (c:=54559)
    (by decide) (by decide) batch_count_209792256 bound_209792256 (by decide +kernel)

private theorem upper_cell_209792256 {z : ℝ} (hz : 209792256≤z) (hZ : z≤210840832) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=209792256) (b:=210840832) (d:=(29340402515267110/10^18:ℚ)) (U:=(1916661406/10^8:ℚ))
    (by decide) hz hZ bound_209792256 (dyadic_log_upper (k:=3) (m:=26355104) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_211889408 : mertensProduct 211889408≤(29325231563864890/10^18:ℚ) :=
  advance_mertens_bound (a:=210840832) (b:=211889408) (c:=54759)
    (by decide) (by decide) batch_count_210840832 bound_210840832 (by decide +kernel)

private theorem upper_cell_210840832 {z : ℝ} (hz : 210840832≤z) (hZ : z≤211889408) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=210840832) (b:=211889408) (d:=(29332811120899073/10^18:ℚ)) (U:=(1917157504/10^8:ℚ))
    (by decide) hz hZ bound_210840832 (dyadic_log_upper (k:=3) (m:=26486176) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_212937984 : mertensProduct 212937984≤(29317709311467136/10^18:ℚ) :=
  advance_mertens_bound (a:=211889408) (b:=212937984) (c:=54628)
    (by decide) (by decide) batch_count_211889408 bound_211889408 (by decide +kernel)

private theorem upper_cell_211889408 {z : ℝ} (hz : 211889408≤z) (hZ : z≤212937984) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=211889408) (b:=212937984) (d:=(29325231563864890/10^18:ℚ)) (U:=(1917651153/10^8:ℚ))
    (by decide) hz hZ bound_211889408 (dyadic_log_upper (k:=3) (m:=26617248) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_213986560 : mertensProduct 213986560≤(29310232546602472/10^18:ℚ) :=
  advance_mertens_bound (a:=212937984) (b:=213986560) (c:=54579)
    (by decide) (by decide) batch_count_212937984 bound_212937984 (by decide +kernel)

private theorem upper_cell_212937984 {z : ℝ} (hz : 212937984≤z) (hZ : z≤213986560) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=212937984) (b:=213986560) (d:=(29317709311467136/10^18:ℚ)) (U:=(1918142377/10^8:ℚ))
    (by decide) hz hZ bound_212937984 (dyadic_log_upper (k:=3) (m:=26748320) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_215035136 : mertensProduct 215035136≤(29302762110150330/10^18:ℚ) :=
  advance_mertens_bound (a:=213986560) (b:=215035136) (c:=54814)
    (by decide) (by decide) batch_count_213986560 bound_213986560 (by decide +kernel)

private theorem upper_cell_213986560 {z : ℝ} (hz : 213986560≤z) (hZ : z≤215035136) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=213986560) (b:=215035136) (d:=(29310232546602472/10^18:ℚ)) (U:=(1918631200/10^8:ℚ))
    (by decide) hz hZ bound_213986560 (dyadic_log_upper (k:=3) (m:=26879392) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_216083712 : mertensProduct 216083712≤(29295351913776261/10^18:ℚ) :=
  advance_mertens_bound (a:=215035136) (b:=216083712) (c:=54651)
    (by decide) (by decide) batch_count_215035136 bound_215035136 (by decide +kernel)

private theorem upper_cell_215035136 {z : ℝ} (hz : 215035136≤z) (hZ : z≤216083712) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=215035136) (b:=216083712) (d:=(29302762110150330/10^18:ℚ)) (U:=(1919117645/10^8:ℚ))
    (by decide) hz hZ bound_215035136 (dyadic_log_upper (k:=3) (m:=27010464) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_217132288 : mertensProduct 217132288≤(29287999595934091/10^18:ℚ) :=
  advance_mertens_bound (a:=216083712) (b:=217132288) (c:=54501)
    (by decide) (by decide) batch_count_216083712 bound_216083712 (by decide +kernel)

private theorem upper_cell_216083712 {z : ℝ} (hz : 216083712≤z) (hZ : z≤217132288) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=216083712) (b:=217132288) (d:=(29295351913776261/10^18:ℚ)) (U:=(1919601736/10^8:ℚ))
    (by decide) hz hZ bound_216083712 (dyadic_log_upper (k:=3) (m:=27141536) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_218180864 : mertensProduct 218180864≤(29280662570037989/10^18:ℚ) :=
  advance_mertens_bound (a:=217132288) (b:=218180864) (c:=54664)
    (by decide) (by decide) batch_count_217132288 bound_217132288 (by decide +kernel)

private theorem upper_cell_217132288 {z : ℝ} (hz : 217132288≤z) (hZ : z≤218180864) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=217132288) (b:=218180864) (d:=(29287999595934091/10^18:ℚ)) (U:=(1920083494/10^8:ℚ))
    (by decide) hz hZ bound_217132288 (dyadic_log_upper (k:=3) (m:=27272608) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_219229440 : mertensProduct 219229440≤(29273373678434458/10^18:ℚ) :=
  advance_mertens_bound (a:=218180864) (b:=219229440) (c:=54580)
    (by decide) (by decide) batch_count_218180864 bound_218180864 (by decide +kernel)

private theorem upper_cell_218180864 {z : ℝ} (hz : 218180864≤z) (hZ : z≤219229440) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=218180864) (b:=219229440) (d:=(29280662570037989/10^18:ℚ)) (U:=(1920562942/10^8:ℚ))
    (by decide) hz hZ bound_218180864 (dyadic_log_upper (k:=3) (m:=27403680) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_220278016 : mertensProduct 220278016≤(29266140417034795/10^18:ℚ) :=
  advance_mertens_bound (a:=219229440) (b:=220278016) (c:=54436)
    (by decide) (by decide) batch_count_219229440 bound_219229440 (by decide +kernel)

private theorem upper_cell_219229440 {z : ℝ} (hz : 219229440≤z) (hZ : z≤220278016) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=219229440) (b:=220278016) (d:=(29273373678434458/10^18:ℚ)) (U:=(1921040103/10^8:ℚ))
    (by decide) hz hZ bound_219229440 (dyadic_log_upper (k:=3) (m:=27534752) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_221326592 : mertensProduct 221326592≤(29258919535730418/10^18:ℚ) :=
  advance_mertens_bound (a:=220278016) (b:=221326592) (c:=54615)
    (by decide) (by decide) batch_count_220278016 bound_220278016 (by decide +kernel)

private theorem upper_cell_220278016 {z : ℝ} (hz : 220278016≤z) (hZ : z≤221326592) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=220278016) (b:=221326592) (d:=(29266140417034795/10^18:ℚ)) (U:=(1921514997/10^8:ℚ))
    (by decide) hz hZ bound_220278016 (dyadic_log_upper (k:=3) (m:=27665824) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_222375168 : mertensProduct 222375168≤(29251740654909460/10^18:ℚ) :=
  advance_mertens_bound (a:=221326592) (b:=222375168) (c:=54568)
    (by decide) (by decide) batch_count_221326592 bound_221326592 (by decide +kernel)

private theorem upper_cell_221326592 {z : ℝ} (hz : 221326592≤z) (hZ : z≤222375168) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=221326592) (b:=222375168) (d:=(29258919535730418/10^18:ℚ)) (U:=(1921987647/10^8:ℚ))
    (by decide) hz hZ bound_221326592 (dyadic_log_upper (k:=3) (m:=27796896) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_223423744 : mertensProduct 223423744≤(29244575486914436/10^18:ℚ) :=
  advance_mertens_bound (a:=222375168) (b:=223423744) (c:=54734)
    (by decide) (by decide) batch_count_222375168 bound_222375168 (by decide +kernel)

private theorem upper_cell_222375168 {z : ℝ} (hz : 222375168≤z) (hZ : z≤223423744) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=222375168) (b:=223423744) (d:=(29251740654909460/10^18:ℚ)) (U:=(1922458074/10^8:ℚ))
    (by decide) hz hZ bound_222375168 (dyadic_log_upper (k:=3) (m:=27927968) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_224472320 : mertensProduct 224472320≤(29237463637046351/10^18:ℚ) :=
  advance_mertens_bound (a:=223423744) (b:=224472320) (c:=54595)
    (by decide) (by decide) batch_count_223423744 bound_223423744 (by decide +kernel)

private theorem upper_cell_223423744 {z : ℝ} (hz : 223423744≤z) (hZ : z≤224472320) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=223423744) (b:=224472320) (d:=(29244575486914436/10^18:ℚ)) (U:=(1922926297/10^8:ℚ))
    (by decide) hz hZ bound_223423744 (dyadic_log_upper (k:=3) (m:=28059040) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_225520896 : mertensProduct 225520896≤(29230423252135219/10^18:ℚ) :=
  advance_mertens_bound (a:=224472320) (b:=225520896) (c:=54312)
    (by decide) (by decide) batch_count_224472320 bound_224472320 (by decide +kernel)

private theorem upper_cell_224472320 {z : ℝ} (hz : 224472320≤z) (hZ : z≤225520896) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=224472320) (b:=225520896) (d:=(29237463637046351/10^18:ℚ)) (U:=(1923392339/10^8:ℚ))
    (by decide) hz hZ bound_224472320 (dyadic_log_upper (k:=3) (m:=28190112) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_226569472 : mertensProduct 226569472≤(29223382953839802/10^18:ℚ) :=
  advance_mertens_bound (a:=225520896) (b:=226569472) (c:=54577)
    (by decide) (by decide) batch_count_225520896 bound_225520896 (by decide +kernel)

private theorem upper_cell_225520896 {z : ℝ} (hz : 225520896≤z) (hZ : z≤226569472) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=225520896) (b:=226569472) (d:=(29230423252135219/10^18:ℚ)) (U:=(1923856219/10^8:ℚ))
    (by decide) hz hZ bound_225520896 (dyadic_log_upper (k:=3) (m:=28321184) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_227618048 : mertensProduct 227618048≤(29216383446891008/10^18:ℚ) :=
  advance_mertens_bound (a:=226569472) (b:=227618048) (c:=54525)
    (by decide) (by decide) batch_count_226569472 bound_226569472 (by decide +kernel)

private theorem upper_cell_226569472 {z : ℝ} (hz : 226569472≤z) (hZ : z≤227618048) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=226569472) (b:=227618048) (d:=(29223382953839802/10^18:ℚ)) (U:=(1924317957/10^8:ℚ))
    (by decide) hz hZ bound_226569472 (dyadic_log_upper (k:=3) (m:=28452256) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_228666624 : mertensProduct 228666624≤(29209435329790907/10^18:ℚ) :=
  advance_mertens_bound (a:=227618048) (b:=228666624) (c:=54387)
    (by decide) (by decide) batch_count_227618048 bound_227618048 (by decide +kernel)

private theorem upper_cell_227618048 {z : ℝ} (hz : 227618048≤z) (hZ : z≤228666624) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=227618048) (b:=228666624) (d:=(29216383446891008/10^18:ℚ)) (U:=(1924777573/10^8:ℚ))
    (by decide) hz hZ bound_227618048 (dyadic_log_upper (k:=3) (m:=28583328) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_229715200 : mertensProduct 229715200≤(29202513069318203/10^18:ℚ) :=
  advance_mertens_bound (a:=228666624) (b:=229715200) (c:=54446)
    (by decide) (by decide) batch_count_228666624 bound_228666624 (by decide +kernel)

private theorem upper_cell_228666624 {z : ℝ} (hz : 228666624≤z) (hZ : z≤229715200) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=228666624) (b:=229715200) (d:=(29209435329790907/10^18:ℚ)) (U:=(1925235086/10^8:ℚ))
    (by decide) hz hZ bound_228666624 (dyadic_log_upper (k:=3) (m:=28714400) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_230763776 : mertensProduct 230763776≤(29195605800504940/10^18:ℚ) :=
  advance_mertens_bound (a:=229715200) (b:=230763776) (c:=54589)
    (by decide) (by decide) batch_count_229715200 bound_229715200 (by decide +kernel)

private theorem upper_cell_229715200 {z : ℝ} (hz : 229715200≤z) (hZ : z≤230763776) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=229715200) (b:=230763776) (d:=(29202513069318203/10^18:ℚ)) (U:=(1925690515/10^8:ℚ))
    (by decide) hz hZ bound_229715200 (dyadic_log_upper (k:=3) (m:=28845472) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_231812352 : mertensProduct 231812352≤(29188745501141016/10^18:ℚ) :=
  advance_mertens_bound (a:=230763776) (b:=231812352) (c:=54477)
    (by decide) (by decide) batch_count_230763776 bound_230763776 (by decide +kernel)

private theorem upper_cell_230763776 {z : ℝ} (hz : 230763776≤z) (hZ : z≤231812352) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=230763776) (b:=231812352) (d:=(29195605800504940/10^18:ℚ)) (U:=(1926143880/10^8:ℚ))
    (by decide) hz hZ bound_230763776 (dyadic_log_upper (k:=3) (m:=28976544) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_232860928 : mertensProduct 232860928≤(29181929224299461/10^18:ℚ) :=
  advance_mertens_bound (a:=231812352) (b:=232860928) (c:=54385)
    (by decide) (by decide) batch_count_231812352 bound_231812352 (by decide +kernel)

private theorem upper_cell_231812352 {z : ℝ} (hz : 231812352≤z) (hZ : z≤232860928) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=231812352) (b:=232860928) (d:=(29188745501141016/10^18:ℚ)) (U:=(1926595199/10^8:ℚ))
    (by decide) hz hZ bound_231812352 (dyadic_log_upper (k:=3) (m:=29107616) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_233909504 : mertensProduct 233909504≤(29175179385044080/10^18:ℚ) :=
  advance_mertens_bound (a:=232860928) (b:=233909504) (c:=54110)
    (by decide) (by decide) batch_count_232860928 bound_232860928 (by decide +kernel)

private theorem upper_cell_232860928 {z : ℝ} (hz : 232860928≤z) (hZ : z≤233909504) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=232860928) (b:=233909504) (d:=(29181929224299461/10^18:ℚ)) (U:=(1927044490/10^8:ℚ))
    (by decide) hz hZ bound_232860928 (dyadic_log_upper (k:=3) (m:=29238688) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_234958080 : mertensProduct 234958080≤(29168405107236404/10^18:ℚ) :=
  advance_mertens_bound (a:=233909504) (b:=234958080) (c:=54562)
    (by decide) (by decide) batch_count_233909504 bound_233909504 (by decide +kernel)

private theorem upper_cell_233909504 {z : ℝ} (hz : 233909504≤z) (hZ : z≤234958080) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=233909504) (b:=234958080) (d:=(29175179385044080/10^18:ℚ)) (U:=(1927491771/10^8:ℚ))
    (by decide) hz hZ bound_233909504 (dyadic_log_upper (k:=3) (m:=29369760) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_236006656 : mertensProduct 236006656≤(29161679788781792/10^18:ℚ) :=
  advance_mertens_bound (a:=234958080) (b:=236006656) (c:=54422)
    (by decide) (by decide) batch_count_234958080 bound_234958080 (by decide +kernel)

private theorem upper_cell_234958080 {z : ℝ} (hz : 234958080≤z) (hZ : z≤236006656) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=234958080) (b:=236006656) (d:=(29168405107236404/10^18:ℚ)) (U:=(1927937061/10^8:ℚ))
    (by decide) hz hZ bound_234958080 (dyadic_log_upper (k:=3) (m:=29500832) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_237055232 : mertensProduct 237055232≤(29154973460261693/10^18:ℚ) :=
  advance_mertens_bound (a:=236006656) (b:=237055232) (c:=54522)
    (by decide) (by decide) batch_count_236006656 bound_236006656 (by decide +kernel)

private theorem upper_cell_236006656 {z : ℝ} (hz : 236006656≤z) (hZ : z≤237055232) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=236006656) (b:=237055232) (d:=(29161679788781792/10^18:ℚ)) (U:=(1928380376/10^8:ℚ))
    (by decide) hz hZ bound_236006656 (dyadic_log_upper (k:=3) (m:=29631904) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_238103808 : mertensProduct 238103808≤(29148295994031646/10^18:ℚ) :=
  advance_mertens_bound (a:=237055232) (b:=238103808) (c:=54540)
    (by decide) (by decide) batch_count_237055232 bound_237055232 (by decide +kernel)

private theorem upper_cell_237055232 {z : ℝ} (hz : 237055232≤z) (hZ : z≤238103808) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=237055232) (b:=238103808) (d:=(29154973460261693/10^18:ℚ)) (U:=(1928821736/10^8:ℚ))
    (by decide) hz hZ bound_237055232 (dyadic_log_upper (k:=3) (m:=29762976) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_239152384 : mertensProduct 239152384≤(29141677229372116/10^18:ℚ) :=
  advance_mertens_bound (a:=238103808) (b:=239152384) (c:=54311)
    (by decide) (by decide) batch_count_238103808 bound_238103808 (by decide +kernel)

private theorem upper_cell_238103808 {z : ℝ} (hz : 238103808≤z) (hZ : z≤239152384) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=238103808) (b:=239152384) (d:=(29148295994031646/10^18:ℚ)) (U:=(1929261155/10^8:ℚ))
    (by decide) hz hZ bound_238103808 (dyadic_log_upper (k:=3) (m:=29894048) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_240200960 : mertensProduct 240200960≤(29135080360829402/10^18:ℚ) :=
  advance_mertens_bound (a:=239152384) (b:=240200960) (c:=54381)
    (by decide) (by decide) batch_count_239152384 bound_239152384 (by decide +kernel)

private theorem upper_cell_239152384 {z : ℝ} (hz : 239152384≤z) (hZ : z≤240200960) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=239152384) (b:=240200960) (d:=(29141677229372116/10^18:ℚ)) (U:=(1929698653/10^8:ℚ))
    (by decide) hz hZ bound_239152384 (dyadic_log_upper (k:=3) (m:=30025120) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_241249536 : mertensProduct 241249536≤(29128499884411476/10^18:ℚ) :=
  advance_mertens_bound (a:=240200960) (b:=241249536) (c:=54495)
    (by decide) (by decide) batch_count_240200960 bound_240200960 (by decide +kernel)

private theorem upper_cell_240200960 {z : ℝ} (hz : 240200960≤z) (hZ : z≤241249536) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=240200960) (b:=241249536) (d:=(29135080360829402/10^18:ℚ)) (U:=(1930134245/10^8:ℚ))
    (by decide) hz hZ bound_240200960 (dyadic_log_upper (k:=3) (m:=30156192) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_242298112 : mertensProduct 242298112≤(29121992390739905/10^18:ℚ) :=
  advance_mertens_bound (a:=241249536) (b:=242298112) (c:=54137)
    (by decide) (by decide) batch_count_241249536 bound_241249536 (by decide +kernel)

private theorem upper_cell_241249536 {z : ℝ} (hz : 241249536≤z) (hZ : z≤242298112) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=241249536) (b:=242298112) (d:=(29128499884411476/10^18:ℚ)) (U:=(1930567947/10^8:ℚ))
    (by decide) hz hZ bound_241249536 (dyadic_log_upper (k:=3) (m:=30287264) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_243346688 : mertensProduct 243346688≤(29115501101432287/10^18:ℚ) :=
  advance_mertens_bound (a:=242298112) (b:=243346688) (c:=54248)
    (by decide) (by decide) batch_count_242298112 bound_242298112 (by decide +kernel)

private theorem upper_cell_242298112 {z : ℝ} (hz : 242298112≤z) (hZ : z≤243346688) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=242298112) (b:=243346688) (d:=(29121992390739905/10^18:ℚ)) (U:=(1930999777/10^8:ℚ))
    (by decide) hz hZ bound_242298112 (dyadic_log_upper (k:=3) (m:=30418336) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_244395264 : mertensProduct 244395264≤(29109046604264398/10^18:ℚ) :=
  advance_mertens_bound (a:=243346688) (b:=244395264) (c:=54185)
    (by decide) (by decide) batch_count_243346688 bound_243346688 (by decide +kernel)

private theorem upper_cell_243346688 {z : ℝ} (hz : 243346688≤z) (hZ : z≤244395264) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=243346688) (b:=244395264) (d:=(29115501101432287/10^18:ℚ)) (U:=(1931429751/10^8:ℚ))
    (by decide) hz hZ bound_243346688 (dyadic_log_upper (k:=3) (m:=30549408) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_245443840 : mertensProduct 245443840≤(29102574504949073/10^18:ℚ) :=
  advance_mertens_bound (a:=244395264) (b:=245443840) (c:=54578)
    (by decide) (by decide) batch_count_244395264 bound_244395264 (by decide +kernel)

private theorem upper_cell_244395264 {z : ℝ} (hz : 244395264≤z) (hZ : z≤245443840) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=244395264) (b:=245443840) (d:=(29109046604264398/10^18:ℚ)) (U:=(1931857883/10^8:ℚ))
    (by decide) hz hZ bound_244395264 (dyadic_log_upper (k:=3) (m:=30680480) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

private theorem bound_246492416 : mertensProduct 246492416≤(29096182243282827/10^18:ℚ) :=
  advance_mertens_bound (a:=245443840) (b:=246492416) (c:=54147)
    (by decide) (by decide) batch_count_245443840 bound_245443840 (by decide +kernel)

private theorem upper_cell_245443840 {z : ℝ} (hz : 245443840≤z) (hZ : z≤246492416) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 :=
  upper_on_mertens_cell (a:=245443840) (b:=246492416) (d:=(29102574504949073/10^18:ℚ)) (U:=(1932284191/10^8:ℚ))
    (by decide) hz hZ bound_245443840 (dyadic_log_upper (k:=3) (m:=30811552) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

/-- Lower bound on the complete prime count covered by the verified cells. -/
theorem verified_prime_count :
    5275124≤(primeWindow 145829120 246492416).card :=
  ((join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (145829120:ℕ)≤146877696 ∧ 55822≤(primeWindow 145829120 146877696).card from ⟨by decide,batch_count_145829120⟩)
      (join_prime_count_bounds (show (146877696:ℕ)≤147926272 ∧ 55817≤(primeWindow 146877696 147926272).card from ⟨by decide,batch_count_146877696⟩)
      (show (147926272:ℕ)≤148974848 ∧ 55702≤(primeWindow 147926272 148974848).card from ⟨by decide,batch_count_147926272⟩)))
      (join_prime_count_bounds (show (148974848:ℕ)≤150023424 ∧ 55608≤(primeWindow 148974848 150023424).card from ⟨by decide,batch_count_148974848⟩)
      (join_prime_count_bounds (show (150023424:ℕ)≤151072000 ∧ 55581≤(primeWindow 150023424 151072000).card from ⟨by decide,batch_count_150023424⟩)
      (show (151072000:ℕ)≤152120576 ∧ 55567≤(primeWindow 151072000 152120576).card from ⟨by decide,batch_count_151072000⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (152120576:ℕ)≤153169152 ∧ 55718≤(primeWindow 152120576 153169152).card from ⟨by decide,batch_count_152120576⟩)
      (join_prime_count_bounds (show (153169152:ℕ)≤154217728 ∧ 55573≤(primeWindow 153169152 154217728).card from ⟨by decide,batch_count_153169152⟩)
      (show (154217728:ℕ)≤155266304 ∧ 55603≤(primeWindow 154217728 155266304).card from ⟨by decide,batch_count_154217728⟩)))
      (join_prime_count_bounds (show (155266304:ℕ)≤156314880 ∧ 55694≤(primeWindow 155266304 156314880).card from ⟨by decide,batch_count_155266304⟩)
      (join_prime_count_bounds (show (156314880:ℕ)≤157363456 ∧ 55512≤(primeWindow 156314880 157363456).card from ⟨by decide,batch_count_156314880⟩)
      (show (157363456:ℕ)≤158412032 ∧ 55572≤(primeWindow 157363456 158412032).card from ⟨by decide,batch_count_157363456⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (158412032:ℕ)≤159460608 ∧ 55432≤(primeWindow 158412032 159460608).card from ⟨by decide,batch_count_158412032⟩)
      (join_prime_count_bounds (show (159460608:ℕ)≤160509184 ∧ 55597≤(primeWindow 159460608 160509184).card from ⟨by decide,batch_count_159460608⟩)
      (show (160509184:ℕ)≤161557760 ∧ 55423≤(primeWindow 160509184 161557760).card from ⟨by decide,batch_count_160509184⟩)))
      (join_prime_count_bounds (show (161557760:ℕ)≤162606336 ∧ 55415≤(primeWindow 161557760 162606336).card from ⟨by decide,batch_count_161557760⟩)
      (join_prime_count_bounds (show (162606336:ℕ)≤163654912 ∧ 55593≤(primeWindow 162606336 163654912).card from ⟨by decide,batch_count_162606336⟩)
      (show (163654912:ℕ)≤164703488 ∧ 55442≤(primeWindow 163654912 164703488).card from ⟨by decide,batch_count_163654912⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (164703488:ℕ)≤165752064 ∧ 55181≤(primeWindow 164703488 165752064).card from ⟨by decide,batch_count_164703488⟩)
      (join_prime_count_bounds (show (165752064:ℕ)≤166800640 ∧ 55530≤(primeWindow 165752064 166800640).card from ⟨by decide,batch_count_165752064⟩)
      (show (166800640:ℕ)≤167849216 ∧ 55358≤(primeWindow 166800640 167849216).card from ⟨by decide,batch_count_166800640⟩)))
      (join_prime_count_bounds (show (167849216:ℕ)≤168897792 ∧ 55398≤(primeWindow 167849216 168897792).card from ⟨by decide,batch_count_167849216⟩)
      (join_prime_count_bounds (show (168897792:ℕ)≤169946368 ∧ 55456≤(primeWindow 168897792 169946368).card from ⟨by decide,batch_count_168897792⟩)
      (show (169946368:ℕ)≤170994944 ∧ 55282≤(primeWindow 169946368 170994944).card from ⟨by decide,batch_count_169946368⟩))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (170994944:ℕ)≤172043520 ∧ 55457≤(primeWindow 170994944 172043520).card from ⟨by decide,batch_count_170994944⟩)
      (join_prime_count_bounds (show (172043520:ℕ)≤173092096 ∧ 55265≤(primeWindow 172043520 173092096).card from ⟨by decide,batch_count_172043520⟩)
      (show (173092096:ℕ)≤174140672 ∧ 55359≤(primeWindow 173092096 174140672).card from ⟨by decide,batch_count_173092096⟩)))
      (join_prime_count_bounds (show (174140672:ℕ)≤175189248 ∧ 55092≤(primeWindow 174140672 175189248).card from ⟨by decide,batch_count_174140672⟩)
      (join_prime_count_bounds (show (175189248:ℕ)≤176237824 ∧ 55326≤(primeWindow 175189248 176237824).card from ⟨by decide,batch_count_175189248⟩)
      (show (176237824:ℕ)≤177286400 ∧ 55313≤(primeWindow 176237824 177286400).card from ⟨by decide,batch_count_176237824⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (177286400:ℕ)≤178334976 ∧ 55263≤(primeWindow 177286400 178334976).card from ⟨by decide,batch_count_177286400⟩)
      (join_prime_count_bounds (show (178334976:ℕ)≤179383552 ∧ 55207≤(primeWindow 178334976 179383552).card from ⟨by decide,batch_count_178334976⟩)
      (show (179383552:ℕ)≤180432128 ∧ 55212≤(primeWindow 179383552 180432128).card from ⟨by decide,batch_count_179383552⟩)))
      (join_prime_count_bounds (show (180432128:ℕ)≤181480704 ∧ 54981≤(primeWindow 180432128 181480704).card from ⟨by decide,batch_count_180432128⟩)
      (join_prime_count_bounds (show (181480704:ℕ)≤182529280 ∧ 54959≤(primeWindow 181480704 182529280).card from ⟨by decide,batch_count_181480704⟩)
      (show (182529280:ℕ)≤183577856 ∧ 55036≤(primeWindow 182529280 183577856).card from ⟨by decide,batch_count_182529280⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (183577856:ℕ)≤184626432 ∧ 55262≤(primeWindow 183577856 184626432).card from ⟨by decide,batch_count_183577856⟩)
      (join_prime_count_bounds (show (184626432:ℕ)≤185675008 ∧ 55159≤(primeWindow 184626432 185675008).card from ⟨by decide,batch_count_184626432⟩)
      (show (185675008:ℕ)≤186723584 ∧ 55120≤(primeWindow 185675008 186723584).card from ⟨by decide,batch_count_185675008⟩)))
      (join_prime_count_bounds (show (186723584:ℕ)≤187772160 ∧ 54988≤(primeWindow 186723584 187772160).card from ⟨by decide,batch_count_186723584⟩)
      (join_prime_count_bounds (show (187772160:ℕ)≤188820736 ∧ 54961≤(primeWindow 187772160 188820736).card from ⟨by decide,batch_count_187772160⟩)
      (show (188820736:ℕ)≤189869312 ∧ 55057≤(primeWindow 188820736 189869312).card from ⟨by decide,batch_count_188820736⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (189869312:ℕ)≤190917888 ∧ 54943≤(primeWindow 189869312 190917888).card from ⟨by decide,batch_count_189869312⟩)
      (join_prime_count_bounds (show (190917888:ℕ)≤191966464 ∧ 54782≤(primeWindow 190917888 191966464).card from ⟨by decide,batch_count_190917888⟩)
      (show (191966464:ℕ)≤193015040 ∧ 55070≤(primeWindow 191966464 193015040).card from ⟨by decide,batch_count_191966464⟩)))
      (join_prime_count_bounds (show (193015040:ℕ)≤194063616 ∧ 55026≤(primeWindow 193015040 194063616).card from ⟨by decide,batch_count_193015040⟩)
      (join_prime_count_bounds (show (194063616:ℕ)≤195112192 ∧ 55049≤(primeWindow 194063616 195112192).card from ⟨by decide,batch_count_194063616⟩)
      (show (195112192:ℕ)≤196160768 ∧ 54801≤(primeWindow 195112192 196160768).card from ⟨by decide,batch_count_195112192⟩)))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (196160768:ℕ)≤197209344 ∧ 54786≤(primeWindow 196160768 197209344).card from ⟨by decide,batch_count_196160768⟩)
      (join_prime_count_bounds (show (197209344:ℕ)≤198257920 ∧ 54687≤(primeWindow 197209344 198257920).card from ⟨by decide,batch_count_197209344⟩)
      (show (198257920:ℕ)≤199306496 ∧ 54900≤(primeWindow 198257920 199306496).card from ⟨by decide,batch_count_198257920⟩)))
      (join_prime_count_bounds (show (199306496:ℕ)≤200355072 ∧ 54980≤(primeWindow 199306496 200355072).card from ⟨by decide,batch_count_199306496⟩)
      (join_prime_count_bounds (show (200355072:ℕ)≤201403648 ∧ 54828≤(primeWindow 200355072 201403648).card from ⟨by decide,batch_count_200355072⟩)
      (show (201403648:ℕ)≤202452224 ∧ 54827≤(primeWindow 201403648 202452224).card from ⟨by decide,batch_count_201403648⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (202452224:ℕ)≤203500800 ∧ 54789≤(primeWindow 202452224 203500800).card from ⟨by decide,batch_count_202452224⟩)
      (join_prime_count_bounds (show (203500800:ℕ)≤204549376 ∧ 54817≤(primeWindow 203500800 204549376).card from ⟨by decide,batch_count_203500800⟩)
      (show (204549376:ℕ)≤205597952 ∧ 54804≤(primeWindow 204549376 205597952).card from ⟨by decide,batch_count_204549376⟩)))
      (join_prime_count_bounds (show (205597952:ℕ)≤206646528 ∧ 54727≤(primeWindow 205597952 206646528).card from ⟨by decide,batch_count_205597952⟩)
      (join_prime_count_bounds (show (206646528:ℕ)≤207695104 ∧ 54903≤(primeWindow 206646528 207695104).card from ⟨by decide,batch_count_206646528⟩)
      (show (207695104:ℕ)≤208743680 ∧ 54599≤(primeWindow 207695104 208743680).card from ⟨by decide,batch_count_207695104⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (208743680:ℕ)≤209792256 ∧ 54894≤(primeWindow 208743680 209792256).card from ⟨by decide,batch_count_208743680⟩)
      (join_prime_count_bounds (show (209792256:ℕ)≤210840832 ∧ 54559≤(primeWindow 209792256 210840832).card from ⟨by decide,batch_count_209792256⟩)
      (show (210840832:ℕ)≤211889408 ∧ 54759≤(primeWindow 210840832 211889408).card from ⟨by decide,batch_count_210840832⟩)))
      (join_prime_count_bounds (show (211889408:ℕ)≤212937984 ∧ 54628≤(primeWindow 211889408 212937984).card from ⟨by decide,batch_count_211889408⟩)
      (join_prime_count_bounds (show (212937984:ℕ)≤213986560 ∧ 54579≤(primeWindow 212937984 213986560).card from ⟨by decide,batch_count_212937984⟩)
      (show (213986560:ℕ)≤215035136 ∧ 54814≤(primeWindow 213986560 215035136).card from ⟨by decide,batch_count_213986560⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (215035136:ℕ)≤216083712 ∧ 54651≤(primeWindow 215035136 216083712).card from ⟨by decide,batch_count_215035136⟩)
      (join_prime_count_bounds (show (216083712:ℕ)≤217132288 ∧ 54501≤(primeWindow 216083712 217132288).card from ⟨by decide,batch_count_216083712⟩)
      (show (217132288:ℕ)≤218180864 ∧ 54664≤(primeWindow 217132288 218180864).card from ⟨by decide,batch_count_217132288⟩)))
      (join_prime_count_bounds (show (218180864:ℕ)≤219229440 ∧ 54580≤(primeWindow 218180864 219229440).card from ⟨by decide,batch_count_218180864⟩)
      (join_prime_count_bounds (show (219229440:ℕ)≤220278016 ∧ 54436≤(primeWindow 219229440 220278016).card from ⟨by decide,batch_count_219229440⟩)
      (show (220278016:ℕ)≤221326592 ∧ 54615≤(primeWindow 220278016 221326592).card from ⟨by decide,batch_count_220278016⟩))))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (221326592:ℕ)≤222375168 ∧ 54568≤(primeWindow 221326592 222375168).card from ⟨by decide,batch_count_221326592⟩)
      (join_prime_count_bounds (show (222375168:ℕ)≤223423744 ∧ 54734≤(primeWindow 222375168 223423744).card from ⟨by decide,batch_count_222375168⟩)
      (show (223423744:ℕ)≤224472320 ∧ 54595≤(primeWindow 223423744 224472320).card from ⟨by decide,batch_count_223423744⟩)))
      (join_prime_count_bounds (show (224472320:ℕ)≤225520896 ∧ 54312≤(primeWindow 224472320 225520896).card from ⟨by decide,batch_count_224472320⟩)
      (join_prime_count_bounds (show (225520896:ℕ)≤226569472 ∧ 54577≤(primeWindow 225520896 226569472).card from ⟨by decide,batch_count_225520896⟩)
      (show (226569472:ℕ)≤227618048 ∧ 54525≤(primeWindow 226569472 227618048).card from ⟨by decide,batch_count_226569472⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (227618048:ℕ)≤228666624 ∧ 54387≤(primeWindow 227618048 228666624).card from ⟨by decide,batch_count_227618048⟩)
      (join_prime_count_bounds (show (228666624:ℕ)≤229715200 ∧ 54446≤(primeWindow 228666624 229715200).card from ⟨by decide,batch_count_228666624⟩)
      (show (229715200:ℕ)≤230763776 ∧ 54589≤(primeWindow 229715200 230763776).card from ⟨by decide,batch_count_229715200⟩)))
      (join_prime_count_bounds (show (230763776:ℕ)≤231812352 ∧ 54477≤(primeWindow 230763776 231812352).card from ⟨by decide,batch_count_230763776⟩)
      (join_prime_count_bounds (show (231812352:ℕ)≤232860928 ∧ 54385≤(primeWindow 231812352 232860928).card from ⟨by decide,batch_count_231812352⟩)
      (show (232860928:ℕ)≤233909504 ∧ 54110≤(primeWindow 232860928 233909504).card from ⟨by decide,batch_count_232860928⟩)))))
      (join_prime_count_bounds (join_prime_count_bounds (join_prime_count_bounds (show (233909504:ℕ)≤234958080 ∧ 54562≤(primeWindow 233909504 234958080).card from ⟨by decide,batch_count_233909504⟩)
      (join_prime_count_bounds (show (234958080:ℕ)≤236006656 ∧ 54422≤(primeWindow 234958080 236006656).card from ⟨by decide,batch_count_234958080⟩)
      (show (236006656:ℕ)≤237055232 ∧ 54522≤(primeWindow 236006656 237055232).card from ⟨by decide,batch_count_236006656⟩)))
      (join_prime_count_bounds (show (237055232:ℕ)≤238103808 ∧ 54540≤(primeWindow 237055232 238103808).card from ⟨by decide,batch_count_237055232⟩)
      (join_prime_count_bounds (show (238103808:ℕ)≤239152384 ∧ 54311≤(primeWindow 238103808 239152384).card from ⟨by decide,batch_count_238103808⟩)
      (show (239152384:ℕ)≤240200960 ∧ 54381≤(primeWindow 239152384 240200960).card from ⟨by decide,batch_count_239152384⟩))))
      (join_prime_count_bounds (join_prime_count_bounds (show (240200960:ℕ)≤241249536 ∧ 54495≤(primeWindow 240200960 241249536).card from ⟨by decide,batch_count_240200960⟩)
      (join_prime_count_bounds (show (241249536:ℕ)≤242298112 ∧ 54137≤(primeWindow 241249536 242298112).card from ⟨by decide,batch_count_241249536⟩)
      (show (242298112:ℕ)≤243346688 ∧ 54248≤(primeWindow 242298112 243346688).card from ⟨by decide,batch_count_242298112⟩)))
      (join_prime_count_bounds (show (243346688:ℕ)≤244395264 ∧ 54185≤(primeWindow 243346688 244395264).card from ⟨by decide,batch_count_243346688⟩)
      (join_prime_count_bounds (show (244395264:ℕ)≤245443840 ∧ 54578≤(primeWindow 244395264 245443840).card from ⟨by decide,batch_count_244395264⟩)
      (show (245443840:ℕ)≤246492416 ∧ 54147≤(primeWindow 245443840 246492416).card from ⟨by decide,batch_count_245443840⟩))))))))).2

private theorem covered_to_146877696 {z : ℝ} (hz : 145829120≤z) (hZ : z≤146877696) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  exact upper_cell_145829120 hz hZ

private theorem covered_to_147926272 {z : ℝ} (hz : 145829120≤z) (hZ : z≤147926272) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤146877696
  · exact covered_to_146877696 hz h
  · exact upper_cell_146877696 (le_of_not_ge h) hZ

private theorem covered_to_148974848 {z : ℝ} (hz : 145829120≤z) (hZ : z≤148974848) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤147926272
  · exact covered_to_147926272 hz h
  · exact upper_cell_147926272 (le_of_not_ge h) hZ

private theorem covered_to_150023424 {z : ℝ} (hz : 145829120≤z) (hZ : z≤150023424) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤148974848
  · exact covered_to_148974848 hz h
  · exact upper_cell_148974848 (le_of_not_ge h) hZ

private theorem covered_to_151072000 {z : ℝ} (hz : 145829120≤z) (hZ : z≤151072000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤150023424
  · exact covered_to_150023424 hz h
  · exact upper_cell_150023424 (le_of_not_ge h) hZ

private theorem covered_to_152120576 {z : ℝ} (hz : 145829120≤z) (hZ : z≤152120576) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤151072000
  · exact covered_to_151072000 hz h
  · exact upper_cell_151072000 (le_of_not_ge h) hZ

private theorem covered_to_153169152 {z : ℝ} (hz : 145829120≤z) (hZ : z≤153169152) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤152120576
  · exact covered_to_152120576 hz h
  · exact upper_cell_152120576 (le_of_not_ge h) hZ

private theorem covered_to_154217728 {z : ℝ} (hz : 145829120≤z) (hZ : z≤154217728) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤153169152
  · exact covered_to_153169152 hz h
  · exact upper_cell_153169152 (le_of_not_ge h) hZ

private theorem covered_to_155266304 {z : ℝ} (hz : 145829120≤z) (hZ : z≤155266304) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤154217728
  · exact covered_to_154217728 hz h
  · exact upper_cell_154217728 (le_of_not_ge h) hZ

private theorem covered_to_156314880 {z : ℝ} (hz : 145829120≤z) (hZ : z≤156314880) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤155266304
  · exact covered_to_155266304 hz h
  · exact upper_cell_155266304 (le_of_not_ge h) hZ

private theorem covered_to_157363456 {z : ℝ} (hz : 145829120≤z) (hZ : z≤157363456) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤156314880
  · exact covered_to_156314880 hz h
  · exact upper_cell_156314880 (le_of_not_ge h) hZ

private theorem covered_to_158412032 {z : ℝ} (hz : 145829120≤z) (hZ : z≤158412032) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤157363456
  · exact covered_to_157363456 hz h
  · exact upper_cell_157363456 (le_of_not_ge h) hZ

private theorem covered_to_159460608 {z : ℝ} (hz : 145829120≤z) (hZ : z≤159460608) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤158412032
  · exact covered_to_158412032 hz h
  · exact upper_cell_158412032 (le_of_not_ge h) hZ

private theorem covered_to_160509184 {z : ℝ} (hz : 145829120≤z) (hZ : z≤160509184) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤159460608
  · exact covered_to_159460608 hz h
  · exact upper_cell_159460608 (le_of_not_ge h) hZ

private theorem covered_to_161557760 {z : ℝ} (hz : 145829120≤z) (hZ : z≤161557760) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤160509184
  · exact covered_to_160509184 hz h
  · exact upper_cell_160509184 (le_of_not_ge h) hZ

private theorem covered_to_162606336 {z : ℝ} (hz : 145829120≤z) (hZ : z≤162606336) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤161557760
  · exact covered_to_161557760 hz h
  · exact upper_cell_161557760 (le_of_not_ge h) hZ

private theorem covered_to_163654912 {z : ℝ} (hz : 145829120≤z) (hZ : z≤163654912) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤162606336
  · exact covered_to_162606336 hz h
  · exact upper_cell_162606336 (le_of_not_ge h) hZ

private theorem covered_to_164703488 {z : ℝ} (hz : 145829120≤z) (hZ : z≤164703488) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤163654912
  · exact covered_to_163654912 hz h
  · exact upper_cell_163654912 (le_of_not_ge h) hZ

private theorem covered_to_165752064 {z : ℝ} (hz : 145829120≤z) (hZ : z≤165752064) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤164703488
  · exact covered_to_164703488 hz h
  · exact upper_cell_164703488 (le_of_not_ge h) hZ

private theorem covered_to_166800640 {z : ℝ} (hz : 145829120≤z) (hZ : z≤166800640) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤165752064
  · exact covered_to_165752064 hz h
  · exact upper_cell_165752064 (le_of_not_ge h) hZ

private theorem covered_to_167849216 {z : ℝ} (hz : 145829120≤z) (hZ : z≤167849216) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤166800640
  · exact covered_to_166800640 hz h
  · exact upper_cell_166800640 (le_of_not_ge h) hZ

private theorem covered_to_168897792 {z : ℝ} (hz : 145829120≤z) (hZ : z≤168897792) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤167849216
  · exact covered_to_167849216 hz h
  · exact upper_cell_167849216 (le_of_not_ge h) hZ

private theorem covered_to_169946368 {z : ℝ} (hz : 145829120≤z) (hZ : z≤169946368) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤168897792
  · exact covered_to_168897792 hz h
  · exact upper_cell_168897792 (le_of_not_ge h) hZ

private theorem covered_to_170994944 {z : ℝ} (hz : 145829120≤z) (hZ : z≤170994944) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤169946368
  · exact covered_to_169946368 hz h
  · exact upper_cell_169946368 (le_of_not_ge h) hZ

private theorem covered_to_172043520 {z : ℝ} (hz : 145829120≤z) (hZ : z≤172043520) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤170994944
  · exact covered_to_170994944 hz h
  · exact upper_cell_170994944 (le_of_not_ge h) hZ

private theorem covered_to_173092096 {z : ℝ} (hz : 145829120≤z) (hZ : z≤173092096) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤172043520
  · exact covered_to_172043520 hz h
  · exact upper_cell_172043520 (le_of_not_ge h) hZ

private theorem covered_to_174140672 {z : ℝ} (hz : 145829120≤z) (hZ : z≤174140672) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤173092096
  · exact covered_to_173092096 hz h
  · exact upper_cell_173092096 (le_of_not_ge h) hZ

private theorem covered_to_175189248 {z : ℝ} (hz : 145829120≤z) (hZ : z≤175189248) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤174140672
  · exact covered_to_174140672 hz h
  · exact upper_cell_174140672 (le_of_not_ge h) hZ

private theorem covered_to_176237824 {z : ℝ} (hz : 145829120≤z) (hZ : z≤176237824) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤175189248
  · exact covered_to_175189248 hz h
  · exact upper_cell_175189248 (le_of_not_ge h) hZ

private theorem covered_to_177286400 {z : ℝ} (hz : 145829120≤z) (hZ : z≤177286400) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤176237824
  · exact covered_to_176237824 hz h
  · exact upper_cell_176237824 (le_of_not_ge h) hZ

private theorem covered_to_178334976 {z : ℝ} (hz : 145829120≤z) (hZ : z≤178334976) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤177286400
  · exact covered_to_177286400 hz h
  · exact upper_cell_177286400 (le_of_not_ge h) hZ

private theorem covered_to_179383552 {z : ℝ} (hz : 145829120≤z) (hZ : z≤179383552) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤178334976
  · exact covered_to_178334976 hz h
  · exact upper_cell_178334976 (le_of_not_ge h) hZ

private theorem covered_to_180432128 {z : ℝ} (hz : 145829120≤z) (hZ : z≤180432128) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤179383552
  · exact covered_to_179383552 hz h
  · exact upper_cell_179383552 (le_of_not_ge h) hZ

private theorem covered_to_181480704 {z : ℝ} (hz : 145829120≤z) (hZ : z≤181480704) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤180432128
  · exact covered_to_180432128 hz h
  · exact upper_cell_180432128 (le_of_not_ge h) hZ

private theorem covered_to_182529280 {z : ℝ} (hz : 145829120≤z) (hZ : z≤182529280) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤181480704
  · exact covered_to_181480704 hz h
  · exact upper_cell_181480704 (le_of_not_ge h) hZ

private theorem covered_to_183577856 {z : ℝ} (hz : 145829120≤z) (hZ : z≤183577856) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤182529280
  · exact covered_to_182529280 hz h
  · exact upper_cell_182529280 (le_of_not_ge h) hZ

private theorem covered_to_184626432 {z : ℝ} (hz : 145829120≤z) (hZ : z≤184626432) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤183577856
  · exact covered_to_183577856 hz h
  · exact upper_cell_183577856 (le_of_not_ge h) hZ

private theorem covered_to_185675008 {z : ℝ} (hz : 145829120≤z) (hZ : z≤185675008) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤184626432
  · exact covered_to_184626432 hz h
  · exact upper_cell_184626432 (le_of_not_ge h) hZ

private theorem covered_to_186723584 {z : ℝ} (hz : 145829120≤z) (hZ : z≤186723584) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤185675008
  · exact covered_to_185675008 hz h
  · exact upper_cell_185675008 (le_of_not_ge h) hZ

private theorem covered_to_187772160 {z : ℝ} (hz : 145829120≤z) (hZ : z≤187772160) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤186723584
  · exact covered_to_186723584 hz h
  · exact upper_cell_186723584 (le_of_not_ge h) hZ

private theorem covered_to_188820736 {z : ℝ} (hz : 145829120≤z) (hZ : z≤188820736) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤187772160
  · exact covered_to_187772160 hz h
  · exact upper_cell_187772160 (le_of_not_ge h) hZ

private theorem covered_to_189869312 {z : ℝ} (hz : 145829120≤z) (hZ : z≤189869312) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤188820736
  · exact covered_to_188820736 hz h
  · exact upper_cell_188820736 (le_of_not_ge h) hZ

private theorem covered_to_190917888 {z : ℝ} (hz : 145829120≤z) (hZ : z≤190917888) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤189869312
  · exact covered_to_189869312 hz h
  · exact upper_cell_189869312 (le_of_not_ge h) hZ

private theorem covered_to_191966464 {z : ℝ} (hz : 145829120≤z) (hZ : z≤191966464) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤190917888
  · exact covered_to_190917888 hz h
  · exact upper_cell_190917888 (le_of_not_ge h) hZ

private theorem covered_to_193015040 {z : ℝ} (hz : 145829120≤z) (hZ : z≤193015040) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤191966464
  · exact covered_to_191966464 hz h
  · exact upper_cell_191966464 (le_of_not_ge h) hZ

private theorem covered_to_194063616 {z : ℝ} (hz : 145829120≤z) (hZ : z≤194063616) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤193015040
  · exact covered_to_193015040 hz h
  · exact upper_cell_193015040 (le_of_not_ge h) hZ

private theorem covered_to_195112192 {z : ℝ} (hz : 145829120≤z) (hZ : z≤195112192) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤194063616
  · exact covered_to_194063616 hz h
  · exact upper_cell_194063616 (le_of_not_ge h) hZ

private theorem covered_to_196160768 {z : ℝ} (hz : 145829120≤z) (hZ : z≤196160768) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤195112192
  · exact covered_to_195112192 hz h
  · exact upper_cell_195112192 (le_of_not_ge h) hZ

private theorem covered_to_197209344 {z : ℝ} (hz : 145829120≤z) (hZ : z≤197209344) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤196160768
  · exact covered_to_196160768 hz h
  · exact upper_cell_196160768 (le_of_not_ge h) hZ

private theorem covered_to_198257920 {z : ℝ} (hz : 145829120≤z) (hZ : z≤198257920) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤197209344
  · exact covered_to_197209344 hz h
  · exact upper_cell_197209344 (le_of_not_ge h) hZ

private theorem covered_to_199306496 {z : ℝ} (hz : 145829120≤z) (hZ : z≤199306496) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤198257920
  · exact covered_to_198257920 hz h
  · exact upper_cell_198257920 (le_of_not_ge h) hZ

private theorem covered_to_200355072 {z : ℝ} (hz : 145829120≤z) (hZ : z≤200355072) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤199306496
  · exact covered_to_199306496 hz h
  · exact upper_cell_199306496 (le_of_not_ge h) hZ

private theorem covered_to_201403648 {z : ℝ} (hz : 145829120≤z) (hZ : z≤201403648) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤200355072
  · exact covered_to_200355072 hz h
  · exact upper_cell_200355072 (le_of_not_ge h) hZ

private theorem covered_to_202452224 {z : ℝ} (hz : 145829120≤z) (hZ : z≤202452224) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤201403648
  · exact covered_to_201403648 hz h
  · exact upper_cell_201403648 (le_of_not_ge h) hZ

private theorem covered_to_203500800 {z : ℝ} (hz : 145829120≤z) (hZ : z≤203500800) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤202452224
  · exact covered_to_202452224 hz h
  · exact upper_cell_202452224 (le_of_not_ge h) hZ

private theorem covered_to_204549376 {z : ℝ} (hz : 145829120≤z) (hZ : z≤204549376) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤203500800
  · exact covered_to_203500800 hz h
  · exact upper_cell_203500800 (le_of_not_ge h) hZ

private theorem covered_to_205597952 {z : ℝ} (hz : 145829120≤z) (hZ : z≤205597952) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤204549376
  · exact covered_to_204549376 hz h
  · exact upper_cell_204549376 (le_of_not_ge h) hZ

private theorem covered_to_206646528 {z : ℝ} (hz : 145829120≤z) (hZ : z≤206646528) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤205597952
  · exact covered_to_205597952 hz h
  · exact upper_cell_205597952 (le_of_not_ge h) hZ

private theorem covered_to_207695104 {z : ℝ} (hz : 145829120≤z) (hZ : z≤207695104) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤206646528
  · exact covered_to_206646528 hz h
  · exact upper_cell_206646528 (le_of_not_ge h) hZ

private theorem covered_to_208743680 {z : ℝ} (hz : 145829120≤z) (hZ : z≤208743680) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤207695104
  · exact covered_to_207695104 hz h
  · exact upper_cell_207695104 (le_of_not_ge h) hZ

private theorem covered_to_209792256 {z : ℝ} (hz : 145829120≤z) (hZ : z≤209792256) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤208743680
  · exact covered_to_208743680 hz h
  · exact upper_cell_208743680 (le_of_not_ge h) hZ

private theorem covered_to_210840832 {z : ℝ} (hz : 145829120≤z) (hZ : z≤210840832) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤209792256
  · exact covered_to_209792256 hz h
  · exact upper_cell_209792256 (le_of_not_ge h) hZ

private theorem covered_to_211889408 {z : ℝ} (hz : 145829120≤z) (hZ : z≤211889408) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤210840832
  · exact covered_to_210840832 hz h
  · exact upper_cell_210840832 (le_of_not_ge h) hZ

private theorem covered_to_212937984 {z : ℝ} (hz : 145829120≤z) (hZ : z≤212937984) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤211889408
  · exact covered_to_211889408 hz h
  · exact upper_cell_211889408 (le_of_not_ge h) hZ

private theorem covered_to_213986560 {z : ℝ} (hz : 145829120≤z) (hZ : z≤213986560) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤212937984
  · exact covered_to_212937984 hz h
  · exact upper_cell_212937984 (le_of_not_ge h) hZ

private theorem covered_to_215035136 {z : ℝ} (hz : 145829120≤z) (hZ : z≤215035136) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤213986560
  · exact covered_to_213986560 hz h
  · exact upper_cell_213986560 (le_of_not_ge h) hZ

private theorem covered_to_216083712 {z : ℝ} (hz : 145829120≤z) (hZ : z≤216083712) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤215035136
  · exact covered_to_215035136 hz h
  · exact upper_cell_215035136 (le_of_not_ge h) hZ

private theorem covered_to_217132288 {z : ℝ} (hz : 145829120≤z) (hZ : z≤217132288) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤216083712
  · exact covered_to_216083712 hz h
  · exact upper_cell_216083712 (le_of_not_ge h) hZ

private theorem covered_to_218180864 {z : ℝ} (hz : 145829120≤z) (hZ : z≤218180864) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤217132288
  · exact covered_to_217132288 hz h
  · exact upper_cell_217132288 (le_of_not_ge h) hZ

private theorem covered_to_219229440 {z : ℝ} (hz : 145829120≤z) (hZ : z≤219229440) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤218180864
  · exact covered_to_218180864 hz h
  · exact upper_cell_218180864 (le_of_not_ge h) hZ

private theorem covered_to_220278016 {z : ℝ} (hz : 145829120≤z) (hZ : z≤220278016) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤219229440
  · exact covered_to_219229440 hz h
  · exact upper_cell_219229440 (le_of_not_ge h) hZ

private theorem covered_to_221326592 {z : ℝ} (hz : 145829120≤z) (hZ : z≤221326592) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤220278016
  · exact covered_to_220278016 hz h
  · exact upper_cell_220278016 (le_of_not_ge h) hZ

private theorem covered_to_222375168 {z : ℝ} (hz : 145829120≤z) (hZ : z≤222375168) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤221326592
  · exact covered_to_221326592 hz h
  · exact upper_cell_221326592 (le_of_not_ge h) hZ

private theorem covered_to_223423744 {z : ℝ} (hz : 145829120≤z) (hZ : z≤223423744) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤222375168
  · exact covered_to_222375168 hz h
  · exact upper_cell_222375168 (le_of_not_ge h) hZ

private theorem covered_to_224472320 {z : ℝ} (hz : 145829120≤z) (hZ : z≤224472320) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤223423744
  · exact covered_to_223423744 hz h
  · exact upper_cell_223423744 (le_of_not_ge h) hZ

private theorem covered_to_225520896 {z : ℝ} (hz : 145829120≤z) (hZ : z≤225520896) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤224472320
  · exact covered_to_224472320 hz h
  · exact upper_cell_224472320 (le_of_not_ge h) hZ

private theorem covered_to_226569472 {z : ℝ} (hz : 145829120≤z) (hZ : z≤226569472) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤225520896
  · exact covered_to_225520896 hz h
  · exact upper_cell_225520896 (le_of_not_ge h) hZ

private theorem covered_to_227618048 {z : ℝ} (hz : 145829120≤z) (hZ : z≤227618048) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤226569472
  · exact covered_to_226569472 hz h
  · exact upper_cell_226569472 (le_of_not_ge h) hZ

private theorem covered_to_228666624 {z : ℝ} (hz : 145829120≤z) (hZ : z≤228666624) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤227618048
  · exact covered_to_227618048 hz h
  · exact upper_cell_227618048 (le_of_not_ge h) hZ

private theorem covered_to_229715200 {z : ℝ} (hz : 145829120≤z) (hZ : z≤229715200) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤228666624
  · exact covered_to_228666624 hz h
  · exact upper_cell_228666624 (le_of_not_ge h) hZ

private theorem covered_to_230763776 {z : ℝ} (hz : 145829120≤z) (hZ : z≤230763776) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤229715200
  · exact covered_to_229715200 hz h
  · exact upper_cell_229715200 (le_of_not_ge h) hZ

private theorem covered_to_231812352 {z : ℝ} (hz : 145829120≤z) (hZ : z≤231812352) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤230763776
  · exact covered_to_230763776 hz h
  · exact upper_cell_230763776 (le_of_not_ge h) hZ

private theorem covered_to_232860928 {z : ℝ} (hz : 145829120≤z) (hZ : z≤232860928) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤231812352
  · exact covered_to_231812352 hz h
  · exact upper_cell_231812352 (le_of_not_ge h) hZ

private theorem covered_to_233909504 {z : ℝ} (hz : 145829120≤z) (hZ : z≤233909504) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤232860928
  · exact covered_to_232860928 hz h
  · exact upper_cell_232860928 (le_of_not_ge h) hZ

private theorem covered_to_234958080 {z : ℝ} (hz : 145829120≤z) (hZ : z≤234958080) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤233909504
  · exact covered_to_233909504 hz h
  · exact upper_cell_233909504 (le_of_not_ge h) hZ

private theorem covered_to_236006656 {z : ℝ} (hz : 145829120≤z) (hZ : z≤236006656) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤234958080
  · exact covered_to_234958080 hz h
  · exact upper_cell_234958080 (le_of_not_ge h) hZ

private theorem covered_to_237055232 {z : ℝ} (hz : 145829120≤z) (hZ : z≤237055232) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤236006656
  · exact covered_to_236006656 hz h
  · exact upper_cell_236006656 (le_of_not_ge h) hZ

private theorem covered_to_238103808 {z : ℝ} (hz : 145829120≤z) (hZ : z≤238103808) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤237055232
  · exact covered_to_237055232 hz h
  · exact upper_cell_237055232 (le_of_not_ge h) hZ

private theorem covered_to_239152384 {z : ℝ} (hz : 145829120≤z) (hZ : z≤239152384) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤238103808
  · exact covered_to_238103808 hz h
  · exact upper_cell_238103808 (le_of_not_ge h) hZ

private theorem covered_to_240200960 {z : ℝ} (hz : 145829120≤z) (hZ : z≤240200960) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤239152384
  · exact covered_to_239152384 hz h
  · exact upper_cell_239152384 (le_of_not_ge h) hZ

private theorem covered_to_241249536 {z : ℝ} (hz : 145829120≤z) (hZ : z≤241249536) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤240200960
  · exact covered_to_240200960 hz h
  · exact upper_cell_240200960 (le_of_not_ge h) hZ

private theorem covered_to_242298112 {z : ℝ} (hz : 145829120≤z) (hZ : z≤242298112) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤241249536
  · exact covered_to_241249536 hz h
  · exact upper_cell_241249536 (le_of_not_ge h) hZ

private theorem covered_to_243346688 {z : ℝ} (hz : 145829120≤z) (hZ : z≤243346688) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤242298112
  · exact covered_to_242298112 hz h
  · exact upper_cell_242298112 (le_of_not_ge h) hZ

private theorem covered_to_244395264 {z : ℝ} (hz : 145829120≤z) (hZ : z≤244395264) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤243346688
  · exact covered_to_243346688 hz h
  · exact upper_cell_243346688 (le_of_not_ge h) hZ

private theorem covered_to_245443840 {z : ℝ} (hz : 145829120≤z) (hZ : z≤245443840) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤244395264
  · exact covered_to_244395264 hz h
  · exact upper_cell_244395264 (le_of_not_ge h) hZ

private theorem covered_to_246492416 {z : ℝ} (hz : 145829120≤z) (hZ : z≤246492416) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤245443840
  · exact covered_to_245443840 hz h
  · exact upper_cell_245443840 (le_of_not_ge h) hZ

theorem mertens_upper_at_246492416 : mertensProduct 246492416≤(29096182243282827/10^18:ℚ) :=
  bound_246492416

/-- The packed prime counts establish both sieve-density bounds through
the final interval checked from the Mertens ledger. -/
theorem v_upper_145829120_to_260900000 {z : ℝ} (hz : 145829120≤z) (hZ : z≤260900000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  by_cases h : z≤246492416
  · exact covered_to_246492416 hz h
  · exact upper_on_mertens_cell (a:=246492416) (b:=260900000)
      (d:=(29096182243282827/10^18:ℚ)) (U:=(1937964823/10^8:ℚ))
      (by decide) (le_of_not_ge h) hZ bound_246492416
      (dyadic_log_upper (k:=3) (m:=32612500) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem v_band_finite_through_260900000 {z : ℝ} (hz : 19≤z) (hZ : z≤260900000) : Pass96.VBand z := by
  by_cases h : z≤154300000
  · exact Pass211.v_band_finite_through_154300000 hz h
  · exact ⟨(Pass100.lower_both_global hz).2,
      (v_upper_145829120_to_260900000 (by linarith only [lt_of_not_ge h]) hZ).1⟩

end
end TwinJacobsthal.Pass212
