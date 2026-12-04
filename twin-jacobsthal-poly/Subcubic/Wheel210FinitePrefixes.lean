import Subcubic.Wheel210FinitePart24

/-! Prefixes assembled from independently checked finite blocks. -/
namespace Subcubic.Wheel210.Finite

theorem prefix_0 : wheelScaledPrefix 100000000 0 = 0 := by rw [wheelScaledPrefix]

theorem prefix_15 : wheelScaledPrefix 100000000 15 = 118333333 := by
  exact wheelScaledPrefix_step prefix_0 block_table_01.1

theorem prefix_17 : wheelScaledPrefix 100000000 17 = 124583333 := by
  exact wheelScaledPrefix_step prefix_15 block_table_01.2.1

theorem prefix_22 : wheelScaledPrefix 100000000 22 = 130138888 := by
  exact wheelScaledPrefix_step prefix_17 block_table_01.2.2.1

theorem prefix_28 : wheelScaledPrefix 100000000 28 = 134684342 := by
  exact wheelScaledPrefix_step prefix_22 block_table_01.2.2.2

theorem prefix_34 : wheelScaledPrefix 100000000 34 = 141589103 := by
  exact wheelScaledPrefix_step prefix_28 block_table_02.1

theorem prefix_47 : wheelScaledPrefix 100000000 47 = 151421745 := by
  exact wheelScaledPrefix_step prefix_34 block_table_02.2.1

theorem prefix_64 : wheelScaledPrefix 100000000 64 = 156735624 := by
  exact wheelScaledPrefix_step prefix_47 block_table_02.2.2.1

theorem prefix_72 : wheelScaledPrefix 100000000 72 = 159679346 := by
  exact wheelScaledPrefix_step prefix_64 block_table_02.2.2.2

theorem prefix_103 : wheelScaledPrefix 100000000 103 = 167728218 := by
  exact wheelScaledPrefix_step prefix_72 block_table_03.1

theorem prefix_121 : wheelScaledPrefix 100000000 121 = 170490396 := by
  exact wheelScaledPrefix_step prefix_103 block_table_03.2.1

theorem prefix_128 : wheelScaledPrefix 100000000 128 = 171284046 := by
  exact wheelScaledPrefix_step prefix_121 block_table_03.2.2.1

theorem prefix_143 : wheelScaledPrefix 100000000 143 = 174346540 := by
  exact wheelScaledPrefix_step prefix_128 block_table_03.2.2.2

theorem prefix_170 : wheelScaledPrefix 100000000 170 = 177549598 := by
  exact wheelScaledPrefix_step prefix_143 block_table_04.1

theorem prefix_192 : wheelScaledPrefix 100000000 192 = 180399660 := by
  exact wheelScaledPrefix_step prefix_170 block_table_04.2.1

theorem prefix_194 : wheelScaledPrefix 100000000 194 = 180920493 := by
  exact wheelScaledPrefix_step prefix_192 block_table_04.2.2.1

theorem prefix_222 : wheelScaledPrefix 100000000 222 = 183488325 := by
  exact wheelScaledPrefix_step prefix_194 block_table_04.2.2.2

theorem prefix_244 : wheelScaledPrefix 100000000 244 = 186087716 := by
  exact wheelScaledPrefix_step prefix_222 block_table_05.1

theorem prefix_256 : wheelScaledPrefix 100000000 256 = 187405223 := by
  exact wheelScaledPrefix_step prefix_244 block_table_05.2.1

theorem prefix_284 : wheelScaledPrefix 100000000 284 = 189995100 := by
  exact wheelScaledPrefix_step prefix_256 block_table_05.2.2.1

theorem prefix_320 : wheelScaledPrefix 100000000 320 = 192359838 := by
  exact wheelScaledPrefix_step prefix_284 block_table_05.2.2.2

theorem prefix_337 : wheelScaledPrefix 100000000 337 = 193307709 := by
  exact wheelScaledPrefix_step prefix_320 block_table_06.1

theorem prefix_384 : wheelScaledPrefix 100000000 384 = 196146824 := by
  exact wheelScaledPrefix_step prefix_337 block_table_06.2.1

theorem prefix_388 : wheelScaledPrefix 100000000 388 = 196146824 := by
  exact wheelScaledPrefix_step prefix_384 block_table_06.2.2.1

theorem prefix_434 : wheelScaledPrefix 100000000 434 = 198933190 := by
  exact wheelScaledPrefix_step prefix_388 block_table_06.2.2.2

theorem prefix_448 : wheelScaledPrefix 100000000 448 = 199640269 := by
  exact wheelScaledPrefix_step prefix_434 block_table_07.1

theorem prefix_482 : wheelScaledPrefix 100000000 482 = 201659995 := by
  exact wheelScaledPrefix_step prefix_448 block_table_07.2.1

theorem prefix_512 : wheelScaledPrefix 100000000 512 = 202889907 := by
  exact wheelScaledPrefix_step prefix_482 block_table_07.2.2.1

theorem prefix_562 : wheelScaledPrefix 100000000 562 = 204852856 := by
  exact wheelScaledPrefix_step prefix_512 block_table_07.2.2.2

theorem prefix_576 : wheelScaledPrefix 100000000 576 = 205382285 := by
  exact wheelScaledPrefix_step prefix_562 block_table_08.1

theorem prefix_640 : wheelScaledPrefix 100000000 640 = 207772907 := by
  exact wheelScaledPrefix_step prefix_576 block_table_08.2.1

theorem prefix_646 : wheelScaledPrefix 100000000 646 = 208084920 := by
  exact wheelScaledPrefix_step prefix_640 block_table_08.2.2.1

theorem prefix_704 : wheelScaledPrefix 100000000 704 = 210399972 := by
  exact wheelScaledPrefix_step prefix_646 block_table_08.2.2.2

theorem prefix_742 : wheelScaledPrefix 100000000 742 = 211542182 := by
  exact wheelScaledPrefix_step prefix_704 block_table_09.1

theorem prefix_768 : wheelScaledPrefix 100000000 768 = 212217816 := by
  exact wheelScaledPrefix_step prefix_742 block_table_09.2.1

theorem prefix_832 : wheelScaledPrefix 100000000 832 = 214290736 := by
  exact wheelScaledPrefix_step prefix_768 block_table_09.2.2.1

theorem prefix_854 : wheelScaledPrefix 100000000 854 = 214653699 := by
  exact wheelScaledPrefix_step prefix_832 block_table_09.2.2.2

theorem prefix_896 : wheelScaledPrefix 100000000 896 = 215832354 := by
  exact wheelScaledPrefix_step prefix_854 block_table_10.1

theorem prefix_959 : wheelScaledPrefix 100000000 959 = 217402891 := by
  exact wheelScaledPrefix_step prefix_896 block_table_10.2.1

theorem prefix_960 : wheelScaledPrefix 100000000 960 = 217402891 := by
  exact wheelScaledPrefix_step prefix_959 block_table_10.2.2.1

theorem prefix_1024 : wheelScaledPrefix 100000000 1024 = 218845950 := by
  exact wheelScaledPrefix_step prefix_960 block_table_10.2.2.2

theorem prefix_1088 : wheelScaledPrefix 100000000 1088 = 220315960 := by
  exact wheelScaledPrefix_step prefix_1024 block_table_11.1

theorem prefix_1120 : wheelScaledPrefix 100000000 1120 = 220961119 := by
  exact wheelScaledPrefix_step prefix_1088 block_table_11.2.1

theorem prefix_1152 : wheelScaledPrefix 100000000 1152 = 221606965 := by
  exact wheelScaledPrefix_step prefix_1120 block_table_11.2.2.1

theorem prefix_1216 : wheelScaledPrefix 100000000 1216 = 222836882 := by
  exact wheelScaledPrefix_step prefix_1152 block_table_11.2.2.2

theorem prefix_1280 : wheelScaledPrefix 100000000 1280 = 224163674 := by
  exact wheelScaledPrefix_step prefix_1216 block_table_12.1

theorem prefix_1308 : wheelScaledPrefix 100000000 1308 = 224704291 := by
  exact wheelScaledPrefix_step prefix_1280 block_table_12.2.1

theorem prefix_1344 : wheelScaledPrefix 100000000 1344 = 225255859 := by
  exact wheelScaledPrefix_step prefix_1308 block_table_12.2.2.1

theorem prefix_1408 : wheelScaledPrefix 100000000 1408 = 226165744 := by
  exact wheelScaledPrefix_step prefix_1344 block_table_12.2.2.2

theorem prefix_1472 : wheelScaledPrefix 100000000 1472 = 227307390 := by
  exact wheelScaledPrefix_step prefix_1408 block_table_13.1

theorem prefix_1534 : wheelScaledPrefix 100000000 1534 = 228265680 := by
  exact wheelScaledPrefix_step prefix_1472 block_table_13.2.1

theorem prefix_1536 : wheelScaledPrefix 100000000 1536 = 228265680 := by
  exact wheelScaledPrefix_step prefix_1534 block_table_13.2.2.1

theorem prefix_1600 : wheelScaledPrefix 100000000 1600 = 229111971 := by
  exact wheelScaledPrefix_step prefix_1536 block_table_13.2.2.2

theorem prefix_1664 : wheelScaledPrefix 100000000 1664 = 230122181 := by
  exact wheelScaledPrefix_step prefix_1600 block_table_14.1

theorem prefix_1728 : wheelScaledPrefix 100000000 1728 = 230972413 := by
  exact wheelScaledPrefix_step prefix_1664 block_table_14.2.1

theorem prefix_1768 : wheelScaledPrefix 100000000 1768 = 231440035 := by
  exact wheelScaledPrefix_step prefix_1728 block_table_14.2.2.1

theorem prefix_1792 : wheelScaledPrefix 100000000 1792 = 231785173 := by
  exact wheelScaledPrefix_step prefix_1768 block_table_14.2.2.2

theorem prefix_1856 : wheelScaledPrefix 100000000 1856 = 232532477 := by
  exact wheelScaledPrefix_step prefix_1792 block_table_15.1

theorem prefix_1920 : wheelScaledPrefix 100000000 1920 = 233288319 := by
  exact wheelScaledPrefix_step prefix_1856 block_table_15.2.1

theorem prefix_1984 : wheelScaledPrefix 100000000 1984 = 234035958 := by
  exact wheelScaledPrefix_step prefix_1920 block_table_15.2.2.1

theorem prefix_2048 : wheelScaledPrefix 100000000 2048 = 234798492 := by
  exact wheelScaledPrefix_step prefix_1984 block_table_15.2.2.2

theorem prefix_2112 : wheelScaledPrefix 100000000 2112 = 235436664 := by
  exact wheelScaledPrefix_step prefix_2048 block_table_16.1

theorem prefix_2176 : wheelScaledPrefix 100000000 2176 = 236212573 := by
  exact wheelScaledPrefix_step prefix_2112 block_table_16.2.1

theorem prefix_2240 : wheelScaledPrefix 100000000 2240 = 236770325 := by
  exact wheelScaledPrefix_step prefix_2176 block_table_16.2.2.1

theorem prefix_2304 : wheelScaledPrefix 100000000 2304 = 237399009 := by
  exact wheelScaledPrefix_step prefix_2240 block_table_16.2.2.2

theorem prefix_2319 : wheelScaledPrefix 100000000 2319 = 237485626 := by
  exact wheelScaledPrefix_step prefix_2304 block_table_17.1

theorem prefix_2368 : wheelScaledPrefix 100000000 2368 = 238019064 := by
  exact wheelScaledPrefix_step prefix_2319 block_table_17.2.1

theorem prefix_2432 : wheelScaledPrefix 100000000 2432 = 238664290 := by
  exact wheelScaledPrefix_step prefix_2368 block_table_17.2.2.1

theorem prefix_2496 : wheelScaledPrefix 100000000 2496 = 239250428 := by
  exact wheelScaledPrefix_step prefix_2432 block_table_17.2.2.2

theorem prefix_2560 : wheelScaledPrefix 100000000 2560 = 239864467 := by
  exact wheelScaledPrefix_step prefix_2496 block_table_18.1

theorem prefix_2624 : wheelScaledPrefix 100000000 2624 = 240466904 := by
  exact wheelScaledPrefix_step prefix_2560 block_table_18.2.1

theorem prefix_2688 : wheelScaledPrefix 100000000 2688 = 241008548 := by
  exact wheelScaledPrefix_step prefix_2624 block_table_18.2.2.1

theorem prefix_2694 : wheelScaledPrefix 100000000 2694 = 241082897 := by
  exact wheelScaledPrefix_step prefix_2688 block_table_18.2.2.2

theorem prefix_2752 : wheelScaledPrefix 100000000 2752 = 241576087 := by
  exact wheelScaledPrefix_step prefix_2694 block_table_19.1

theorem prefix_2816 : wheelScaledPrefix 100000000 2816 = 242054618 := by
  exact wheelScaledPrefix_step prefix_2752 block_table_19.2.1

theorem prefix_2880 : wheelScaledPrefix 100000000 2880 = 242523189 := by
  exact wheelScaledPrefix_step prefix_2816 block_table_19.2.2.1

theorem prefix_2944 : wheelScaledPrefix 100000000 2944 = 243054950 := by
  exact wheelScaledPrefix_step prefix_2880 block_table_19.2.2.2

theorem prefix_3008 : wheelScaledPrefix 100000000 3008 = 243578306 := by
  exact wheelScaledPrefix_step prefix_2944 block_table_20.1

theorem prefix_3072 : wheelScaledPrefix 100000000 3072 = 244051801 := by
  exact wheelScaledPrefix_step prefix_3008 block_table_20.2.1

theorem prefix_3136 : wheelScaledPrefix 100000000 3136 = 244555521 := by
  exact wheelScaledPrefix_step prefix_3072 block_table_20.2.2.1

theorem prefix_3137 : wheelScaledPrefix 100000000 3137 = 244587408 := by
  exact wheelScaledPrefix_step prefix_3136 block_table_20.2.2.2

theorem prefix_3200 : wheelScaledPrefix 100000000 3200 = 245007943 := by
  exact wheelScaledPrefix_step prefix_3137 block_table_21.1

theorem prefix_3264 : wheelScaledPrefix 100000000 3264 = 245450971 := by
  exact wheelScaledPrefix_step prefix_3200 block_table_21.2.1

theorem prefix_3328 : wheelScaledPrefix 100000000 3328 = 245860484 := by
  exact wheelScaledPrefix_step prefix_3264 block_table_21.2.2.1

theorem prefix_3392 : wheelScaledPrefix 100000000 3392 = 246348853 := by
  exact wheelScaledPrefix_step prefix_3328 block_table_21.2.2.2

theorem prefix_3456 : wheelScaledPrefix 100000000 3456 = 246745765 := by
  exact wheelScaledPrefix_step prefix_3392 block_table_22.1

theorem prefix_3520 : wheelScaledPrefix 100000000 3520 = 247127146 := by
  exact wheelScaledPrefix_step prefix_3456 block_table_22.2.1

theorem prefix_3584 : wheelScaledPrefix 100000000 3584 = 247560719 := by
  exact wheelScaledPrefix_step prefix_3520 block_table_22.2.2.1

theorem prefix_3601 : wheelScaledPrefix 100000000 3601 = 247706182 := by
  exact wheelScaledPrefix_step prefix_3584 block_table_22.2.2.2

theorem prefix_3648 : wheelScaledPrefix 100000000 3648 = 247988047 := by
  exact wheelScaledPrefix_step prefix_3601 block_table_23.1

theorem prefix_3712 : wheelScaledPrefix 100000000 3712 = 248379978 := by
  exact wheelScaledPrefix_step prefix_3648 block_table_23.2.1

theorem prefix_3776 : wheelScaledPrefix 100000000 3776 = 248706467 := by
  exact wheelScaledPrefix_step prefix_3712 block_table_23.2.2.1

theorem prefix_3840 : wheelScaledPrefix 100000000 3840 = 249114535 := by
  exact wheelScaledPrefix_step prefix_3776 block_table_23.2.2.2

theorem prefix_3904 : wheelScaledPrefix 100000000 3904 = 249459732 := by
  exact wheelScaledPrefix_step prefix_3840 block_table_24.1

theorem prefix_3968 : wheelScaledPrefix 100000000 3968 = 249847944 := by
  exact wheelScaledPrefix_step prefix_3904 block_table_24.2.1

theorem prefix_4026 : wheelScaledPrefix 100000000 4026 = 250155072 := by
  exact wheelScaledPrefix_step prefix_3968 block_table_24.2.2

end Subcubic.Wheel210.Finite
