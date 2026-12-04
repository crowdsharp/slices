import Subcubic.UpsilonPrefixPart17
import Subcubic.UpsilonPrefixPart18

/-! Generated prefix assembly from independently checked blocks. -/
namespace Subcubic.UpsilonFinite

theorem prefix_0 : upsilonUpperPrefix 100000000 0 = 0 := by rw [upsilonUpperPrefix]

theorem prefix_12 : upsilonUpperPrefix 100000000 12 = 703333338 := by
  exact upsilonUpperPrefix_step prefix_0 block_table_01.1

theorem prefix_14 : upsilonUpperPrefix 100000000 14 = 820000005 := by
  exact upsilonUpperPrefix_step prefix_12 block_table_01.2.1

theorem prefix_16 : upsilonUpperPrefix 100000000 16 = 1120000006 := by
  exact upsilonUpperPrefix_step prefix_14 block_table_01.2.2.1

theorem prefix_18 : upsilonUpperPrefix 100000000 18 = 1232500007 := by
  exact upsilonUpperPrefix_step prefix_16 block_table_01.2.2.2.1

theorem prefix_20 : upsilonUpperPrefix 100000000 20 = 1343611119 := by
  exact upsilonUpperPrefix_step prefix_18 block_table_01.2.2.2.2.1

theorem prefix_22 : upsilonUpperPrefix 100000000 22 = 1610277786 := by
  exact upsilonUpperPrefix_step prefix_20 block_table_01.2.2.2.2.2.1

theorem prefix_28 : upsilonUpperPrefix 100000000 28 = 1719368696 := by
  exact upsilonUpperPrefix_step prefix_22 block_table_01.2.2.2.2.2.2.1

theorem prefix_32 : upsilonUpperPrefix 100000000 32 = 1933178221 := by
  exact upsilonUpperPrefix_step prefix_28 block_table_01.2.2.2.2.2.2.2

theorem prefix_34 : upsilonUpperPrefix 100000000 34 = 2173178222 := by
  exact upsilonUpperPrefix_step prefix_32 block_table_02.1

theorem prefix_40 : upsilonUpperPrefix 100000000 40 = 2712067113 := by
  exact upsilonUpperPrefix_step prefix_34 block_table_02.2.1

theorem prefix_50 : upsilonUpperPrefix 100000000 50 = 3026176846 := by
  exact upsilonUpperPrefix_step prefix_40 block_table_02.2.2.1

theorem prefix_64 : upsilonUpperPrefix 100000000 64 = 3964026835 := by
  exact upsilonUpperPrefix_step prefix_50 block_table_02.2.2.2.1

theorem prefix_84 : upsilonUpperPrefix 100000000 84 = 5030877009 := by
  exact upsilonUpperPrefix_step prefix_64 block_table_02.2.2.2.2.1

theorem prefix_96 : upsilonUpperPrefix 100000000 96 = 6051741010 := by
  exact upsilonUpperPrefix_step prefix_84 block_table_02.2.2.2.2.2.1

theorem prefix_104 : upsilonUpperPrefix 100000000 104 = 6357785130 := by
  exact upsilonUpperPrefix_step prefix_96 block_table_02.2.2.2.2.2.2.1

theorem prefix_128 : upsilonUpperPrefix 100000000 128 = 7899644271 := by
  exact upsilonUpperPrefix_step prefix_104 block_table_02.2.2.2.2.2.2.2

theorem prefix_132 : upsilonUpperPrefix 100000000 132 = 8210706543 := by
  exact upsilonUpperPrefix_step prefix_128 block_table_03.1

theorem prefix_160 : upsilonUpperPrefix 100000000 160 = 9742843544 := by
  exact upsilonUpperPrefix_step prefix_132 block_table_03.2.1

theorem prefix_172 : upsilonUpperPrefix 100000000 172 = 10450737479 := by
  exact upsilonUpperPrefix_step prefix_160 block_table_03.2.2.1

theorem prefix_192 : upsilonUpperPrefix 100000000 192 = 11562084164 := by
  exact upsilonUpperPrefix_step prefix_172 block_table_03.2.2.2.1

theorem prefix_220 : upsilonUpperPrefix 100000000 220 = 13666494732 := by
  exact upsilonUpperPrefix_step prefix_192 block_table_03.2.2.2.2.1

theorem prefix_224 : upsilonUpperPrefix 100000000 224 = 13898645634 := by
  exact upsilonUpperPrefix_step prefix_220 block_table_03.2.2.2.2.2.1

theorem prefix_256 : upsilonUpperPrefix 100000000 256 = 15988310242 := by
  exact upsilonUpperPrefix_step prefix_224 block_table_03.2.2.2.2.2.2.1

theorem prefix_282 : upsilonUpperPrefix 100000000 282 = 17404947325 := by
  exact upsilonUpperPrefix_step prefix_256 block_table_03.2.2.2.2.2.2.2

theorem prefix_288 : upsilonUpperPrefix 100000000 288 = 17978989880 := by
  exact upsilonUpperPrefix_step prefix_282 block_table_04.1

theorem prefix_320 : upsilonUpperPrefix 100000000 320 = 19800034856 := by
  exact upsilonUpperPrefix_step prefix_288 block_table_04.2.1

theorem prefix_352 : upsilonUpperPrefix 100000000 352 = 21687386242 := by
  exact upsilonUpperPrefix_step prefix_320 block_table_04.2.2.1

theorem prefix_364 : upsilonUpperPrefix 100000000 364 = 22342798800 := by
  exact upsilonUpperPrefix_step prefix_352 block_table_04.2.2.2.1

theorem prefix_384 : upsilonUpperPrefix 100000000 384 = 23365738357 := by
  exact upsilonUpperPrefix_step prefix_364 block_table_04.2.2.2.2.1

theorem prefix_416 : upsilonUpperPrefix 100000000 416 = 25529337580 := by
  exact upsilonUpperPrefix_step prefix_384 block_table_04.2.2.2.2.2.1

theorem prefix_448 : upsilonUpperPrefix 100000000 448 = 27551558249 := by
  exact upsilonUpperPrefix_step prefix_416 block_table_04.2.2.2.2.2.2.1

theorem prefix_464 : upsilonUpperPrefix 100000000 464 = 28515310961 := by
  exact upsilonUpperPrefix_step prefix_448 block_table_04.2.2.2.2.2.2.2

theorem prefix_480 : upsilonUpperPrefix 100000000 480 = 29501810685 := by
  exact upsilonUpperPrefix_step prefix_464 block_table_05.1

theorem prefix_512 : upsilonUpperPrefix 100000000 512 = 31523600715 := by
  exact upsilonUpperPrefix_step prefix_480 block_table_05.2.1

theorem prefix_544 : upsilonUpperPrefix 100000000 544 = 33105022601 := by
  exact upsilonUpperPrefix_step prefix_512 block_table_05.2.2.1

theorem prefix_576 : upsilonUpperPrefix 100000000 576 = 35079057740 := by
  exact upsilonUpperPrefix_step prefix_544 block_table_05.2.2.2.1

theorem prefix_600 : upsilonUpperPrefix 100000000 600 = 36691282172 := by
  exact upsilonUpperPrefix_step prefix_576 block_table_05.2.2.2.2.1

theorem prefix_608 : upsilonUpperPrefix 100000000 608 = 36891945540 := by
  exact upsilonUpperPrefix_step prefix_600 block_table_05.2.2.2.2.2.1

theorem prefix_640 : upsilonUpperPrefix 100000000 640 = 38891757538 := by
  exact upsilonUpperPrefix_step prefix_608 block_table_05.2.2.2.2.2.2.1

theorem prefix_672 : upsilonUpperPrefix 100000000 672 = 41296187825 := by
  exact upsilonUpperPrefix_step prefix_640 block_table_05.2.2.2.2.2.2.2

theorem prefix_704 : upsilonUpperPrefix 100000000 704 = 43199952274 := by
  exact upsilonUpperPrefix_step prefix_672 block_table_06.1

theorem prefix_736 : upsilonUpperPrefix 100000000 736 = 45033621334 := by
  exact upsilonUpperPrefix_step prefix_704 block_table_06.2.1

theorem prefix_768 : upsilonUpperPrefix 100000000 768 = 47077638274 := by
  exact upsilonUpperPrefix_step prefix_736 block_table_06.2.2.1

theorem prefix_772 : upsilonUpperPrefix 100000000 772 = 47379461192 := by
  exact upsilonUpperPrefix_step prefix_768 block_table_06.2.2.2.1

theorem prefix_800 : upsilonUpperPrefix 100000000 800 = 49240452095 := by
  exact upsilonUpperPrefix_step prefix_772 block_table_06.2.2.2.2.1

theorem prefix_832 : upsilonUpperPrefix 100000000 832 = 51056109842 := by
  exact upsilonUpperPrefix_step prefix_800 block_table_06.2.2.2.2.2.1

theorem prefix_864 : upsilonUpperPrefix 100000000 864 = 52507087771 := by
  exact upsilonUpperPrefix_step prefix_832 block_table_06.2.2.2.2.2.2.1

theorem prefix_896 : upsilonUpperPrefix 100000000 896 = 54217810830 := by
  exact upsilonUpperPrefix_step prefix_864 block_table_06.2.2.2.2.2.2.2

theorem prefix_928 : upsilonUpperPrefix 100000000 928 = 56324777706 := by
  exact upsilonUpperPrefix_step prefix_896 block_table_07.1

theorem prefix_960 : upsilonUpperPrefix 100000000 960 = 58410648154 := by
  exact upsilonUpperPrefix_step prefix_928 block_table_07.2.1

theorem prefix_992 : upsilonUpperPrefix 100000000 992 = 60115304660 := by
  exact upsilonUpperPrefix_step prefix_960 block_table_07.2.2.1

theorem prefix_1004 : upsilonUpperPrefix 100000000 1004 = 60871278716 := by
  exact upsilonUpperPrefix_step prefix_992 block_table_07.2.2.2.1

theorem prefix_1024 : upsilonUpperPrefix 100000000 1024 = 62368019020 := by
  exact upsilonUpperPrefix_step prefix_1004 block_table_07.2.2.2.2.1

theorem prefix_1056 : upsilonUpperPrefix 100000000 1056 = 63993758316 := by
  exact upsilonUpperPrefix_step prefix_1024 block_table_07.2.2.2.2.2.1

theorem prefix_1088 : upsilonUpperPrefix 100000000 1088 = 65922717736 := by
  exact upsilonUpperPrefix_step prefix_1056 block_table_07.2.2.2.2.2.2.1

theorem prefix_1120 : upsilonUpperPrefix 100000000 1120 = 68116901730 := by
  exact upsilonUpperPrefix_step prefix_1088 block_table_07.2.2.2.2.2.2.2

theorem prefix_1152 : upsilonUpperPrefix 100000000 1152 = 69972956330 := by
  exact upsilonUpperPrefix_step prefix_1120 block_table_08.1

theorem prefix_1184 : upsilonUpperPrefix 100000000 1184 = 71942757980 := by
  exact upsilonUpperPrefix_step prefix_1152 block_table_08.2.1

theorem prefix_1216 : upsilonUpperPrefix 100000000 1216 = 74089848122 := by
  exact upsilonUpperPrefix_step prefix_1184 block_table_08.2.2.1

theorem prefix_1248 : upsilonUpperPrefix 100000000 1248 = 76285900331 := by
  exact upsilonUpperPrefix_step prefix_1216 block_table_08.2.2.2.1

theorem prefix_1280 : upsilonUpperPrefix 100000000 1280 = 78051227378 := by
  exact upsilonUpperPrefix_step prefix_1248 block_table_08.2.2.2.2.1

theorem prefix_1298 : upsilonUpperPrefix 100000000 1298 = 79290616802 := by
  exact upsilonUpperPrefix_step prefix_1280 block_table_08.2.2.2.2.2.1

theorem prefix_1312 : upsilonUpperPrefix 100000000 1312 = 80214427569 := by
  exact upsilonUpperPrefix_step prefix_1298 block_table_08.2.2.2.2.2.2.1

theorem prefix_1344 : upsilonUpperPrefix 100000000 1344 = 81974484844 := by
  exact upsilonUpperPrefix_step prefix_1312 block_table_08.2.2.2.2.2.2.2

theorem prefix_1376 : upsilonUpperPrefix 100000000 1376 = 84171253169 := by
  exact upsilonUpperPrefix_step prefix_1344 block_table_09.1

theorem prefix_1408 : upsilonUpperPrefix 100000000 1408 = 86288112261 := by
  exact upsilonUpperPrefix_step prefix_1376 block_table_09.2.1

theorem prefix_1440 : upsilonUpperPrefix 100000000 1440 = 87936354300 := by
  exact upsilonUpperPrefix_step prefix_1408 block_table_09.2.2.1

theorem prefix_1472 : upsilonUpperPrefix 100000000 1472 = 89871116540 := by
  exact upsilonUpperPrefix_step prefix_1440 block_table_09.2.2.2.1

theorem prefix_1504 : upsilonUpperPrefix 100000000 1504 = 91828372253 := by
  exact upsilonUpperPrefix_step prefix_1472 block_table_09.2.2.2.2.1

theorem prefix_1536 : upsilonUpperPrefix 100000000 1536 = 93940323314 := by
  exact upsilonUpperPrefix_step prefix_1504 block_table_09.2.2.2.2.2.1

theorem prefix_1568 : upsilonUpperPrefix 100000000 1568 = 96033177781 := by
  exact upsilonUpperPrefix_step prefix_1536 block_table_09.2.2.2.2.2.2.1

theorem prefix_1600 : upsilonUpperPrefix 100000000 1600 = 97822172872 := by
  exact upsilonUpperPrefix_step prefix_1568 block_table_09.2.2.2.2.2.2.2

theorem prefix_1632 : upsilonUpperPrefix 100000000 1632 = 99485927728 := by
  exact upsilonUpperPrefix_step prefix_1600 block_table_10.1

theorem prefix_1664 : upsilonUpperPrefix 100000000 1664 = 101863344419 := by
  exact upsilonUpperPrefix_step prefix_1632 block_table_10.2.1

theorem prefix_1676 : upsilonUpperPrefix 100000000 1676 = 102398757580 := by
  exact upsilonUpperPrefix_step prefix_1664 block_table_10.2.2.1

theorem prefix_1696 : upsilonUpperPrefix 100000000 1696 = 103760483996 := by
  exact upsilonUpperPrefix_step prefix_1676 block_table_10.2.2.2.1

theorem prefix_1728 : upsilonUpperPrefix 100000000 1728 = 105320062652 := by
  exact upsilonUpperPrefix_step prefix_1696 block_table_10.2.2.2.2.1

theorem prefix_1760 : upsilonUpperPrefix 100000000 1760 = 107377550927 := by
  exact upsilonUpperPrefix_step prefix_1728 block_table_10.2.2.2.2.2.1

theorem prefix_1792 : upsilonUpperPrefix 100000000 1792 = 109530889291 := by
  exact upsilonUpperPrefix_step prefix_1760 block_table_10.2.2.2.2.2.2.1

theorem prefix_1824 : upsilonUpperPrefix 100000000 1824 = 111184779016 := by
  exact upsilonUpperPrefix_step prefix_1792 block_table_10.2.2.2.2.2.2.2

theorem prefix_1856 : upsilonUpperPrefix 100000000 1856 = 112982440855 := by
  exact upsilonUpperPrefix_step prefix_1824 block_table_11.1

theorem prefix_1888 : upsilonUpperPrefix 100000000 1888 = 114766591797 := by
  exact upsilonUpperPrefix_step prefix_1856 block_table_11.2.1

theorem prefix_1920 : upsilonUpperPrefix 100000000 1920 = 116565011904 := by
  exact upsilonUpperPrefix_step prefix_1888 block_table_11.2.2.1

theorem prefix_1952 : upsilonUpperPrefix 100000000 1952 = 118553347114 := by
  exact upsilonUpperPrefix_step prefix_1920 block_table_11.2.2.2.1

theorem prefix_1984 : upsilonUpperPrefix 100000000 1984 = 120575123762 := by
  exact upsilonUpperPrefix_step prefix_1952 block_table_11.2.2.2.2.1

theorem prefix_2016 : upsilonUpperPrefix 100000000 2016 = 122711442833 := by
  exact upsilonUpperPrefix_step prefix_1984 block_table_11.2.2.2.2.2.1

theorem prefix_2048 : upsilonUpperPrefix 100000000 2048 = 124578238948 := by
  exact upsilonUpperPrefix_step prefix_2016 block_table_11.2.2.2.2.2.2.1

theorem prefix_2080 : upsilonUpperPrefix 100000000 2080 = 126500830725 := by
  exact upsilonUpperPrefix_step prefix_2048 block_table_11.2.2.2.2.2.2.2

theorem prefix_2112 : upsilonUpperPrefix 100000000 2112 = 128669533998 := by
  exact upsilonUpperPrefix_step prefix_2080 block_table_12.1

theorem prefix_2144 : upsilonUpperPrefix 100000000 2144 = 130531531997 := by
  exact upsilonUpperPrefix_step prefix_2112 block_table_12.2.1

theorem prefix_2170 : upsilonUpperPrefix 100000000 2170 = 132408372415 := by
  exact upsilonUpperPrefix_step prefix_2144 block_table_12.2.2.1

theorem prefix_2176 : upsilonUpperPrefix 100000000 2176 = 132635483167 := by
  exact upsilonUpperPrefix_step prefix_2170 block_table_12.2.2.2.1

theorem prefix_2208 : upsilonUpperPrefix 100000000 2208 = 134513574693 := by
  exact upsilonUpperPrefix_step prefix_2176 block_table_12.2.2.2.2.1

theorem prefix_2240 : upsilonUpperPrefix 100000000 2240 = 136548220814 := by
  exact upsilonUpperPrefix_step prefix_2208 block_table_12.2.2.2.2.2.1

theorem prefix_2272 : upsilonUpperPrefix 100000000 2272 = 138768399178 := by
  exact upsilonUpperPrefix_step prefix_2240 block_table_12.2.2.2.2.2.2.1

theorem prefix_2304 : upsilonUpperPrefix 100000000 2304 = 140351686567 := by
  exact upsilonUpperPrefix_step prefix_2272 block_table_12.2.2.2.2.2.2.2

theorem prefix_2336 : upsilonUpperPrefix 100000000 2336 = 142103618781 := by
  exact upsilonUpperPrefix_step prefix_2304 block_table_13.1

theorem prefix_2368 : upsilonUpperPrefix 100000000 2368 = 144349443001 := by
  exact upsilonUpperPrefix_step prefix_2336 block_table_13.2.1

theorem prefix_2400 : upsilonUpperPrefix 100000000 2400 = 146430379369 := by
  exact upsilonUpperPrefix_step prefix_2368 block_table_13.2.2.1

theorem prefix_2432 : upsilonUpperPrefix 100000000 2432 = 148421730909 := by
  exact upsilonUpperPrefix_step prefix_2400 block_table_13.2.2.2.1

theorem prefix_2464 : upsilonUpperPrefix 100000000 2464 = 150536508850 := by
  exact upsilonUpperPrefix_step prefix_2432 block_table_13.2.2.2.2.1

theorem prefix_2496 : upsilonUpperPrefix 100000000 2496 = 152557247452 := by
  exact upsilonUpperPrefix_step prefix_2464 block_table_13.2.2.2.2.2.1

theorem prefix_2528 : upsilonUpperPrefix 100000000 2528 = 154125782000 := by
  exact upsilonUpperPrefix_step prefix_2496 block_table_13.2.2.2.2.2.2.1

theorem prefix_2560 : upsilonUpperPrefix 100000000 2560 = 155735566986 := by
  exact upsilonUpperPrefix_step prefix_2528 block_table_13.2.2.2.2.2.2.2

theorem prefix_2592 : upsilonUpperPrefix 100000000 2592 = 157548590295 := by
  exact upsilonUpperPrefix_step prefix_2560 block_table_14.1

theorem prefix_2624 : upsilonUpperPrefix 100000000 2624 = 159506183041 := by
  exact upsilonUpperPrefix_step prefix_2592 block_table_14.2.1

theorem prefix_2656 : upsilonUpperPrefix 100000000 2656 = 161251706019 := by
  exact upsilonUpperPrefix_step prefix_2624 block_table_14.2.2.1

theorem prefix_2688 : upsilonUpperPrefix 100000000 2688 = 163390559884 := by
  exact upsilonUpperPrefix_step prefix_2656 block_table_14.2.2.2.1

theorem prefix_2720 : upsilonUpperPrefix 100000000 2720 = 165271235132 := by
  exact upsilonUpperPrefix_step prefix_2688 block_table_14.2.2.2.2.1

theorem prefix_2752 : upsilonUpperPrefix 100000000 2752 = 167263197465 := by
  exact upsilonUpperPrefix_step prefix_2720 block_table_14.2.2.2.2.2.1

theorem prefix_2784 : upsilonUpperPrefix 100000000 2784 = 168973442422 := by
  exact upsilonUpperPrefix_step prefix_2752 block_table_14.2.2.2.2.2.2.1

theorem prefix_2816 : upsilonUpperPrefix 100000000 2816 = 171007440282 := by
  exact upsilonUpperPrefix_step prefix_2784 block_table_14.2.2.2.2.2.2.2

theorem prefix_2826 : upsilonUpperPrefix 100000000 2826 = 171473862713 := by
  exact upsilonUpperPrefix_step prefix_2816 block_table_15.1

theorem prefix_2848 : upsilonUpperPrefix 100000000 2848 = 172941336494 := by
  exact upsilonUpperPrefix_step prefix_2826 block_table_15.2.1

theorem prefix_2880 : upsilonUpperPrefix 100000000 2880 = 174789603237 := by
  exact upsilonUpperPrefix_step prefix_2848 block_table_15.2.2.1

theorem prefix_2912 : upsilonUpperPrefix 100000000 2912 = 176503387514 := by
  exact upsilonUpperPrefix_step prefix_2880 block_table_15.2.2.2.1

theorem prefix_2944 : upsilonUpperPrefix 100000000 2944 = 178633985475 := by
  exact upsilonUpperPrefix_step prefix_2912 block_table_15.2.2.2.2.1

theorem prefix_2976 : upsilonUpperPrefix 100000000 2976 = 180767614589 := by
  exact upsilonUpperPrefix_step prefix_2944 block_table_15.2.2.2.2.2.1

theorem prefix_3008 : upsilonUpperPrefix 100000000 3008 = 182822678702 := by
  exact upsilonUpperPrefix_step prefix_2976 block_table_15.2.2.2.2.2.2.1

theorem prefix_3040 : upsilonUpperPrefix 100000000 3040 = 184734104214 := by
  exact upsilonUpperPrefix_step prefix_3008 block_table_15.2.2.2.2.2.2.2

theorem prefix_3072 : upsilonUpperPrefix 100000000 3072 = 186908956578 := by
  exact upsilonUpperPrefix_step prefix_3040 block_table_16.1

theorem prefix_3104 : upsilonUpperPrefix 100000000 3104 = 188874349086 := by
  exact upsilonUpperPrefix_step prefix_3072 block_table_16.2.1

theorem prefix_3136 : upsilonUpperPrefix 100000000 3136 = 191054606838 := by
  exact upsilonUpperPrefix_step prefix_3104 block_table_16.2.2.1

theorem prefix_3168 : upsilonUpperPrefix 100000000 3168 = 193123950592 := by
  exact upsilonUpperPrefix_step prefix_3136 block_table_16.2.2.2.1

theorem prefix_3200 : upsilonUpperPrefix 100000000 3200 = 194660976355 := by
  exact upsilonUpperPrefix_step prefix_3168 block_table_16.2.2.2.2.1

theorem prefix_3232 : upsilonUpperPrefix 100000000 3232 = 196388523434 := by
  exact upsilonUpperPrefix_step prefix_3200 block_table_16.2.2.2.2.2.1

theorem prefix_3264 : upsilonUpperPrefix 100000000 3264 = 198799362697 := by
  exact upsilonUpperPrefix_step prefix_3232 block_table_16.2.2.2.2.2.2.1

theorem prefix_3296 : upsilonUpperPrefix 100000000 3296 = 200531156648 := by
  exact upsilonUpperPrefix_step prefix_3264 block_table_16.2.2.2.2.2.2.2

theorem prefix_3328 : upsilonUpperPrefix 100000000 3328 = 202622831565 := by
  exact upsilonUpperPrefix_step prefix_3296 block_table_17.1

theorem prefix_3360 : upsilonUpperPrefix 100000000 3360 = 204704763198 := by
  exact upsilonUpperPrefix_step prefix_3328 block_table_17.2.1

theorem prefix_3392 : upsilonUpperPrefix 100000000 3392 = 206643805988 := by
  exact upsilonUpperPrefix_step prefix_3360 block_table_17.2.2.1

theorem prefix_3424 : upsilonUpperPrefix 100000000 3424 = 208947249768 := by
  exact upsilonUpperPrefix_step prefix_3392 block_table_17.2.2.2.1

theorem prefix_3456 : upsilonUpperPrefix 100000000 3456 = 210953214431 := by
  exact upsilonUpperPrefix_step prefix_3424 block_table_17.2.2.2.2.1

theorem prefix_3488 : upsilonUpperPrefix 100000000 3488 = 212530608919 := by
  exact upsilonUpperPrefix_step prefix_3456 block_table_17.2.2.2.2.2.1

theorem prefix_3520 : upsilonUpperPrefix 100000000 3520 = 214590321158 := by
  exact upsilonUpperPrefix_step prefix_3488 block_table_17.2.2.2.2.2.2.1

theorem prefix_3552 : upsilonUpperPrefix 100000000 3552 = 216348340056 := by
  exact upsilonUpperPrefix_step prefix_3520 block_table_17.2.2.2.2.2.2.2

theorem prefix_3584 : upsilonUpperPrefix 100000000 3584 = 218040013874 := by
  exact upsilonUpperPrefix_step prefix_3552 block_table_18.1

theorem prefix_3616 : upsilonUpperPrefix 100000000 3616 = 220300542775 := by
  exact upsilonUpperPrefix_step prefix_3584 block_table_18.2.1

theorem prefix_3648 : upsilonUpperPrefix 100000000 3648 = 222186568245 := by
  exact upsilonUpperPrefix_step prefix_3616 block_table_18.2.2.1

theorem prefix_3664 : upsilonUpperPrefix 100000000 3664 = 223249041565 := by
  exact upsilonUpperPrefix_step prefix_3648 block_table_18.2.2.2.1

theorem prefix_3680 : upsilonUpperPrefix 100000000 3680 = 224129704714 := by
  exact upsilonUpperPrefix_step prefix_3664 block_table_18.2.2.2.2.1

theorem prefix_3712 : upsilonUpperPrefix 100000000 3712 = 226245203348 := by
  exact upsilonUpperPrefix_step prefix_3680 block_table_18.2.2.2.2.2.1

theorem prefix_3722 : upsilonUpperPrefix 100000000 3722 = 226602684866 := by
  exact upsilonUpperPrefix_step prefix_3712 block_table_18.2.2.2.2.2.2

end Subcubic.UpsilonFinite
