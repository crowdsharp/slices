import Subcubic.SelbergPrefixPart16
import Subcubic.SelbergPrefixPart17

/-! Generated prefix chain using the separately checked block masses. -/
namespace Subcubic.SelbergFinite

theorem prefix_step {scale start len v w : ℕ}
    (hp : selbergScaledPrefix scale start = v)
    (hb : selbergScaledBlock scale start len = w) :
    selbergScaledPrefix scale (start+len) = v+w := by
  rw [selbergScaledPrefix_add, hp, hb]

theorem prefix_0 : selbergScaledPrefix 100000000 0 = 0 := by rw [selbergScaledPrefix]

theorem prefix_9 : selbergScaledPrefix 100000000 9 = 191666666 := by
  exact prefix_step prefix_0 block_table_01.1

theorem prefix_11 : selbergScaledPrefix 100000000 11 = 201666666 := by
  exact prefix_step prefix_9 block_table_01.2.1

theorem prefix_13 : selbergScaledPrefix 100000000 13 = 209999999 := by
  exact prefix_step prefix_11 block_table_01.2.2.1

theorem prefix_15 : selbergScaledPrefix 100000000 15 = 222499999 := by
  exact prefix_step prefix_13 block_table_01.2.2.2.1

theorem prefix_19 : selbergScaledPrefix 100000000 19 = 234305554 := by
  exact prefix_step prefix_15 block_table_01.2.2.2.2.1

theorem prefix_23 : selbergScaledPrefix 100000000 23 = 247184341 := by
  exact prefix_step prefix_19 block_table_01.2.2.2.2.2.1

theorem prefix_30 : selbergScaledPrefix 100000000 30 = 250755769 := by
  exact prefix_step prefix_23 block_table_01.2.2.2.2.2.2.1

theorem prefix_32 : selbergScaledPrefix 100000000 32 = 254089102 := by
  exact prefix_step prefix_30 block_table_01.2.2.2.2.2.2.2

theorem prefix_33 : selbergScaledPrefix 100000000 33 = 259089102 := by
  exact prefix_step prefix_32 block_table_02.1

theorem prefix_39 : selbergScaledPrefix 100000000 39 = 270200211 := by
  exact prefix_step prefix_33 block_table_02.2.1

theorem prefix_48 : selbergScaledPrefix 100000000 48 = 277255076 := by
  exact prefix_step prefix_39 block_table_02.2.2.1

theorem prefix_56 : selbergScaledPrefix 100000000 56 = 284803152 := by
  exact prefix_step prefix_48 block_table_02.2.2.2.1

theorem prefix_64 : selbergScaledPrefix 100000000 64 = 290971732 := by
  exact prefix_step prefix_56 block_table_02.2.2.2.2.1

theorem prefix_65 : selbergScaledPrefix 100000000 65 = 293055065 := by
  exact prefix_step prefix_64 block_table_02.2.2.2.2.2.1

theorem prefix_77 : selbergScaledPrefix 100000000 77 = 301327068 := by
  exact prefix_step prefix_65 block_table_02.2.2.2.2.2.2.1

theorem prefix_91 : selbergScaledPrefix 100000000 91 = 309702096 := by
  exact prefix_step prefix_77 block_table_02.2.2.2.2.2.2.2

theorem prefix_96 : selbergScaledPrefix 100000000 96 = 312757650 := by
  exact prefix_step prefix_91 block_table_03.1

theorem prefix_107 : selbergScaledPrefix 100000000 107 = 318806437 := by
  exact prefix_step prefix_96 block_table_03.2.1

theorem prefix_128 : selbergScaledPrefix 100000000 128 = 326235786 := by
  exact prefix_step prefix_107 block_table_03.2.2.1

theorem prefix_129 : selbergScaledPrefix 100000000 129 = 327426262 := by
  exact prefix_step prefix_128 block_table_03.2.2.2.1

theorem prefix_153 : selbergScaledPrefix 100000000 153 = 334736835 := by
  exact prefix_step prefix_129 block_table_03.2.2.2.2.1

theorem prefix_160 : selbergScaledPrefix 100000000 160 = 337172731 := by
  exact prefix_step prefix_153 block_table_03.2.2.2.2.2.1

theorem prefix_177 : selbergScaledPrefix 100000000 177 = 341843461 := by
  exact prefix_step prefix_160 block_table_03.2.2.2.2.2.2.1

theorem prefix_192 : selbergScaledPrefix 100000000 192 = 345639905 := by
  exact prefix_step prefix_177 block_table_03.2.2.2.2.2.2.2

theorem prefix_204 : selbergScaledPrefix 100000000 204 = 349570471 := by
  exact prefix_step prefix_192 block_table_04.1

theorem prefix_224 : selbergScaledPrefix 100000000 224 = 354758021 := by
  exact prefix_step prefix_204 block_table_04.2.1

theorem prefix_238 : selbergScaledPrefix 100000000 238 = 358087964 := by
  exact prefix_step prefix_224 block_table_04.2.2.1

theorem prefix_256 : selbergScaledPrefix 100000000 256 = 361633311 := by
  exact prefix_step prefix_238 block_table_04.2.2.2.1

theorem prefix_283 : selbergScaledPrefix 100000000 283 = 366429544 := by
  exact prefix_step prefix_256 block_table_04.2.2.2.2.1

theorem prefix_288 : selbergScaledPrefix 100000000 288 = 367540654 := by
  exact prefix_step prefix_283 block_table_04.2.2.2.2.2.1

theorem prefix_320 : selbergScaledPrefix 100000000 320 = 372660946 := by
  exact prefix_step prefix_288 block_table_04.2.2.2.2.2.2.1

theorem prefix_334 : selbergScaledPrefix 100000000 334 = 374608176 := by
  exact prefix_step prefix_320 block_table_04.2.2.2.2.2.2.2

theorem prefix_352 : selbergScaledPrefix 100000000 352 = 377208897 := by
  exact prefix_step prefix_334 block_table_05.1

theorem prefix_384 : selbergScaledPrefix 100000000 384 = 381080840 := by
  exact prefix_step prefix_352 block_table_05.2.1

theorem prefix_394 : selbergScaledPrefix 100000000 394 = 382423942 := by
  exact prefix_step prefix_384 block_table_05.2.2.1

theorem prefix_416 : selbergScaledPrefix 100000000 416 = 385470474 := by
  exact prefix_step prefix_394 block_table_05.2.2.2.1

theorem prefix_448 : selbergScaledPrefix 100000000 448 = 389244037 := by
  exact prefix_step prefix_416 block_table_05.2.2.2.2.1

theorem prefix_461 : selbergScaledPrefix 100000000 461 = 390834495 := by
  exact prefix_step prefix_448 block_table_05.2.2.2.2.2.1

theorem prefix_480 : selbergScaledPrefix 100000000 480 = 392702540 := by
  exact prefix_step prefix_461 block_table_05.2.2.2.2.2.2.1

theorem prefix_512 : selbergScaledPrefix 100000000 512 = 396132557 := by
  exact prefix_step prefix_480 block_table_05.2.2.2.2.2.2.2

theorem prefix_544 : selbergScaledPrefix 100000000 544 = 398665995 := by
  exact prefix_step prefix_512 block_table_06.1

theorem prefix_545 : selbergScaledPrefix 100000000 545 = 398897476 := by
  exact prefix_step prefix_544 block_table_06.2.1

theorem prefix_576 : selbergScaledPrefix 100000000 576 = 401546503 := by
  exact prefix_step prefix_545 block_table_06.2.2.1

theorem prefix_608 : selbergScaledPrefix 100000000 608 = 404167789 := by
  exact prefix_step prefix_576 block_table_06.2.2.2.1

theorem prefix_640 : selbergScaledPrefix 100000000 640 = 406682632 := by
  exact prefix_step prefix_608 block_table_06.2.2.2.2.1

theorem prefix_672 : selbergScaledPrefix 100000000 672 = 409592548 := by
  exact prefix_step prefix_640 block_table_06.2.2.2.2.2.1

theorem prefix_704 : selbergScaledPrefix 100000000 704 = 411989168 := by
  exact prefix_step prefix_672 block_table_06.2.2.2.2.2.2.1

theorem prefix_736 : selbergScaledPrefix 100000000 736 = 414072915 := by
  exact prefix_step prefix_704 block_table_06.2.2.2.2.2.2.2

theorem prefix_748 : selbergScaledPrefix 100000000 748 = 414895100 := by
  exact prefix_step prefix_736 block_table_07.1

theorem prefix_768 : selbergScaledPrefix 100000000 768 = 416341454 := by
  exact prefix_step prefix_748 block_table_07.2.1

theorem prefix_800 : selbergScaledPrefix 100000000 800 = 418577632 := by
  exact prefix_step prefix_768 block_table_07.2.2.1

theorem prefix_832 : selbergScaledPrefix 100000000 832 = 420478079 := by
  exact prefix_step prefix_800 block_table_07.2.2.2.1

theorem prefix_864 : selbergScaledPrefix 100000000 864 = 421905233 := by
  exact prefix_step prefix_832 block_table_07.2.2.2.2.1

theorem prefix_882 : selbergScaledPrefix 100000000 882 = 422704071 := by
  exact prefix_step prefix_864 block_table_07.2.2.2.2.2.1

theorem prefix_896 : selbergScaledPrefix 100000000 896 = 423539328 := by
  exact prefix_step prefix_882 block_table_07.2.2.2.2.2.2.1

theorem prefix_928 : selbergScaledPrefix 100000000 928 = 425375391 := by
  exact prefix_step prefix_896 block_table_07.2.2.2.2.2.2.2

theorem prefix_960 : selbergScaledPrefix 100000000 960 = 427205215 := by
  exact prefix_step prefix_928 block_table_08.1

theorem prefix_992 : selbergScaledPrefix 100000000 992 = 428672289 := by
  exact prefix_step prefix_960 block_table_08.2.1

theorem prefix_1024 : selbergScaledPrefix 100000000 1024 = 430451917 := by
  exact prefix_step prefix_992 block_table_08.2.2.1

theorem prefix_1031 : selbergScaledPrefix 100000000 1031 = 430655841 := by
  exact prefix_step prefix_1024 block_table_08.2.2.2.1

theorem prefix_1056 : selbergScaledPrefix 100000000 1056 = 431802635 := by
  exact prefix_step prefix_1031 block_table_08.2.2.2.2.1

theorem prefix_1088 : selbergScaledPrefix 100000000 1088 = 433290939 := by
  exact prefix_step prefix_1056 block_table_08.2.2.2.2.2.1

theorem prefix_1120 : selbergScaledPrefix 100000000 1120 = 434890642 := by
  exact prefix_step prefix_1088 block_table_08.2.2.2.2.2.2.1

theorem prefix_1152 : selbergScaledPrefix 100000000 1152 = 436271610 := by
  exact prefix_step prefix_1120 block_table_08.2.2.2.2.2.2.2

theorem prefix_1184 : selbergScaledPrefix 100000000 1184 = 437583717 := by
  exact prefix_step prefix_1152 block_table_09.1

theorem prefix_1209 : selbergScaledPrefix 100000000 1209 = 438866035 := by
  exact prefix_step prefix_1184 block_table_09.2.1

theorem prefix_1216 : selbergScaledPrefix 100000000 1216 = 439045442 := by
  exact prefix_step prefix_1209 block_table_09.2.2.1

theorem prefix_1248 : selbergScaledPrefix 100000000 1248 = 440474980 := by
  exact prefix_step prefix_1216 block_table_09.2.2.2.1

theorem prefix_1280 : selbergScaledPrefix 100000000 1280 = 441684052 := by
  exact prefix_step prefix_1248 block_table_09.2.2.2.2.1

theorem prefix_1312 : selbergScaledPrefix 100000000 1312 = 443039400 := by
  exact prefix_step prefix_1280 block_table_09.2.2.2.2.2.1

theorem prefix_1344 : selbergScaledPrefix 100000000 1344 = 444143428 := by
  exact prefix_step prefix_1312 block_table_09.2.2.2.2.2.2.1

theorem prefix_1376 : selbergScaledPrefix 100000000 1376 = 445390969 := by
  exact prefix_step prefix_1344 block_table_09.2.2.2.2.2.2.2

theorem prefix_1408 : selbergScaledPrefix 100000000 1408 = 446645411 := by
  exact prefix_step prefix_1376 block_table_10.1

theorem prefix_1425 : selbergScaledPrefix 100000000 1425 = 447147834 := by
  exact prefix_step prefix_1408 block_table_10.2.1

theorem prefix_1440 : selbergScaledPrefix 100000000 1440 = 447636129 := by
  exact prefix_step prefix_1425 block_table_10.2.2.1

theorem prefix_1472 : selbergScaledPrefix 100000000 1472 = 448730560 := by
  exact prefix_step prefix_1440 block_table_10.2.2.2.1

theorem prefix_1504 : selbergScaledPrefix 100000000 1504 = 449812261 := by
  exact prefix_step prefix_1472 block_table_10.2.2.2.2.1

theorem prefix_1536 : selbergScaledPrefix 100000000 1536 = 450915677 := by
  exact prefix_step prefix_1504 block_table_10.2.2.2.2.2.1

theorem prefix_1568 : selbergScaledPrefix 100000000 1568 = 452025199 := by
  exact prefix_step prefix_1536 block_table_10.2.2.2.2.2.2.1

theorem prefix_1600 : selbergScaledPrefix 100000000 1600 = 452958279 := by
  exact prefix_step prefix_1568 block_table_10.2.2.2.2.2.2.2

theorem prefix_1632 : selbergScaledPrefix 100000000 1632 = 453834559 := by
  exact prefix_step prefix_1600 block_table_11.1

theorem prefix_1664 : selbergScaledPrefix 100000000 1664 = 454990442 := by
  exact prefix_step prefix_1632 block_table_11.2.1

theorem prefix_1682 : selbergScaledPrefix 100000000 1682 = 455432711 := by
  exact prefix_step prefix_1664 block_table_11.2.2.1

theorem prefix_1696 : selbergScaledPrefix 100000000 1696 = 455899365 := by
  exact prefix_step prefix_1682 block_table_11.2.2.2.1

theorem prefix_1728 : selbergScaledPrefix 100000000 1728 = 456703338 := by
  exact prefix_step prefix_1696 block_table_11.2.2.2.2.1

theorem prefix_1760 : selbergScaledPrefix 100000000 1760 = 457683940 := by
  exact prefix_step prefix_1728 block_table_11.2.2.2.2.2.1

theorem prefix_1792 : selbergScaledPrefix 100000000 1792 = 458627963 := by
  exact prefix_step prefix_1760 block_table_11.2.2.2.2.2.2.1

theorem prefix_1824 : selbergScaledPrefix 100000000 1824 = 459417390 := by
  exact prefix_step prefix_1792 block_table_11.2.2.2.2.2.2.2

theorem prefix_1856 : selbergScaledPrefix 100000000 1856 = 460225149 := by
  exact prefix_step prefix_1824 block_table_12.1

theorem prefix_1888 : selbergScaledPrefix 100000000 1888 = 461012151 := by
  exact prefix_step prefix_1856 block_table_12.2.1

theorem prefix_1920 : selbergScaledPrefix 100000000 1920 = 461819076 := by
  exact prefix_step prefix_1888 block_table_12.2.2.1

theorem prefix_1952 : selbergScaledPrefix 100000000 1952 = 462690261 := by
  exact prefix_step prefix_1920 block_table_12.2.2.2.1

theorem prefix_1984 : selbergScaledPrefix 100000000 1984 = 463525374 := by
  exact prefix_step prefix_1952 block_table_12.2.2.2.2.1

theorem prefix_1985 : selbergScaledPrefix 100000000 1985 = 463588505 := by
  exact prefix_step prefix_1984 block_table_12.2.2.2.2.2.1

theorem prefix_2016 : selbergScaledPrefix 100000000 2016 = 464356648 := by
  exact prefix_step prefix_1985 block_table_12.2.2.2.2.2.2.1

theorem prefix_2048 : selbergScaledPrefix 100000000 2048 = 465129115 := by
  exact prefix_step prefix_2016 block_table_12.2.2.2.2.2.2.2

theorem prefix_2080 : selbergScaledPrefix 100000000 2080 = 465874394 := by
  exact prefix_step prefix_2048 block_table_13.1

theorem prefix_2112 : selbergScaledPrefix 100000000 2112 = 466713772 := by
  exact prefix_step prefix_2080 block_table_13.2.1

theorem prefix_2144 : selbergScaledPrefix 100000000 2144 = 467447570 := by
  exact prefix_step prefix_2112 block_table_13.2.2.1

theorem prefix_2176 : selbergScaledPrefix 100000000 2176 = 468214813 := by
  exact prefix_step prefix_2144 block_table_13.2.2.2.1

theorem prefix_2208 : selbergScaledPrefix 100000000 2208 = 468936454 := by
  exact prefix_step prefix_2176 block_table_13.2.2.2.2.1

theorem prefix_2240 : selbergScaledPrefix 100000000 2240 = 469675711 := by
  exact prefix_step prefix_2208 block_table_13.2.2.2.2.2.1

theorem prefix_2272 : selbergScaledPrefix 100000000 2272 = 470464945 := by
  exact prefix_step prefix_2240 block_table_13.2.2.2.2.2.2.1

theorem prefix_2304 : selbergScaledPrefix 100000000 2304 = 471044932 := by
  exact prefix_step prefix_2272 block_table_13.2.2.2.2.2.2.2

theorem prefix_2336 : selbergScaledPrefix 100000000 2336 = 471702756 := by
  exact prefix_step prefix_2304 block_table_14.1

theorem prefix_2337 : selbergScaledPrefix 100000000 2337 = 471772200 := by
  exact prefix_step prefix_2336 block_table_14.2.1

theorem prefix_2368 : selbergScaledPrefix 100000000 2368 = 472464339 := by
  exact prefix_step prefix_2337 block_table_14.2.2.1

theorem prefix_2400 : selbergScaledPrefix 100000000 2400 = 473185015 := by
  exact prefix_step prefix_2368 block_table_14.2.2.2.1

theorem prefix_2432 : selbergScaledPrefix 100000000 2432 = 473824077 := by
  exact prefix_step prefix_2400 block_table_14.2.2.2.2.1

theorem prefix_2464 : selbergScaledPrefix 100000000 2464 = 474534689 := by
  exact prefix_step prefix_2432 block_table_14.2.2.2.2.2.1

theorem prefix_2496 : selbergScaledPrefix 100000000 2496 = 475221186 := by
  exact prefix_step prefix_2464 block_table_14.2.2.2.2.2.2.1

theorem prefix_2528 : selbergScaledPrefix 100000000 2528 = 475747417 := by
  exact prefix_step prefix_2496 block_table_14.2.2.2.2.2.2.2

theorem prefix_2560 : selbergScaledPrefix 100000000 2560 = 476295443 := by
  exact prefix_step prefix_2528 block_table_15.1

theorem prefix_2592 : selbergScaledPrefix 100000000 2592 = 476898023 := by
  exact prefix_step prefix_2560 block_table_15.2.1

theorem prefix_2624 : selbergScaledPrefix 100000000 2624 = 477513131 := by
  exact prefix_step prefix_2592 block_table_15.2.2.1

theorem prefix_2656 : selbergScaledPrefix 100000000 2656 = 478068898 := by
  exact prefix_step prefix_2624 block_table_15.2.2.2.1

theorem prefix_2688 : selbergScaledPrefix 100000000 2688 = 478720029 := by
  exact prefix_step prefix_2656 block_table_15.2.2.2.2.1

theorem prefix_2720 : selbergScaledPrefix 100000000 2720 = 479299195 := by
  exact prefix_step prefix_2688 block_table_15.2.2.2.2.2.1

theorem prefix_2752 : selbergScaledPrefix 100000000 2752 = 479894226 := by
  exact prefix_step prefix_2720 block_table_15.2.2.2.2.2.2.1

theorem prefix_2784 : selbergScaledPrefix 100000000 2784 = 480415775 := by
  exact prefix_step prefix_2752 block_table_15.2.2.2.2.2.2.2

theorem prefix_2816 : selbergScaledPrefix 100000000 2816 = 480997992 := by
  exact prefix_step prefix_2784 block_table_16.1

theorem prefix_2848 : selbergScaledPrefix 100000000 2848 = 481564526 := by
  exact prefix_step prefix_2816 block_table_16.2.1

theorem prefix_2880 : selbergScaledPrefix 100000000 2880 = 482088194 := by
  exact prefix_step prefix_2848 block_table_16.2.2.1

theorem prefix_2912 : selbergScaledPrefix 100000000 2912 = 482584790 := by
  exact prefix_step prefix_2880 block_table_16.2.2.2.1

theorem prefix_2944 : selbergScaledPrefix 100000000 2944 = 483181622 := by
  exact prefix_step prefix_2912 block_table_16.2.2.2.2.1

theorem prefix_2976 : selbergScaledPrefix 100000000 2976 = 483772149 := by
  exact prefix_step prefix_2944 block_table_16.2.2.2.2.2.1

theorem prefix_3008 : selbergScaledPrefix 100000000 3008 = 484318740 := by
  exact prefix_step prefix_2976 block_table_16.2.2.2.2.2.2.1

theorem prefix_3040 : selbergScaledPrefix 100000000 3040 = 484846908 := by
  exact prefix_step prefix_3008 block_table_16.2.2.2.2.2.2.2

theorem prefix_3072 : selbergScaledPrefix 100000000 3072 = 485417898 := by
  exact prefix_step prefix_3040 block_table_17.1

theorem prefix_3104 : selbergScaledPrefix 100000000 3104 = 485960841 := by
  exact prefix_step prefix_3072 block_table_17.2.1

theorem prefix_3136 : selbergScaledPrefix 100000000 3136 = 486502173 := by
  exact prefix_step prefix_3104 block_table_17.2.2.1

theorem prefix_3168 : selbergScaledPrefix 100000000 3168 = 487046569 := by
  exact prefix_step prefix_3136 block_table_17.2.2.2.1

theorem prefix_3200 : selbergScaledPrefix 100000000 3200 = 487457751 := by
  exact prefix_step prefix_3168 block_table_17.2.2.2.2.1

theorem prefix_3232 : selbergScaledPrefix 100000000 3232 = 487910261 := by
  exact prefix_step prefix_3200 block_table_17.2.2.2.2.2.1

theorem prefix_3238 : selbergScaledPrefix 100000000 3238 = 488031824 := by
  exact prefix_step prefix_3232 block_table_17.2.2.2.2.2.2

end Subcubic.SelbergFinite
