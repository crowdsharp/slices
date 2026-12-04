import Subcubic.OddHarmonicCertificates

/-! Generated downward-rounded harmonic certificate. Every quotient is checked. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.HarmonicCertificate

theorem block_0_96 :
    oddScaledBlock 1000000000000 0 96 = 3263931369230 := by
  have b0 : oddScaledBlock 1000000000000 0 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 0 1 = 1000000000000 :=
    oddScaledBlock_step (w := 1000000000000) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 0 2 = 1333333333333 :=
    oddScaledBlock_step (w := 333333333333) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 0 3 = 1533333333333 :=
    oddScaledBlock_step (w := 200000000000) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 0 4 = 1676190476190 :=
    oddScaledBlock_step (w := 142857142857) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 0 5 = 1787301587301 :=
    oddScaledBlock_step (w := 111111111111) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 0 6 = 1878210678210 :=
    oddScaledBlock_step (w := 90909090909) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 0 7 = 1955133755133 :=
    oddScaledBlock_step (w := 76923076923) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 0 8 = 2021800421799 :=
    oddScaledBlock_step (w := 66666666666) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 0 9 = 2080623951210 :=
    oddScaledBlock_step (w := 58823529411) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 0 10 = 2133255530157 :=
    oddScaledBlock_step (w := 52631578947) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 0 11 = 2180874577776 :=
    oddScaledBlock_step (w := 47619047619) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 0 12 = 2224352838645 :=
    oddScaledBlock_step (w := 43478260869) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 0 13 = 2264352838645 :=
    oddScaledBlock_step (w := 40000000000) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 0 14 = 2301389875682 :=
    oddScaledBlock_step (w := 37037037037) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 0 15 = 2335872634302 :=
    oddScaledBlock_step (w := 34482758620) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 0 16 = 2368130698818 :=
    oddScaledBlock_step (w := 32258064516) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 0 17 = 2398433729121 :=
    oddScaledBlock_step (w := 30303030303) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 0 18 = 2427005157692 :=
    oddScaledBlock_step (w := 28571428571) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 0 19 = 2454032184719 :=
    oddScaledBlock_step (w := 27027027027) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 0 20 = 2479673210360 :=
    oddScaledBlock_step (w := 25641025641) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 0 21 = 2504063454262 :=
    oddScaledBlock_step (w := 24390243902) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 0 22 = 2527319268215 :=
    oddScaledBlock_step (w := 23255813953) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 0 23 = 2549541490437 :=
    oddScaledBlock_step (w := 22222222222) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 0 24 = 2570818086181 :=
    oddScaledBlock_step (w := 21276595744) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 0 25 = 2591226249446 :=
    oddScaledBlock_step (w := 20408163265) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 0 26 = 2610834092583 :=
    oddScaledBlock_step (w := 19607843137) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 0 27 = 2629702017111 :=
    oddScaledBlock_step (w := 18867924528) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 0 28 = 2647883835292 :=
    oddScaledBlock_step (w := 18181818181) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 0 29 = 2665427694941 :=
    oddScaledBlock_step (w := 17543859649) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 0 30 = 2682376847483 :=
    oddScaledBlock_step (w := 16949152542) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 0 31 = 2698770290105 :=
    oddScaledBlock_step (w := 16393442622) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 0 32 = 2714643305978 :=
    oddScaledBlock_step (w := 15873015873) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 0 33 = 2730027921362 :=
    oddScaledBlock_step (w := 15384615384) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 0 34 = 2744953294496 :=
    oddScaledBlock_step (w := 14925373134) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 0 35 = 2759446048119 :=
    oddScaledBlock_step (w := 14492753623) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 0 36 = 2773530555161 :=
    oddScaledBlock_step (w := 14084507042) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 0 37 = 2787229185297 :=
    oddScaledBlock_step (w := 13698630136) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 0 38 = 2800562518630 :=
    oddScaledBlock_step (w := 13333333333) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 0 39 = 2813549531617 :=
    oddScaledBlock_step (w := 12987012987) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 0 40 = 2826207759465 :=
    oddScaledBlock_step (w := 12658227848) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 0 41 = 2838553438477 :=
    oddScaledBlock_step (w := 12345679012) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 0 42 = 2850601631248 :=
    oddScaledBlock_step (w := 12048192771) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 0 43 = 2862366337130 :=
    oddScaledBlock_step (w := 11764705882) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 0 44 = 2873860590003 :=
    oddScaledBlock_step (w := 11494252873) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 0 45 = 2885096545059 :=
    oddScaledBlock_step (w := 11235955056) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 0 46 = 2896085556048 :=
    oddScaledBlock_step (w := 10989010989) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 0 47 = 2906838244220 :=
    oddScaledBlock_step (w := 10752688172) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 0 48 = 2917364560009 :=
    oddScaledBlock_step (w := 10526315789) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 0 49 = 2927673838359 :=
    oddScaledBlock_step (w := 10309278350) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 0 50 = 2937774848460 :=
    oddScaledBlock_step (w := 10101010101) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 0 51 = 2947675838559 :=
    oddScaledBlock_step (w := 9900990099) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 0 52 = 2957384576423 :=
    oddScaledBlock_step (w := 9708737864) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 0 53 = 2966908385946 :=
    oddScaledBlock_step (w := 9523809523) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 0 54 = 2976254180338 :=
    oddScaledBlock_step (w := 9345794392) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 0 55 = 2985428492264 :=
    oddScaledBlock_step (w := 9174311926) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 0 56 = 2994437501273 :=
    oddScaledBlock_step (w := 9009009009) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 0 57 = 3003287058795 :=
    oddScaledBlock_step (w := 8849557522) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 0 58 = 3011982710968 :=
    oddScaledBlock_step (w := 8695652173) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 0 59 = 3020529719515 :=
    oddScaledBlock_step (w := 8547008547) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 0 60 = 3028933080859 :=
    oddScaledBlock_step (w := 8403361344) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 0 61 = 3037197543668 :=
    oddScaledBlock_step (w := 8264462809) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 0 62 = 3045327624968 :=
    oddScaledBlock_step (w := 8130081300) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 0 63 = 3053327624968 :=
    oddScaledBlock_step (w := 8000000000) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 0 64 = 3061201640716 :=
    oddScaledBlock_step (w := 7874015748) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 0 65 = 3068953578700 :=
    oddScaledBlock_step (w := 7751937984) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 0 66 = 3076587166486 :=
    oddScaledBlock_step (w := 7633587786) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 0 67 = 3084105963478 :=
    oddScaledBlock_step (w := 7518796992) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 0 68 = 3091513370885 :=
    oddScaledBlock_step (w := 7407407407) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 0 69 = 3098812640957 :=
    oddScaledBlock_step (w := 7299270072) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 0 70 = 3106006885561 :=
    oddScaledBlock_step (w := 7194244604) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 0 71 = 3113099084142 :=
    oddScaledBlock_step (w := 7092198581) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 0 72 = 3120092091135 :=
    oddScaledBlock_step (w := 6993006993) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 0 73 = 3126988642859 :=
    oddScaledBlock_step (w := 6896551724) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 0 74 = 3133791363947 :=
    oddScaledBlock_step (w := 6802721088) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 0 75 = 3140502773342 :=
    oddScaledBlock_step (w := 6711409395) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 0 76 = 3147125289898 :=
    oddScaledBlock_step (w := 6622516556) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 0 77 = 3153661237610 :=
    oddScaledBlock_step (w := 6535947712) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 0 78 = 3160112850513 :=
    oddScaledBlock_step (w := 6451612903) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 0 79 = 3166482277264 :=
    oddScaledBlock_step (w := 6369426751) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 0 80 = 3172771585440 :=
    oddScaledBlock_step (w := 6289308176) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 0 81 = 3178982765564 :=
    oddScaledBlock_step (w := 6211180124) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 0 82 = 3185117734889 :=
    oddScaledBlock_step (w := 6134969325) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 0 83 = 3191178340949 :=
    oddScaledBlock_step (w := 6060606060) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 0 84 = 3197166364901 :=
    oddScaledBlock_step (w := 5988023952) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 0 85 = 3203083524664 :=
    oddScaledBlock_step (w := 5917159763) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 0 86 = 3208931477880 :=
    oddScaledBlock_step (w := 5847953216) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 0 87 = 3214711824700 :=
    oddScaledBlock_step (w := 5780346820) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 0 88 = 3220426110414 :=
    oddScaledBlock_step (w := 5714285714) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 0 89 = 3226075827928 :=
    oddScaledBlock_step (w := 5649717514) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 0 90 = 3231662420106 :=
    oddScaledBlock_step (w := 5586592178) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 0 91 = 3237187281984 :=
    oddScaledBlock_step (w := 5524861878) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 0 92 = 3242651762858 :=
    oddScaledBlock_step (w := 5464480874) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 0 93 = 3248057168263 :=
    oddScaledBlock_step (w := 5405405405) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 0 94 = 3253404761845 :=
    oddScaledBlock_step (w := 5347593582) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 0 95 = 3258695767136 :=
    oddScaledBlock_step (w := 5291005291) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 0 96 = 3263931369230 :=
    oddScaledBlock_step (w := 5235602094) b95 (by norm_num)
  exact b96

theorem block_96_192 :
    oddScaledBlock 1000000000000 96 96 = 346571894854 := by
  have b0 : oddScaledBlock 1000000000000 96 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 96 1 = 5181347150 :=
    oddScaledBlock_step (w := 5181347150) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 96 2 = 10309552278 :=
    oddScaledBlock_step (w := 5128205128) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 96 3 = 15385694409 :=
    oddScaledBlock_step (w := 5076142131) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 96 4 = 20410820037 :=
    oddScaledBlock_step (w := 5025125628) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 96 5 = 25385944415 :=
    oddScaledBlock_step (w := 4975124378) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 96 6 = 30312052789 :=
    oddScaledBlock_step (w := 4926108374) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 96 7 = 35190101569 :=
    oddScaledBlock_step (w := 4878048780) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 96 8 = 40021019443 :=
    oddScaledBlock_step (w := 4830917874) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 96 9 = 44805708438 :=
    oddScaledBlock_step (w := 4784688995) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 96 10 = 49545044930 :=
    oddScaledBlock_step (w := 4739336492) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 96 11 = 54239880610 :=
    oddScaledBlock_step (w := 4694835680) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 96 12 = 58891043400 :=
    oddScaledBlock_step (w := 4651162790) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 96 13 = 63499338330 :=
    oddScaledBlock_step (w := 4608294930) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 96 14 = 68065548375 :=
    oddScaledBlock_step (w := 4566210045) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 96 15 = 72590435252 :=
    oddScaledBlock_step (w := 4524886877) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 96 16 = 77074740184 :=
    oddScaledBlock_step (w := 4484304932) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 96 17 = 81519184628 :=
    oddScaledBlock_step (w := 4444444444) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 96 18 = 85924470971 :=
    oddScaledBlock_step (w := 4405286343) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 96 19 = 90291283198 :=
    oddScaledBlock_step (w := 4366812227) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 96 20 = 94620287527 :=
    oddScaledBlock_step (w := 4329004329) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 96 21 = 98912133020 :=
    oddScaledBlock_step (w := 4291845493) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 96 22 = 103167452168 :=
    oddScaledBlock_step (w := 4255319148) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 96 23 = 107386861450 :=
    oddScaledBlock_step (w := 4219409282) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 96 24 = 111570961868 :=
    oddScaledBlock_step (w := 4184100418) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 96 25 = 115720339461 :=
    oddScaledBlock_step (w := 4149377593) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 96 26 = 119835565798 :=
    oddScaledBlock_step (w := 4115226337) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 96 27 = 123917198451 :=
    oddScaledBlock_step (w := 4081632653) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 96 28 = 127965781446 :=
    oddScaledBlock_step (w := 4048582995) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 96 29 = 131981845703 :=
    oddScaledBlock_step (w := 4016064257) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 96 30 = 135965909448 :=
    oddScaledBlock_step (w := 3984063745) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 96 31 = 139918478617 :=
    oddScaledBlock_step (w := 3952569169) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 96 32 = 143840047244 :=
    oddScaledBlock_step (w := 3921568627) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 96 33 = 147731097827 :=
    oddScaledBlock_step (w := 3891050583) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 96 34 = 151592101688 :=
    oddScaledBlock_step (w := 3861003861) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 96 35 = 155423519312 :=
    oddScaledBlock_step (w := 3831417624) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 96 36 = 159225800680 :=
    oddScaledBlock_step (w := 3802281368) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 96 37 = 162999385585 :=
    oddScaledBlock_step (w := 3773584905) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 96 38 = 166744703937 :=
    oddScaledBlock_step (w := 3745318352) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 96 39 = 170462176055 :=
    oddScaledBlock_step (w := 3717472118) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 96 40 = 174152212955 :=
    oddScaledBlock_step (w := 3690036900) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 96 41 = 177815216618 :=
    oddScaledBlock_step (w := 3663003663) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 96 42 = 181451580254 :=
    oddScaledBlock_step (w := 3636363636) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 96 43 = 185061688557 :=
    oddScaledBlock_step (w := 3610108303) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 96 44 = 188645917947 :=
    oddScaledBlock_step (w := 3584229390) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 96 45 = 192204636808 :=
    oddScaledBlock_step (w := 3558718861) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 96 46 = 195738205712 :=
    oddScaledBlock_step (w := 3533568904) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 96 47 = 199246977641 :=
    oddScaledBlock_step (w := 3508771929) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 96 48 = 202731298198 :=
    oddScaledBlock_step (w := 3484320557) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 96 49 = 206191505810 :=
    oddScaledBlock_step (w := 3460207612) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 96 50 = 209627931926 :=
    oddScaledBlock_step (w := 3436426116) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 96 51 = 213040901209 :=
    oddScaledBlock_step (w := 3412969283) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 96 52 = 216430731717 :=
    oddScaledBlock_step (w := 3389830508) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 96 53 = 219797735084 :=
    oddScaledBlock_step (w := 3367003367) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 96 54 = 223142216689 :=
    oddScaledBlock_step (w := 3344481605) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 96 55 = 226464475825 :=
    oddScaledBlock_step (w := 3322259136) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 96 56 = 229764805858 :=
    oddScaledBlock_step (w := 3300330033) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 96 57 = 233043494382 :=
    oddScaledBlock_step (w := 3278688524) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 96 58 = 236300823372 :=
    oddScaledBlock_step (w := 3257328990) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 96 59 = 239537069326 :=
    oddScaledBlock_step (w := 3236245954) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 96 60 = 242752503409 :=
    oddScaledBlock_step (w := 3215434083) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 96 61 = 245947391587 :=
    oddScaledBlock_step (w := 3194888178) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 96 62 = 249121994761 :=
    oddScaledBlock_step (w := 3174603174) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 96 63 = 252276568893 :=
    oddScaledBlock_step (w := 3154574132) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 96 64 = 255411365131 :=
    oddScaledBlock_step (w := 3134796238) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 96 65 = 258526629928 :=
    oddScaledBlock_step (w := 3115264797) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 96 66 = 261622605160 :=
    oddScaledBlock_step (w := 3095975232) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 96 67 = 264699528236 :=
    oddScaledBlock_step (w := 3076923076) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 96 68 = 267757632211 :=
    oddScaledBlock_step (w := 3058103975) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 96 69 = 270797145888 :=
    oddScaledBlock_step (w := 3039513677) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 96 70 = 273818293924 :=
    oddScaledBlock_step (w := 3021148036) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 96 71 = 276821296927 :=
    oddScaledBlock_step (w := 3003003003) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 96 72 = 279806371553 :=
    oddScaledBlock_step (w := 2985074626) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 96 73 = 282773730603 :=
    oddScaledBlock_step (w := 2967359050) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 96 74 = 285723583110 :=
    oddScaledBlock_step (w := 2949852507) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 96 75 = 288656134429 :=
    oddScaledBlock_step (w := 2932551319) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 96 76 = 291571586324 :=
    oddScaledBlock_step (w := 2915451895) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 96 77 = 294470137048 :=
    oddScaledBlock_step (w := 2898550724) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 96 78 = 297351981428 :=
    oddScaledBlock_step (w := 2881844380) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 96 79 = 300217310940 :=
    oddScaledBlock_step (w := 2865329512) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 96 80 = 303066313789 :=
    oddScaledBlock_step (w := 2849002849) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 96 81 = 305899174978 :=
    oddScaledBlock_step (w := 2832861189) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 96 82 = 308716076386 :=
    oddScaledBlock_step (w := 2816901408) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 96 83 = 311517196834 :=
    oddScaledBlock_step (w := 2801120448) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 96 84 = 314302712154 :=
    oddScaledBlock_step (w := 2785515320) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 96 85 = 317072795256 :=
    oddScaledBlock_step (w := 2770083102) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 96 86 = 319827616192 :=
    oddScaledBlock_step (w := 2754820936) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 96 87 = 322567342219 :=
    oddScaledBlock_step (w := 2739726027) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 96 88 = 325292137859 :=
    oddScaledBlock_step (w := 2724795640) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 96 89 = 328002164959 :=
    oddScaledBlock_step (w := 2710027100) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 96 90 = 330697582748 :=
    oddScaledBlock_step (w := 2695417789) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 96 91 = 333378547895 :=
    oddScaledBlock_step (w := 2680965147) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 96 92 = 336045214561 :=
    oddScaledBlock_step (w := 2666666666) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 96 93 = 338697734454 :=
    oddScaledBlock_step (w := 2652519893) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 96 94 = 341336256881 :=
    oddScaledBlock_step (w := 2638522427) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 96 95 = 343960928797 :=
    oddScaledBlock_step (w := 2624671916) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 96 96 = 346571894854 :=
    oddScaledBlock_step (w := 2610966057) b95 (by norm_num)
  exact b96

theorem block_192_288 :
    oddScaledBlock 1000000000000 192 96 = 202732240047 := by
  have b0 : oddScaledBlock 1000000000000 192 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 192 1 = 2597402597 :=
    oddScaledBlock_step (w := 2597402597) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 192 2 = 5181381925 :=
    oddScaledBlock_step (w := 2583979328) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 192 3 = 7752076012 :=
    oddScaledBlock_step (w := 2570694087) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 192 4 = 10309620769 :=
    oddScaledBlock_step (w := 2557544757) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 192 5 = 12854150031 :=
    oddScaledBlock_step (w := 2544529262) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 192 6 = 15385795600 :=
    oddScaledBlock_step (w := 2531645569) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 192 7 = 17904687287 :=
    oddScaledBlock_step (w := 2518891687) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 192 8 = 20410952951 :=
    oddScaledBlock_step (w := 2506265664) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 192 9 = 22904718537 :=
    oddScaledBlock_step (w := 2493765586) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 192 10 = 25386108115 :=
    oddScaledBlock_step (w := 2481389578) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 192 11 = 27855243917 :=
    oddScaledBlock_step (w := 2469135802) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 192 12 = 30312246374 :=
    oddScaledBlock_step (w := 2457002457) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 192 13 = 32757234149 :=
    oddScaledBlock_step (w := 2444987775) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 192 14 = 35190324173 :=
    oddScaledBlock_step (w := 2433090024) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 192 15 = 37611631679 :=
    oddScaledBlock_step (w := 2421307506) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 192 16 = 40021270233 :=
    oddScaledBlock_step (w := 2409638554) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 192 17 = 42419351767 :=
    oddScaledBlock_step (w := 2398081534) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 192 18 = 44805986611 :=
    oddScaledBlock_step (w := 2386634844) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 192 19 = 47181283523 :=
    oddScaledBlock_step (w := 2375296912) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 192 20 = 49545349716 :=
    oddScaledBlock_step (w := 2364066193) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 192 21 = 51898290892 :=
    oddScaledBlock_step (w := 2352941176) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 192 22 = 54240211266 :=
    oddScaledBlock_step (w := 2341920374) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 192 23 = 56571213597 :=
    oddScaledBlock_step (w := 2331002331) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 192 24 = 58891399211 :=
    oddScaledBlock_step (w := 2320185614) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 192 25 = 61200868033 :=
    oddScaledBlock_step (w := 2309468822) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 192 26 = 63499718607 :=
    oddScaledBlock_step (w := 2298850574) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 192 27 = 65788048126 :=
    oddScaledBlock_step (w := 2288329519) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 192 28 = 68065952454 :=
    oddScaledBlock_step (w := 2277904328) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 192 29 = 70333526150 :=
    oddScaledBlock_step (w := 2267573696) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 192 30 = 72590862493 :=
    oddScaledBlock_step (w := 2257336343) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 192 31 = 74838053504 :=
    oddScaledBlock_step (w := 2247191011) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 192 32 = 77075189969 :=
    oddScaledBlock_step (w := 2237136465) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 192 33 = 79302361461 :=
    oddScaledBlock_step (w := 2227171492) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 192 34 = 81519656361 :=
    oddScaledBlock_step (w := 2217294900) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 192 35 = 83727161879 :=
    oddScaledBlock_step (w := 2207505518) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 192 36 = 85924964076 :=
    oddScaledBlock_step (w := 2197802197) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 192 37 = 88113147883 :=
    oddScaledBlock_step (w := 2188183807) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 192 38 = 90291797120 :=
    oddScaledBlock_step (w := 2178649237) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 192 39 = 92460994516 :=
    oddScaledBlock_step (w := 2169197396) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 192 40 = 94620821729 :=
    oddScaledBlock_step (w := 2159827213) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 192 41 = 96771359363 :=
    oddScaledBlock_step (w := 2150537634) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 192 42 = 98912686986 :=
    oddScaledBlock_step (w := 2141327623) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 192 43 = 101044883148 :=
    oddScaledBlock_step (w := 2132196162) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 192 44 = 103168025398 :=
    oddScaledBlock_step (w := 2123142250) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 192 45 = 105282190302 :=
    oddScaledBlock_step (w := 2114164904) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 192 46 = 107387453459 :=
    oddScaledBlock_step (w := 2105263157) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 192 47 = 109483889517 :=
    oddScaledBlock_step (w := 2096436058) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 192 48 = 111571572189 :=
    oddScaledBlock_step (w := 2087682672) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 192 49 = 113650574268 :=
    oddScaledBlock_step (w := 2079002079) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 192 50 = 115720967642 :=
    oddScaledBlock_step (w := 2070393374) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 192 51 = 117782823312 :=
    oddScaledBlock_step (w := 2061855670) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 192 52 = 119836211402 :=
    oddScaledBlock_step (w := 2053388090) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 192 53 = 121881201177 :=
    oddScaledBlock_step (w := 2044989775) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 192 54 = 123917861054 :=
    oddScaledBlock_step (w := 2036659877) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 192 55 = 125946258619 :=
    oddScaledBlock_step (w := 2028397565) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 192 56 = 127966460639 :=
    oddScaledBlock_step (w := 2020202020) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 192 57 = 129978533073 :=
    oddScaledBlock_step (w := 2012072434) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 192 58 = 131982541089 :=
    oddScaledBlock_step (w := 2004008016) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 192 59 = 133978549073 :=
    oddScaledBlock_step (w := 1996007984) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 192 60 = 135966620643 :=
    oddScaledBlock_step (w := 1988071570) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 192 61 = 137946818662 :=
    oddScaledBlock_step (w := 1980198019) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 192 62 = 139919205249 :=
    oddScaledBlock_step (w := 1972386587) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 192 63 = 141883841791 :=
    oddScaledBlock_step (w := 1964636542) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 192 64 = 143840788953 :=
    oddScaledBlock_step (w := 1956947162) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 192 65 = 145790106691 :=
    oddScaledBlock_step (w := 1949317738) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 192 66 = 147731854263 :=
    oddScaledBlock_step (w := 1941747572) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 192 67 = 149666090239 :=
    oddScaledBlock_step (w := 1934235976) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 192 68 = 151592872512 :=
    oddScaledBlock_step (w := 1926782273) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 192 69 = 153512258308 :=
    oddScaledBlock_step (w := 1919385796) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 192 70 = 155424304197 :=
    oddScaledBlock_step (w := 1912045889) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 192 71 = 157329066101 :=
    oddScaledBlock_step (w := 1904761904) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 192 72 = 159226599307 :=
    oddScaledBlock_step (w := 1897533206) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 192 73 = 161116958475 :=
    oddScaledBlock_step (w := 1890359168) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 192 74 = 163000197646 :=
    oddScaledBlock_step (w := 1883239171) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 192 75 = 164876370253 :=
    oddScaledBlock_step (w := 1876172607) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 192 76 = 166745529131 :=
    oddScaledBlock_step (w := 1869158878) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 192 77 = 168607726523 :=
    oddScaledBlock_step (w := 1862197392) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 192 78 = 170463014092 :=
    oddScaledBlock_step (w := 1855287569) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 192 79 = 172311442927 :=
    oddScaledBlock_step (w := 1848428835) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 192 80 = 174153063553 :=
    oddScaledBlock_step (w := 1841620626) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 192 81 = 175987925938 :=
    oddScaledBlock_step (w := 1834862385) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 192 82 = 177816079502 :=
    oddScaledBlock_step (w := 1828153564) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 192 83 = 179637573126 :=
    oddScaledBlock_step (w := 1821493624) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 192 84 = 181452455158 :=
    oddScaledBlock_step (w := 1814882032) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 192 85 = 183260773422 :=
    oddScaledBlock_step (w := 1808318264) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 192 86 = 185062575223 :=
    oddScaledBlock_step (w := 1801801801) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 192 87 = 186857907359 :=
    oddScaledBlock_step (w := 1795332136) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 192 88 = 188646816124 :=
    oddScaledBlock_step (w := 1788908765) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 192 89 = 190429347318 :=
    oddScaledBlock_step (w := 1782531194) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 192 90 = 192205546252 :=
    oddScaledBlock_step (w := 1776198934) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 192 91 = 193975457756 :=
    oddScaledBlock_step (w := 1769911504) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 192 92 = 195739126186 :=
    oddScaledBlock_step (w := 1763668430) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 192 93 = 197496595430 :=
    oddScaledBlock_step (w := 1757469244) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 192 94 = 199247908915 :=
    oddScaledBlock_step (w := 1751313485) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 192 95 = 200993109613 :=
    oddScaledBlock_step (w := 1745200698) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 192 96 = 202732240047 :=
    oddScaledBlock_step (w := 1739130434) b95 (by norm_num)
  exact b96

theorem block_288_384 :
    oddScaledBlock 1000000000000 288 96 = 143840926290 := by
  have b0 : oddScaledBlock 1000000000000 288 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 288 1 = 1733102253 :=
    oddScaledBlock_step (w := 1733102253) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 288 2 = 3460217969 :=
    oddScaledBlock_step (w := 1727115716) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 288 3 = 5181388364 :=
    oddScaledBlock_step (w := 1721170395) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 288 4 = 6896654230 :=
    oddScaledBlock_step (w := 1715265866) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 288 5 = 8606055939 :=
    oddScaledBlock_step (w := 1709401709) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 288 6 = 10309633451 :=
    oddScaledBlock_step (w := 1703577512) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 288 7 = 12007426320 :=
    oddScaledBlock_step (w := 1697792869) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 288 8 = 13699473697 :=
    oddScaledBlock_step (w := 1692047377) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 288 9 = 15385814337 :=
    oddScaledBlock_step (w := 1686340640) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 288 10 = 17066486605 :=
    oddScaledBlock_step (w := 1680672268) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 288 11 = 18741528481 :=
    oddScaledBlock_step (w := 1675041876) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 288 12 = 20410977562 :=
    oddScaledBlock_step (w := 1669449081) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 288 13 = 22074871072 :=
    oddScaledBlock_step (w := 1663893510) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 288 14 = 23733245864 :=
    oddScaledBlock_step (w := 1658374792) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 288 15 = 25386138425 :=
    oddScaledBlock_step (w := 1652892561) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 288 16 = 27033584882 :=
    oddScaledBlock_step (w := 1647446457) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 288 17 = 28675621006 :=
    oddScaledBlock_step (w := 1642036124) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 288 18 = 30312282217 :=
    oddScaledBlock_step (w := 1636661211) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 288 19 = 31943603587 :=
    oddScaledBlock_step (w := 1631321370) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 288 20 = 33569619847 :=
    oddScaledBlock_step (w := 1626016260) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 288 21 = 35190365389 :=
    oddScaledBlock_step (w := 1620745542) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 288 22 = 36805874274 :=
    oddScaledBlock_step (w := 1615508885) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 288 23 = 38416180232 :=
    oddScaledBlock_step (w := 1610305958) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 288 24 = 40021316668 :=
    oddScaledBlock_step (w := 1605136436) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 288 25 = 41621316668 :=
    oddScaledBlock_step (w := 1600000000) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 288 26 = 43216212999 :=
    oddScaledBlock_step (w := 1594896331) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 288 27 = 44806038118 :=
    oddScaledBlock_step (w := 1589825119) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 288 28 = 46390824171 :=
    oddScaledBlock_step (w := 1584786053) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 288 29 = 47970603001 :=
    oddScaledBlock_step (w := 1579778830) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 288 30 = 49545406150 :=
    oddScaledBlock_step (w := 1574803149) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 288 31 = 51115264862 :=
    oddScaledBlock_step (w := 1569858712) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 288 32 = 52680210088 :=
    oddScaledBlock_step (w := 1564945226) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 288 33 = 54240272490 :=
    oddScaledBlock_step (w := 1560062402) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 288 34 = 55795482443 :=
    oddScaledBlock_step (w := 1555209953) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 288 35 = 57345870039 :=
    oddScaledBlock_step (w := 1550387596) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 288 36 = 58891465093 :=
    oddScaledBlock_step (w := 1545595054) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 288 37 = 60432297142 :=
    oddScaledBlock_step (w := 1540832049) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 288 38 = 61968395452 :=
    oddScaledBlock_step (w := 1536098310) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 288 39 = 63499789020 :=
    oddScaledBlock_step (w := 1531393568) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 288 40 = 65026506577 :=
    oddScaledBlock_step (w := 1526717557) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 288 41 = 66548576592 :=
    oddScaledBlock_step (w := 1522070015) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 288 42 = 68066027274 :=
    oddScaledBlock_step (w := 1517450682) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 288 43 = 69578886578 :=
    oddScaledBlock_step (w := 1512859304) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 288 44 = 71087182203 :=
    oddScaledBlock_step (w := 1508295625) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 288 45 = 72590941601 :=
    oddScaledBlock_step (w := 1503759398) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 288 46 = 74090191975 :=
    oddScaledBlock_step (w := 1499250374) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 288 47 = 75584960285 :=
    oddScaledBlock_step (w := 1494768310) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 288 48 = 77075273250 :=
    oddScaledBlock_step (w := 1490312965) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 288 49 = 78561157351 :=
    oddScaledBlock_step (w := 1485884101) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 288 50 = 80042638832 :=
    oddScaledBlock_step (w := 1481481481) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 288 51 = 81519743706 :=
    oddScaledBlock_step (w := 1477104874) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 288 52 = 82992497756 :=
    oddScaledBlock_step (w := 1472754050) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 288 53 = 84460926537 :=
    oddScaledBlock_step (w := 1468428781) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 288 54 = 85925055380 :=
    oddScaledBlock_step (w := 1464128843) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 288 55 = 87384909394 :=
    oddScaledBlock_step (w := 1459854014) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 288 56 = 88840513469 :=
    oddScaledBlock_step (w := 1455604075) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 288 57 = 90291892278 :=
    oddScaledBlock_step (w := 1451378809) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 288 58 = 91739070280 :=
    oddScaledBlock_step (w := 1447178002) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 288 59 = 93182071723 :=
    oddScaledBlock_step (w := 1443001443) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 288 60 = 94620920643 :=
    oddScaledBlock_step (w := 1438848920) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 288 61 = 96055640872 :=
    oddScaledBlock_step (w := 1434720229) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 288 62 = 97486256036 :=
    oddScaledBlock_step (w := 1430615164) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 288 63 = 98912789559 :=
    oddScaledBlock_step (w := 1426533523) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 288 64 = 100335264665 :=
    oddScaledBlock_step (w := 1422475106) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 288 65 = 101753704381 :=
    oddScaledBlock_step (w := 1418439716) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 288 66 = 103168131538 :=
    oddScaledBlock_step (w := 1414427157) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 288 67 = 104578568773 :=
    oddScaledBlock_step (w := 1410437235) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 288 68 = 105985038533 :=
    oddScaledBlock_step (w := 1406469760) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 288 69 = 107387563077 :=
    oddScaledBlock_step (w := 1402524544) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 288 70 = 108786164475 :=
    oddScaledBlock_step (w := 1398601398) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 288 71 = 110180864614 :=
    oddScaledBlock_step (w := 1394700139) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 288 72 = 111571685198 :=
    oddScaledBlock_step (w := 1390820584) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 288 73 = 112958647750 :=
    oddScaledBlock_step (w := 1386962552) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 288 74 = 114341773614 :=
    oddScaledBlock_step (w := 1383125864) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 288 75 = 115721083958 :=
    oddScaledBlock_step (w := 1379310344) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 288 76 = 117096599776 :=
    oddScaledBlock_step (w := 1375515818) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 288 77 = 118468341888 :=
    oddScaledBlock_step (w := 1371742112) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 288 78 = 119836330944 :=
    oddScaledBlock_step (w := 1367989056) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 288 79 = 121200587424 :=
    oddScaledBlock_step (w := 1364256480) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 288 80 = 122561131641 :=
    oddScaledBlock_step (w := 1360544217) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 288 81 = 123917983744 :=
    oddScaledBlock_step (w := 1356852103) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 288 82 = 125271163716 :=
    oddScaledBlock_step (w := 1353179972) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 288 83 = 126620691381 :=
    oddScaledBlock_step (w := 1349527665) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 288 84 = 127966586401 :=
    oddScaledBlock_step (w := 1345895020) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 288 85 = 129308868280 :=
    oddScaledBlock_step (w := 1342281879) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 288 86 = 130647556365 :=
    oddScaledBlock_step (w := 1338688085) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 288 87 = 131982669849 :=
    oddScaledBlock_step (w := 1335113484) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 288 88 = 133314227771 :=
    oddScaledBlock_step (w := 1331557922) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 288 89 = 134642249019 :=
    oddScaledBlock_step (w := 1328021248) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 288 90 = 135966752330 :=
    oddScaledBlock_step (w := 1324503311) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 288 91 = 137287756293 :=
    oddScaledBlock_step (w := 1321003963) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 288 92 = 138605279349 :=
    oddScaledBlock_step (w := 1317523056) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 288 93 = 139919339795 :=
    oddScaledBlock_step (w := 1314060446) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 288 94 = 141229955784 :=
    oddScaledBlock_step (w := 1310615989) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 288 95 = 142537145326 :=
    oddScaledBlock_step (w := 1307189542) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 288 96 = 143840926290 :=
    oddScaledBlock_step (w := 1303780964) b95 (by norm_num)
  exact b96

theorem block_384_480 :
    oddScaledBlock 1000000000000 384 96 = 111571724750 := by
  have b0 : oddScaledBlock 1000000000000 384 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 384 1 = 1300390117 :=
    oddScaledBlock_step (w := 1300390117) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 384 2 = 2597406978 :=
    oddScaledBlock_step (w := 1297016861) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 384 3 = 3891068038 :=
    oddScaledBlock_step (w := 1293661060) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 384 4 = 5181390618 :=
    oddScaledBlock_step (w := 1290322580) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 384 5 = 6468391905 :=
    oddScaledBlock_step (w := 1287001287) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 384 6 = 7752088952 :=
    oddScaledBlock_step (w := 1283697047) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 384 7 = 9032498683 :=
    oddScaledBlock_step (w := 1280409731) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 384 8 = 10309637891 :=
    oddScaledBlock_step (w := 1277139208) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 384 9 = 11583523241 :=
    oddScaledBlock_step (w := 1273885350) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 384 10 = 12854171271 :=
    oddScaledBlock_step (w := 1270648030) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 384 11 = 14121598393 :=
    oddScaledBlock_step (w := 1267427122) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 384 12 = 15385820896 :=
    oddScaledBlock_step (w := 1264222503) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 384 13 = 16646854943 :=
    oddScaledBlock_step (w := 1261034047) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 384 14 = 17904716578 :=
    oddScaledBlock_step (w := 1257861635) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 384 15 = 19159421722 :=
    oddScaledBlock_step (w := 1254705144) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 384 16 = 20410986177 :=
    oddScaledBlock_step (w := 1251564455) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 384 17 = 21659425627 :=
    oddScaledBlock_step (w := 1248439450) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 384 18 = 22904755639 :=
    oddScaledBlock_step (w := 1245330012) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 384 19 = 24146991663 :=
    oddScaledBlock_step (w := 1242236024) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 384 20 = 25386149035 :=
    oddScaledBlock_step (w := 1239157372) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 384 21 = 26622242978 :=
    oddScaledBlock_step (w := 1236093943) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 384 22 = 27855288600 :=
    oddScaledBlock_step (w := 1233045622) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 384 23 = 29085300900 :=
    oddScaledBlock_step (w := 1230012300) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 384 24 = 30312294765 :=
    oddScaledBlock_step (w := 1226993865) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 384 25 = 31536284973 :=
    oddScaledBlock_step (w := 1223990208) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 384 26 = 32757286194 :=
    oddScaledBlock_step (w := 1221001221) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 384 27 = 33975312990 :=
    oddScaledBlock_step (w := 1218026796) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 384 28 = 35190379818 :=
    oddScaledBlock_step (w := 1215066828) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 384 29 = 36402501030 :=
    oddScaledBlock_step (w := 1212121212) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 384 30 = 37611690872 :=
    oddScaledBlock_step (w := 1209189842) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 384 31 = 38817963489 :=
    oddScaledBlock_step (w := 1206272617) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 384 32 = 40021332923 :=
    oddScaledBlock_step (w := 1203369434) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 384 33 = 41221813115 :=
    oddScaledBlock_step (w := 1200480192) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 384 34 = 42419417905 :=
    oddScaledBlock_step (w := 1197604790) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 384 35 = 43614161035 :=
    oddScaledBlock_step (w := 1194743130) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 384 36 = 44806056148 :=
    oddScaledBlock_step (w := 1191895113) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 384 37 = 45995116790 :=
    oddScaledBlock_step (w := 1189060642) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 384 38 = 47181356410 :=
    oddScaledBlock_step (w := 1186239620) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 384 39 = 48364788362 :=
    oddScaledBlock_step (w := 1183431952) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 384 40 = 49545425906 :=
    oddScaledBlock_step (w := 1180637544) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 384 41 = 50723282207 :=
    oddScaledBlock_step (w := 1177856301) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 384 42 = 51898370338 :=
    oddScaledBlock_step (w := 1175088131) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 384 43 = 53070703280 :=
    oddScaledBlock_step (w := 1172332942) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 384 44 = 54240293923 :=
    oddScaledBlock_step (w := 1169590643) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 384 45 = 55407155066 :=
    oddScaledBlock_step (w := 1166861143) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 384 46 = 56571299419 :=
    oddScaledBlock_step (w := 1164144353) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 384 47 = 57732739604 :=
    oddScaledBlock_step (w := 1161440185) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 384 48 = 58891488155 :=
    oddScaledBlock_step (w := 1158748551) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 384 49 = 60047557519 :=
    oddScaledBlock_step (w := 1156069364) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 384 50 = 61200960056 :=
    oddScaledBlock_step (w := 1153402537) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 384 51 = 62351708042 :=
    oddScaledBlock_step (w := 1150747986) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 384 52 = 63499813667 :=
    oddScaledBlock_step (w := 1148105625) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 384 53 = 64645289039 :=
    oddScaledBlock_step (w := 1145475372) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 384 54 = 65788146181 :=
    oddScaledBlock_step (w := 1142857142) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 384 55 = 66928397036 :=
    oddScaledBlock_step (w := 1140250855) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 384 56 = 68066053463 :=
    oddScaledBlock_step (w := 1137656427) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 384 57 = 69201127242 :=
    oddScaledBlock_step (w := 1135073779) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 384 58 = 70333630073 :=
    oddScaledBlock_step (w := 1132502831) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 384 59 = 71463573575 :=
    oddScaledBlock_step (w := 1129943502) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 384 60 = 72590969290 :=
    oddScaledBlock_step (w := 1127395715) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 384 61 = 73715828682 :=
    oddScaledBlock_step (w := 1124859392) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 384 62 = 74838163137 :=
    oddScaledBlock_step (w := 1122334455) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 384 63 = 75957983965 :=
    oddScaledBlock_step (w := 1119820828) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 384 64 = 77075302400 :=
    oddScaledBlock_step (w := 1117318435) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 384 65 = 78190129601 :=
    oddScaledBlock_step (w := 1114827201) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 384 66 = 79302476653 :=
    oddScaledBlock_step (w := 1112347052) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 384 67 = 80412354566 :=
    oddScaledBlock_step (w := 1109877913) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 384 68 = 81519774278 :=
    oddScaledBlock_step (w := 1107419712) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 384 69 = 82624746653 :=
    oddScaledBlock_step (w := 1104972375) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 384 70 = 83727282485 :=
    oddScaledBlock_step (w := 1102535832) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 384 71 = 84827392496 :=
    oddScaledBlock_step (w := 1100110011) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 384 72 = 85925087336 :=
    oddScaledBlock_step (w := 1097694840) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 384 73 = 87020377587 :=
    oddScaledBlock_step (w := 1095290251) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 384 74 = 88113273761 :=
    oddScaledBlock_step (w := 1092896174) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 384 75 = 89203786301 :=
    oddScaledBlock_step (w := 1090512540) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 384 76 = 90291925582 :=
    oddScaledBlock_step (w := 1088139281) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 384 77 = 91377701912 :=
    oddScaledBlock_step (w := 1085776330) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 384 78 = 92461125530 :=
    oddScaledBlock_step (w := 1083423618) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 384 79 = 93542206611 :=
    oddScaledBlock_step (w := 1081081081) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 384 80 = 94620955262 :=
    oddScaledBlock_step (w := 1078748651) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 384 81 = 95697381526 :=
    oddScaledBlock_step (w := 1076426264) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 384 82 = 96771495382 :=
    oddScaledBlock_step (w := 1074113856) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 384 83 = 97843306743 :=
    oddScaledBlock_step (w := 1071811361) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 384 84 = 98912825459 :=
    oddScaledBlock_step (w := 1069518716) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 384 85 = 99980061318 :=
    oddScaledBlock_step (w := 1067235859) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 384 86 = 101045024044 :=
    oddScaledBlock_step (w := 1064962726) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 384 87 = 102107723300 :=
    oddScaledBlock_step (w := 1062699256) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 384 88 = 103168168687 :=
    oddScaledBlock_step (w := 1060445387) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 384 89 = 104226369745 :=
    oddScaledBlock_step (w := 1058201058) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 384 90 = 105282335954 :=
    oddScaledBlock_step (w := 1055966209) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 384 91 = 106336076733 :=
    oddScaledBlock_step (w := 1053740779) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 384 92 = 107387601443 :=
    oddScaledBlock_step (w := 1051524710) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 384 93 = 108436919386 :=
    oddScaledBlock_step (w := 1049317943) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 384 94 = 109484039804 :=
    oddScaledBlock_step (w := 1047120418) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 384 95 = 110528971883 :=
    oddScaledBlock_step (w := 1044932079) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 384 96 = 111571724750 :=
    oddScaledBlock_step (w := 1042752867) b95 (by norm_num)
  exact b96

theorem block_480_576 :
    oddScaledBlock 1000000000000 480 96 = 91160750726 := by
  have b0 : oddScaledBlock 1000000000000 480 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 480 1 = 1040582726 :=
    oddScaledBlock_step (w := 1040582726) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 480 2 = 2079004325 :=
    oddScaledBlock_step (w := 1038421599) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 480 3 = 3115273755 :=
    oddScaledBlock_step (w := 1036269430) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 480 4 = 4149399918 :=
    oddScaledBlock_step (w := 1034126163) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 480 5 = 5181391662 :=
    oddScaledBlock_step (w := 1031991744) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 480 6 = 6211257779 :=
    oddScaledBlock_step (w := 1029866117) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 480 7 = 7239007008 :=
    oddScaledBlock_step (w := 1027749229) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 480 8 = 8264648033 :=
    oddScaledBlock_step (w := 1025641025) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 480 9 = 9288189486 :=
    oddScaledBlock_step (w := 1023541453) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 480 10 = 10309639945 :=
    oddScaledBlock_step (w := 1021450459) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 480 11 = 11329007936 :=
    oddScaledBlock_step (w := 1019367991) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 480 12 = 12346301933 :=
    oddScaledBlock_step (w := 1017293997) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 480 13 = 13361530359 :=
    oddScaledBlock_step (w := 1015228426) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 480 14 = 14374701584 :=
    oddScaledBlock_step (w := 1013171225) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 480 15 = 15385823929 :=
    oddScaledBlock_step (w := 1011122345) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 480 16 = 16394905664 :=
    oddScaledBlock_step (w := 1009081735) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 480 17 = 17401955009 :=
    oddScaledBlock_step (w := 1007049345) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 480 18 = 18406980134 :=
    oddScaledBlock_step (w := 1005025125) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 480 19 = 19409989161 :=
    oddScaledBlock_step (w := 1003009027) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 480 20 = 20410990162 :=
    oddScaledBlock_step (w := 1001001001) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 480 21 = 21409991161 :=
    oddScaledBlock_step (w := 999000999) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 480 22 = 22407000134 :=
    oddScaledBlock_step (w := 997008973) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 480 23 = 23402025009 :=
    oddScaledBlock_step (w := 995024875) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 480 24 = 24395073668 :=
    oddScaledBlock_step (w := 993048659) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 480 25 = 25386153945 :=
    oddScaledBlock_step (w := 991080277) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 480 26 = 26375273628 :=
    oddScaledBlock_step (w := 989119683) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 480 27 = 27362440459 :=
    oddScaledBlock_step (w := 987166831) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 480 28 = 28347662133 :=
    oddScaledBlock_step (w := 985221674) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 480 29 = 29330946302 :=
    oddScaledBlock_step (w := 983284169) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 480 30 = 30312300570 :=
    oddScaledBlock_step (w := 981354268) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 480 31 = 31291732499 :=
    oddScaledBlock_step (w := 979431929) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 480 32 = 32269249605 :=
    oddScaledBlock_step (w := 977517106) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 480 33 = 33244859361 :=
    oddScaledBlock_step (w := 975609756) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 480 34 = 34218569195 :=
    oddScaledBlock_step (w := 973709834) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 480 35 = 35190386493 :=
    oddScaledBlock_step (w := 971817298) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 480 36 = 36160318597 :=
    oddScaledBlock_step (w := 969932104) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 480 37 = 37128372808 :=
    oddScaledBlock_step (w := 968054211) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 480 38 = 38094556382 :=
    oddScaledBlock_step (w := 966183574) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 480 39 = 39058876536 :=
    oddScaledBlock_step (w := 964320154) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 480 40 = 40021340443 :=
    oddScaledBlock_step (w := 962463907) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 480 41 = 40981955236 :=
    oddScaledBlock_step (w := 960614793) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 480 42 = 41940728006 :=
    oddScaledBlock_step (w := 958772770) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 480 43 = 42897665805 :=
    oddScaledBlock_step (w := 956937799) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 480 44 = 43852775642 :=
    oddScaledBlock_step (w := 955109837) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 480 45 = 44806064488 :=
    oddScaledBlock_step (w := 953288846) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 480 46 = 45757539273 :=
    oddScaledBlock_step (w := 951474785) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 480 47 = 46707206889 :=
    oddScaledBlock_step (w := 949667616) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 480 48 = 47655074187 :=
    oddScaledBlock_step (w := 947867298) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 480 49 = 48601147980 :=
    oddScaledBlock_step (w := 946073793) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 480 50 = 49545435043 :=
    oddScaledBlock_step (w := 944287063) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 480 51 = 50487942111 :=
    oddScaledBlock_step (w := 942507068) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 480 52 = 51428675883 :=
    oddScaledBlock_step (w := 940733772) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 480 53 = 52367643019 :=
    oddScaledBlock_step (w := 938967136) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 480 54 = 53304850141 :=
    oddScaledBlock_step (w := 937207122) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 480 55 = 54240303836 :=
    oddScaledBlock_step (w := 935453695) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 480 56 = 55174010652 :=
    oddScaledBlock_step (w := 933706816) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 480 57 = 56105977101 :=
    oddScaledBlock_step (w := 931966449) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 480 58 = 57036209659 :=
    oddScaledBlock_step (w := 930232558) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 480 59 = 57964714765 :=
    oddScaledBlock_step (w := 928505106) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 480 60 = 58891498824 :=
    oddScaledBlock_step (w := 926784059) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 480 61 = 59816568204 :=
    oddScaledBlock_step (w := 925069380) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 480 62 = 60739929238 :=
    oddScaledBlock_step (w := 923361034) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 480 63 = 61661588224 :=
    oddScaledBlock_step (w := 921658986) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 480 64 = 62581551425 :=
    oddScaledBlock_step (w := 919963201) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 480 65 = 63499825070 :=
    oddScaledBlock_step (w := 918273645) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 480 66 = 64416415354 :=
    oddScaledBlock_step (w := 916590284) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 480 67 = 65331328437 :=
    oddScaledBlock_step (w := 914913083) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 480 68 = 66244570446 :=
    oddScaledBlock_step (w := 913242009) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 480 69 = 67156147474 :=
    oddScaledBlock_step (w := 911577028) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 480 70 = 68066065581 :=
    oddScaledBlock_step (w := 909918107) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 480 71 = 68974330794 :=
    oddScaledBlock_step (w := 908265213) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 480 72 = 69880949107 :=
    oddScaledBlock_step (w := 906618313) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 480 73 = 70785926482 :=
    oddScaledBlock_step (w := 904977375) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 480 74 = 71689268848 :=
    oddScaledBlock_step (w := 903342366) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 480 75 = 72590982103 :=
    oddScaledBlock_step (w := 901713255) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 480 76 = 73491072112 :=
    oddScaledBlock_step (w := 900090009) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 480 77 = 74389544708 :=
    oddScaledBlock_step (w := 898472596) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 480 78 = 75286405694 :=
    oddScaledBlock_step (w := 896860986) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 480 79 = 76181660841 :=
    oddScaledBlock_step (w := 895255147) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 480 80 = 77075315890 :=
    oddScaledBlock_step (w := 893655049) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 480 81 = 77967376550 :=
    oddScaledBlock_step (w := 892060660) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 480 82 = 78857848500 :=
    oddScaledBlock_step (w := 890471950) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 480 83 = 79746737388 :=
    oddScaledBlock_step (w := 888888888) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 480 84 = 80634048834 :=
    oddScaledBlock_step (w := 887311446) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 480 85 = 81519788426 :=
    oddScaledBlock_step (w := 885739592) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 480 86 = 82403961723 :=
    oddScaledBlock_step (w := 884173297) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 480 87 = 83286574256 :=
    oddScaledBlock_step (w := 882612533) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 480 88 = 84167631524 :=
    oddScaledBlock_step (w := 881057268) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 480 89 = 85047138999 :=
    oddScaledBlock_step (w := 879507475) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 480 90 = 85925102124 :=
    oddScaledBlock_step (w := 877963125) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 480 91 = 86801526313 :=
    oddScaledBlock_step (w := 876424189) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 480 92 = 87676416951 :=
    oddScaledBlock_step (w := 874890638) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 480 93 = 88549779396 :=
    oddScaledBlock_step (w := 873362445) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 480 94 = 89421618977 :=
    oddScaledBlock_step (w := 871839581) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 480 95 = 90291940996 :=
    oddScaledBlock_step (w := 870322019) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 480 96 = 91160750726 :=
    oddScaledBlock_step (w := 868809730) b95 (by norm_num)
  exact b96

theorem block_576_672 :
    oddScaledBlock 1000000000000 576 96 = 77075323210 := by
  have b0 : oddScaledBlock 1000000000000 576 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 576 1 = 867302688 :=
    oddScaledBlock_step (w := 867302688) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 576 2 = 1733103553 :=
    oddScaledBlock_step (w := 865800865) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 576 3 = 2597407788 :=
    oddScaledBlock_step (w := 864304235) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 576 4 = 3460220557 :=
    oddScaledBlock_step (w := 862812769) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 576 5 = 4321546999 :=
    oddScaledBlock_step (w := 861326442) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 576 6 = 5181392226 :=
    oddScaledBlock_step (w := 859845227) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 576 7 = 6039761324 :=
    oddScaledBlock_step (w := 858369098) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 576 8 = 6896659353 :=
    oddScaledBlock_step (w := 856898029) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 576 9 = 7752091346 :=
    oddScaledBlock_step (w := 855431993) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 576 10 = 8606062310 :=
    oddScaledBlock_step (w := 853970964) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 576 11 = 9458577229 :=
    oddScaledBlock_step (w := 852514919) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 576 12 = 10309641058 :=
    oddScaledBlock_step (w := 851063829) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 576 13 = 11159258730 :=
    oddScaledBlock_step (w := 849617672) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 576 14 = 12007435150 :=
    oddScaledBlock_step (w := 848176420) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 576 15 = 12854175200 :=
    oddScaledBlock_step (w := 846740050) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 576 16 = 13699483737 :=
    oddScaledBlock_step (w := 845308537) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 576 17 = 14543365593 :=
    oddScaledBlock_step (w := 843881856) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 576 18 = 15385825576 :=
    oddScaledBlock_step (w := 842459983) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 576 19 = 16226868469 :=
    oddScaledBlock_step (w := 841042893) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 576 20 = 17066499031 :=
    oddScaledBlock_step (w := 839630562) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 576 21 = 17904721998 :=
    oddScaledBlock_step (w := 838222967) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 576 22 = 18741542081 :=
    oddScaledBlock_step (w := 836820083) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 576 23 = 19576963969 :=
    oddScaledBlock_step (w := 835421888) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 576 24 = 20410992325 :=
    oddScaledBlock_step (w := 834028356) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 576 25 = 21243631792 :=
    oddScaledBlock_step (w := 832639467) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 576 26 = 22074886987 :=
    oddScaledBlock_step (w := 831255195) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 576 27 = 22904762505 :=
    oddScaledBlock_step (w := 829875518) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 576 28 = 23733262919 :=
    oddScaledBlock_step (w := 828500414) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 576 29 = 24560392778 :=
    oddScaledBlock_step (w := 827129859) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 576 30 = 25386156609 :=
    oddScaledBlock_step (w := 825763831) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 576 31 = 26210558917 :=
    oddScaledBlock_step (w := 824402308) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 576 32 = 27033604184 :=
    oddScaledBlock_step (w := 823045267) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 576 33 = 27855296870 :=
    oddScaledBlock_step (w := 821692686) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 576 34 = 28675641414 :=
    oddScaledBlock_step (w := 820344544) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 576 35 = 29494642233 :=
    oddScaledBlock_step (w := 819000819) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 576 36 = 30312303721 :=
    oddScaledBlock_step (w := 817661488) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 576 37 = 31128630251 :=
    oddScaledBlock_step (w := 816326530) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 576 38 = 31943626176 :=
    oddScaledBlock_step (w := 814995925) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 576 39 = 32757295826 :=
    oddScaledBlock_step (w := 813669650) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 576 40 = 33569643510 :=
    oddScaledBlock_step (w := 812347684) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 576 41 = 34380673518 :=
    oddScaledBlock_step (w := 811030008) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 576 42 = 35190390117 :=
    oddScaledBlock_step (w := 809716599) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 576 43 = 35998797554 :=
    oddScaledBlock_step (w := 808407437) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 576 44 = 36805900056 :=
    oddScaledBlock_step (w := 807102502) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 576 45 = 37611701828 :=
    oddScaledBlock_step (w := 805801772) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 576 46 = 38416207057 :=
    oddScaledBlock_step (w := 804505229) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 576 47 = 39219419908 :=
    oddScaledBlock_step (w := 803212851) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 576 48 = 40021344527 :=
    oddScaledBlock_step (w := 801924619) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 576 49 = 40821985039 :=
    oddScaledBlock_step (w := 800640512) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 576 50 = 41621345550 :=
    oddScaledBlock_step (w := 799360511) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 576 51 = 42419430146 :=
    oddScaledBlock_step (w := 798084596) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 576 52 = 43216242895 :=
    oddScaledBlock_step (w := 796812749) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 576 53 = 44011787843 :=
    oddScaledBlock_step (w := 795544948) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 576 54 = 44806069018 :=
    oddScaledBlock_step (w := 794281175) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 576 55 = 45599090429 :=
    oddScaledBlock_step (w := 793021411) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 576 56 = 46390856066 :=
    oddScaledBlock_step (w := 791765637) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 576 57 = 47181369899 :=
    oddScaledBlock_step (w := 790513833) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 576 58 = 47970635881 :=
    oddScaledBlock_step (w := 789265982) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 576 59 = 48758657945 :=
    oddScaledBlock_step (w := 788022064) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 576 60 = 49545440006 :=
    oddScaledBlock_step (w := 786782061) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 576 61 = 50330985960 :=
    oddScaledBlock_step (w := 785545954) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 576 62 = 51115299685 :=
    oddScaledBlock_step (w := 784313725) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 576 63 = 51898385041 :=
    oddScaledBlock_step (w := 783085356) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 576 64 = 52680245869 :=
    oddScaledBlock_step (w := 781860828) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 576 65 = 53460885993 :=
    oddScaledBlock_step (w := 780640124) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 576 66 = 54240309219 :=
    oddScaledBlock_step (w := 779423226) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 576 67 = 55018519335 :=
    oddScaledBlock_step (w := 778210116) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 576 68 = 55795520112 :=
    oddScaledBlock_step (w := 777000777) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 576 69 = 56571315302 :=
    oddScaledBlock_step (w := 775795190) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 576 70 = 57345908640 :=
    oddScaledBlock_step (w := 774593338) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 576 71 = 58119303844 :=
    oddScaledBlock_step (w := 773395204) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 576 72 = 58891504616 :=
    oddScaledBlock_step (w := 772200772) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 576 73 = 59662514639 :=
    oddScaledBlock_step (w := 771010023) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 576 74 = 60432337579 :=
    oddScaledBlock_step (w := 769822940) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 576 75 = 61200977087 :=
    oddScaledBlock_step (w := 768639508) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 576 76 = 61968436795 :=
    oddScaledBlock_step (w := 767459708) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 576 77 = 62734720319 :=
    oddScaledBlock_step (w := 766283524) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 576 78 = 63499831260 :=
    oddScaledBlock_step (w := 765110941) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 576 79 = 64263773200 :=
    oddScaledBlock_step (w := 763941940) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 576 80 = 65026549706 :=
    oddScaledBlock_step (w := 762776506) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 576 81 = 65788164329 :=
    oddScaledBlock_step (w := 761614623) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 576 82 = 66548620602 :=
    oddScaledBlock_step (w := 760456273) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 576 83 = 67307922044 :=
    oddScaledBlock_step (w := 759301442) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 576 84 = 68066072157 :=
    oddScaledBlock_step (w := 758150113) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 576 85 = 68823074428 :=
    oddScaledBlock_step (w := 757002271) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 576 86 = 69578932326 :=
    oddScaledBlock_step (w := 755857898) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 576 87 = 70333649307 :=
    oddScaledBlock_step (w := 754716981) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 576 88 = 71087228809 :=
    oddScaledBlock_step (w := 753579502) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 576 89 = 71839674256 :=
    oddScaledBlock_step (w := 752445447) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 576 90 = 72590989056 :=
    oddScaledBlock_step (w := 751314800) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 576 91 = 73341176602 :=
    oddScaledBlock_step (w := 750187546) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 576 92 = 74090240272 :=
    oddScaledBlock_step (w := 749063670) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 576 93 = 74838183428 :=
    oddScaledBlock_step (w := 747943156) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 576 94 = 75585009417 :=
    oddScaledBlock_step (w := 746825989) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 576 95 = 76330721572 :=
    oddScaledBlock_step (w := 745712155) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 576 96 = 77075323210 :=
    oddScaledBlock_step (w := 744601638) b95 (by norm_num)
  exact b96

theorem block_672_768 :
    oddScaledBlock 1000000000000 672 96 = 66765685451 := by
  have b0 : oddScaledBlock 1000000000000 672 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 672 1 = 743494423 :=
    oddScaledBlock_step (w := 743494423) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 672 2 = 1485884920 :=
    oddScaledBlock_step (w := 742390497) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 672 3 = 2227174764 :=
    oddScaledBlock_step (w := 741289844) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 672 4 = 2967367214 :=
    oddScaledBlock_step (w := 740192450) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 672 5 = 3706465514 :=
    oddScaledBlock_step (w := 739098300) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 672 6 = 4444472894 :=
    oddScaledBlock_step (w := 738007380) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 672 7 = 5181392569 :=
    oddScaledBlock_step (w := 736919675) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 672 8 = 5917227741 :=
    oddScaledBlock_step (w := 735835172) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 672 9 = 6651981598 :=
    oddScaledBlock_step (w := 734753857) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 672 10 = 7385657313 :=
    oddScaledBlock_step (w := 733675715) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 672 11 = 8118258045 :=
    oddScaledBlock_step (w := 732600732) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 672 12 = 8849786940 :=
    oddScaledBlock_step (w := 731528895) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 672 13 = 9580247129 :=
    oddScaledBlock_step (w := 730460189) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 672 14 = 10309641731 :=
    oddScaledBlock_step (w := 729394602) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 672 15 = 11037973850 :=
    oddScaledBlock_step (w := 728332119) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 672 16 = 11765246577 :=
    oddScaledBlock_step (w := 727272727) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 672 17 = 12491462989 :=
    oddScaledBlock_step (w := 726216412) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 672 18 = 13216626150 :=
    oddScaledBlock_step (w := 725163161) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 672 19 = 13940739111 :=
    oddScaledBlock_step (w := 724112961) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 672 20 = 14663804909 :=
    oddScaledBlock_step (w := 723065798) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 672 21 = 15385826569 :=
    oddScaledBlock_step (w := 722021660) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 672 22 = 16106807102 :=
    oddScaledBlock_step (w := 720980533) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 672 23 = 16826749506 :=
    oddScaledBlock_step (w := 719942404) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 672 24 = 17545656766 :=
    oddScaledBlock_step (w := 718907260) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 672 25 = 18263531855 :=
    oddScaledBlock_step (w := 717875089) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 672 26 = 18980377733 :=
    oddScaledBlock_step (w := 716845878) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 672 27 = 19696197346 :=
    oddScaledBlock_step (w := 715819613) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 672 28 = 20410993629 :=
    oddScaledBlock_step (w := 714796283) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 672 29 = 21124769503 :=
    oddScaledBlock_step (w := 713775874) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 672 30 = 21837527877 :=
    oddScaledBlock_step (w := 712758374) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 672 31 = 22549271649 :=
    oddScaledBlock_step (w := 711743772) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 672 32 = 23260003703 :=
    oddScaledBlock_step (w := 710732054) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 672 33 = 23969726910 :=
    oddScaledBlock_step (w := 709723207) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 672 34 = 24678444131 :=
    oddScaledBlock_step (w := 708717221) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 672 35 = 25386158214 :=
    oddScaledBlock_step (w := 707714083) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 672 36 = 26092871994 :=
    oddScaledBlock_step (w := 706713780) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 672 37 = 26798588296 :=
    oddScaledBlock_step (w := 705716302) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 672 38 = 27503309930 :=
    oddScaledBlock_step (w := 704721634) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 672 39 = 28207039697 :=
    oddScaledBlock_step (w := 703729767) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 672 40 = 28909780385 :=
    oddScaledBlock_step (w := 702740688) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 672 41 = 29611534770 :=
    oddScaledBlock_step (w := 701754385) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 672 42 = 30312305617 :=
    oddScaledBlock_step (w := 700770847) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 672 43 = 31012095679 :=
    oddScaledBlock_step (w := 699790062) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 672 44 = 31710907698 :=
    oddScaledBlock_step (w := 698812019) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 672 45 = 32408744404 :=
    oddScaledBlock_step (w := 697836706) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 672 46 = 33105608515 :=
    oddScaledBlock_step (w := 696864111) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 672 47 = 33801502739 :=
    oddScaledBlock_step (w := 695894224) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 672 48 = 34496429771 :=
    oddScaledBlock_step (w := 694927032) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 672 49 = 35190392297 :=
    oddScaledBlock_step (w := 693962526) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 672 50 = 35883392990 :=
    oddScaledBlock_step (w := 693000693) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 672 51 = 36575434512 :=
    oddScaledBlock_step (w := 692041522) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 672 52 = 37266519515 :=
    oddScaledBlock_step (w := 691085003) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 672 53 = 37956650639 :=
    oddScaledBlock_step (w := 690131124) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 672 54 = 38645830514 :=
    oddScaledBlock_step (w := 689179875) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 672 55 = 39334061759 :=
    oddScaledBlock_step (w := 688231245) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 672 56 = 40021346982 :=
    oddScaledBlock_step (w := 687285223) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 672 57 = 40707688780 :=
    oddScaledBlock_step (w := 686341798) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 672 58 = 41393089739 :=
    oddScaledBlock_step (w := 685400959) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 672 59 = 42077552435 :=
    oddScaledBlock_step (w := 684462696) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 672 60 = 42761079434 :=
    oddScaledBlock_step (w := 683526999) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 672 61 = 43443673290 :=
    oddScaledBlock_step (w := 682593856) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 672 62 = 44125336548 :=
    oddScaledBlock_step (w := 681663258) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 672 63 = 44806071742 :=
    oddScaledBlock_step (w := 680735194) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 672 64 = 45485881395 :=
    oddScaledBlock_step (w := 679809653) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 672 65 = 46164768020 :=
    oddScaledBlock_step (w := 678886625) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 672 66 = 46842734121 :=
    oddScaledBlock_step (w := 677966101) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 672 67 = 47519782191 :=
    oddScaledBlock_step (w := 677048070) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 672 68 = 48195914712 :=
    oddScaledBlock_step (w := 676132521) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 672 69 = 48871134158 :=
    oddScaledBlock_step (w := 675219446) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 672 70 = 49545442991 :=
    oddScaledBlock_step (w := 674308833) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 672 71 = 50218843664 :=
    oddScaledBlock_step (w := 673400673) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 672 72 = 50891338620 :=
    oddScaledBlock_step (w := 672494956) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 672 73 = 51562930292 :=
    oddScaledBlock_step (w := 671591672) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 672 74 = 52233621103 :=
    oddScaledBlock_step (w := 670690811) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 672 75 = 52903413467 :=
    oddScaledBlock_step (w := 669792364) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 672 76 = 53572309788 :=
    oddScaledBlock_step (w := 668896321) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 672 77 = 54240312460 :=
    oddScaledBlock_step (w := 668002672) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 672 78 = 54907423867 :=
    oddScaledBlock_step (w := 667111407) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 672 79 = 55573646385 :=
    oddScaledBlock_step (w := 666222518) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 672 80 = 56238982379 :=
    oddScaledBlock_step (w := 665335994) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 672 81 = 56903434206 :=
    oddScaledBlock_step (w := 664451827) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 672 82 = 57567004212 :=
    oddScaledBlock_step (w := 663570006) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 672 83 = 58229694735 :=
    oddScaledBlock_step (w := 662690523) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 672 84 = 58891508103 :=
    oddScaledBlock_step (w := 661813368) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 672 85 = 59552446635 :=
    oddScaledBlock_step (w := 660938532) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 672 86 = 60212512641 :=
    oddScaledBlock_step (w := 660066006) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 672 87 = 60871708422 :=
    oddScaledBlock_step (w := 659195781) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 672 88 = 61530036269 :=
    oddScaledBlock_step (w := 658327847) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 672 89 = 62187498464 :=
    oddScaledBlock_step (w := 657462195) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 672 90 = 62844097282 :=
    oddScaledBlock_step (w := 656598818) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 672 91 = 63499834986 :=
    oddScaledBlock_step (w := 655737704) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 672 92 = 64154713833 :=
    oddScaledBlock_step (w := 654878847) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 672 93 = 64808736069 :=
    oddScaledBlock_step (w := 654022236) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 672 94 = 65461903933 :=
    oddScaledBlock_step (w := 653167864) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 672 95 = 66114219653 :=
    oddScaledBlock_step (w := 652315720) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 672 96 = 66765685451 :=
    oddScaledBlock_step (w := 651465798) b95 (by norm_num)
  exact b96

theorem block_768_864 :
    oddScaledBlock 1000000000000 768 96 = 58891510365 := by
  have b0 : oddScaledBlock 1000000000000 768 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 768 1 = 650618087 :=
    oddScaledBlock_step (w := 650618087) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 768 2 = 1300390666 :=
    oddScaledBlock_step (w := 649772579) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 768 3 = 1949319932 :=
    oddScaledBlock_step (w := 648929266) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 768 4 = 2597408071 :=
    oddScaledBlock_step (w := 648088139) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 768 5 = 3244657261 :=
    oddScaledBlock_step (w := 647249190) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 768 6 = 3891069672 :=
    oddScaledBlock_step (w := 646412411) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 768 7 = 4536647464 :=
    oddScaledBlock_step (w := 645577792) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 768 8 = 5181392789 :=
    oddScaledBlock_step (w := 644745325) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 768 9 = 5825307792 :=
    oddScaledBlock_step (w := 643915003) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 768 10 = 6468394608 :=
    oddScaledBlock_step (w := 643086816) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 768 11 = 7110655365 :=
    oddScaledBlock_step (w := 642260757) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 768 12 = 7752092183 :=
    oddScaledBlock_step (w := 641436818) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 768 13 = 8392707173 :=
    oddScaledBlock_step (w := 640614990) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 768 14 = 9032502438 :=
    oddScaledBlock_step (w := 639795265) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 768 15 = 9671480073 :=
    oddScaledBlock_step (w := 638977635) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 768 16 = 10309642166 :=
    oddScaledBlock_step (w := 638162093) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 768 17 = 10946990795 :=
    oddScaledBlock_step (w := 637348629) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 768 18 = 11583528032 :=
    oddScaledBlock_step (w := 636537237) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 768 19 = 12219255940 :=
    oddScaledBlock_step (w := 635727908) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 768 20 = 12854176574 :=
    oddScaledBlock_step (w := 634920634) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 768 21 = 13488291983 :=
    oddScaledBlock_step (w := 634115409) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 768 22 = 14121604205 :=
    oddScaledBlock_step (w := 633312222) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 768 23 = 14754115273 :=
    oddScaledBlock_step (w := 632511068) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 768 24 = 15385827212 :=
    oddScaledBlock_step (w := 631711939) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 768 25 = 16016742038 :=
    oddScaledBlock_step (w := 630914826) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 768 26 = 16646861760 :=
    oddScaledBlock_step (w := 630119722) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 768 27 = 17276188380 :=
    oddScaledBlock_step (w := 629326620) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 768 28 = 17904723892 :=
    oddScaledBlock_step (w := 628535512) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 768 29 = 18532470282 :=
    oddScaledBlock_step (w := 627746390) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 768 30 = 19159429529 :=
    oddScaledBlock_step (w := 626959247) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 768 31 = 19785603605 :=
    oddScaledBlock_step (w := 626174076) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 768 32 = 20410994474 :=
    oddScaledBlock_step (w := 625390869) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 768 33 = 21035604092 :=
    oddScaledBlock_step (w := 624609618) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 768 34 = 21659434410 :=
    oddScaledBlock_step (w := 623830318) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 768 35 = 22282487369 :=
    oddScaledBlock_step (w := 623052959) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 768 36 = 22904764904 :=
    oddScaledBlock_step (w := 622277535) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 768 37 = 23526268943 :=
    oddScaledBlock_step (w := 621504039) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 768 38 = 24147001407 :=
    oddScaledBlock_step (w := 620732464) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 768 39 = 24766964209 :=
    oddScaledBlock_step (w := 619962802) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 768 40 = 25386159255 :=
    oddScaledBlock_step (w := 619195046) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 768 41 = 26004588444 :=
    oddScaledBlock_step (w := 618429189) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 768 42 = 26622253669 :=
    oddScaledBlock_step (w := 617665225) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 768 43 = 27239156815 :=
    oddScaledBlock_step (w := 616903146) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 768 44 = 27855299760 :=
    oddScaledBlock_step (w := 616142945) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 768 45 = 28470684375 :=
    oddScaledBlock_step (w := 615384615) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 768 46 = 29085312524 :=
    oddScaledBlock_step (w := 614628149) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 768 47 = 29699186066 :=
    oddScaledBlock_step (w := 613873542) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 768 48 = 30312306850 :=
    oddScaledBlock_step (w := 613120784) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 768 49 = 30924676721 :=
    oddScaledBlock_step (w := 612369871) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 768 50 = 31536297516 :=
    oddScaledBlock_step (w := 611620795) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 768 51 = 32147171065 :=
    oddScaledBlock_step (w := 610873549) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 768 52 = 32757299191 :=
    oddScaledBlock_step (w := 610128126) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 768 53 = 33366683712 :=
    oddScaledBlock_step (w := 609384521) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 768 54 = 33975326438 :=
    oddScaledBlock_step (w := 608642726) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 768 55 = 34583229173 :=
    oddScaledBlock_step (w := 607902735) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 768 56 = 35190393714 :=
    oddScaledBlock_step (w := 607164541) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 768 57 = 35796821852 :=
    oddScaledBlock_step (w := 606428138) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 768 58 = 36402515371 :=
    oddScaledBlock_step (w := 605693519) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 768 59 = 37007476048 :=
    oddScaledBlock_step (w := 604960677) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 768 60 = 37611705655 :=
    oddScaledBlock_step (w := 604229607) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 768 61 = 38215205956 :=
    oddScaledBlock_step (w := 603500301) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 768 62 = 38817978710 :=
    oddScaledBlock_step (w := 602772754) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 768 63 = 39420025669 :=
    oddScaledBlock_step (w := 602046959) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 768 64 = 40021348579 :=
    oddScaledBlock_step (w := 601322910) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 768 65 = 40621949179 :=
    oddScaledBlock_step (w := 600600600) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 768 66 = 41221829202 :=
    oddScaledBlock_step (w := 599880023) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 768 67 = 41820990376 :=
    oddScaledBlock_step (w := 599161174) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 768 68 = 42419434421 :=
    oddScaledBlock_step (w := 598444045) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 768 69 = 43017163052 :=
    oddScaledBlock_step (w := 597728631) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 768 70 = 43614177977 :=
    oddScaledBlock_step (w := 597014925) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 768 71 = 44210480898 :=
    oddScaledBlock_step (w := 596302921) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 768 72 = 44806073512 :=
    oddScaledBlock_step (w := 595592614) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 768 73 = 45400957509 :=
    oddScaledBlock_step (w := 594883997) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 768 74 = 45995134573 :=
    oddScaledBlock_step (w := 594177064) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 768 75 = 46588606383 :=
    oddScaledBlock_step (w := 593471810) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 768 76 = 47181374610 :=
    oddScaledBlock_step (w := 592768227) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 768 77 = 47773440921 :=
    oddScaledBlock_step (w := 592066311) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 768 78 = 48364806976 :=
    oddScaledBlock_step (w := 591366055) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 768 79 = 48955474430 :=
    oddScaledBlock_step (w := 590667454) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 768 80 = 49545444931 :=
    oddScaledBlock_step (w := 589970501) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 768 81 = 50134720122 :=
    oddScaledBlock_step (w := 589275191) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 768 82 = 50723301640 :=
    oddScaledBlock_step (w := 588581518) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 768 83 = 51311191116 :=
    oddScaledBlock_step (w := 587889476) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 768 84 = 51898390176 :=
    oddScaledBlock_step (w := 587199060) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 768 85 = 52484900439 :=
    oddScaledBlock_step (w := 586510263) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 768 86 = 53070723520 :=
    oddScaledBlock_step (w := 585823081) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 768 87 = 53655861027 :=
    oddScaledBlock_step (w := 585137507) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 768 88 = 54240314562 :=
    oddScaledBlock_step (w := 584453535) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 768 89 = 54824085723 :=
    oddScaledBlock_step (w := 583771161) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 768 90 = 55407176102 :=
    oddScaledBlock_step (w := 583090379) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 768 91 = 55989587284 :=
    oddScaledBlock_step (w := 582411182) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 768 92 = 56571320850 :=
    oddScaledBlock_step (w := 581733566) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 768 93 = 57152378374 :=
    oddScaledBlock_step (w := 581057524) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 768 94 = 57732761426 :=
    oddScaledBlock_step (w := 580383052) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 768 95 = 58312471570 :=
    oddScaledBlock_step (w := 579710144) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 768 96 = 58891510365 :=
    oddScaledBlock_step (w := 579038795) b95 (by norm_num)
  exact b96

theorem block_864_960 :
    oddScaledBlock 1000000000000 864 96 = 52680252480 := by
  have b0 : oddScaledBlock 1000000000000 864 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 864 1 = 578368999 :=
    oddScaledBlock_step (w := 578368999) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 864 2 = 1156069750 :=
    oddScaledBlock_step (w := 577700751) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 864 3 = 1733103795 :=
    oddScaledBlock_step (w := 577034045) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 864 4 = 2309472671 :=
    oddScaledBlock_step (w := 576368876) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 864 5 = 2885177909 :=
    oddScaledBlock_step (w := 575705238) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 864 6 = 3460221037 :=
    oddScaledBlock_step (w := 575043128) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 864 7 = 4034603575 :=
    oddScaledBlock_step (w := 574382538) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 864 8 = 4608327040 :=
    oddScaledBlock_step (w := 573723465) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 864 9 = 5181392942 :=
    oddScaledBlock_step (w := 573065902) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 864 10 = 5753802787 :=
    oddScaledBlock_step (w := 572409845) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 864 11 = 6325558075 :=
    oddScaledBlock_step (w := 571755288) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 864 12 = 6896660302 :=
    oddScaledBlock_step (w := 571102227) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 864 13 = 7467110958 :=
    oddScaledBlock_step (w := 570450656) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 864 14 = 8036911527 :=
    oddScaledBlock_step (w := 569800569) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 864 15 = 8606063490 :=
    oddScaledBlock_step (w := 569151963) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 864 16 = 9174568322 :=
    oddScaledBlock_step (w := 568504832) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 864 17 = 9742427492 :=
    oddScaledBlock_step (w := 567859170) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 864 18 = 10309642466 :=
    oddScaledBlock_step (w := 567214974) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 864 19 = 10876214703 :=
    oddScaledBlock_step (w := 566572237) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 864 20 = 11442145659 :=
    oddScaledBlock_step (w := 565930956) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 864 21 = 12007436783 :=
    oddScaledBlock_step (w := 565291124) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 864 22 = 12572089521 :=
    oddScaledBlock_step (w := 564652738) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 864 23 = 13136105313 :=
    oddScaledBlock_step (w := 564015792) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 864 24 = 13699485594 :=
    oddScaledBlock_step (w := 563380281) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 864 25 = 14262231795 :=
    oddScaledBlock_step (w := 562746201) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 864 26 = 14824345341 :=
    oddScaledBlock_step (w := 562113546) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 864 27 = 15385827654 :=
    oddScaledBlock_step (w := 561482313) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 864 28 = 15946680149 :=
    oddScaledBlock_step (w := 560852495) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 864 29 = 16506904238 :=
    oddScaledBlock_step (w := 560224089) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 864 30 = 17066501328 :=
    oddScaledBlock_step (w := 559597090) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 864 31 = 17625472820 :=
    oddScaledBlock_step (w := 558971492) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 864 32 = 18183820112 :=
    oddScaledBlock_step (w := 558347292) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 864 33 = 18741544596 :=
    oddScaledBlock_step (w := 557724484) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 864 34 = 19298647660 :=
    oddScaledBlock_step (w := 557103064) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 864 35 = 19855130687 :=
    oddScaledBlock_step (w := 556483027) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 864 36 = 20410995056 :=
    oddScaledBlock_step (w := 555864369) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 864 37 = 20966242140 :=
    oddScaledBlock_step (w := 555247084) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 864 38 = 21520873310 :=
    oddScaledBlock_step (w := 554631170) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 864 39 = 22074889930 :=
    oddScaledBlock_step (w := 554016620) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 864 40 = 22628293361 :=
    oddScaledBlock_step (w := 553403431) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 864 41 = 23181084958 :=
    oddScaledBlock_step (w := 552791597) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 864 42 = 23733266073 :=
    oddScaledBlock_step (w := 552181115) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 864 43 = 24284838053 :=
    oddScaledBlock_step (w := 551571980) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 864 44 = 24835802240 :=
    oddScaledBlock_step (w := 550964187) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 864 45 = 25386159972 :=
    oddScaledBlock_step (w := 550357732) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 864 46 = 25935912583 :=
    oddScaledBlock_step (w := 549752611) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 864 47 = 26485061402 :=
    oddScaledBlock_step (w := 549148819) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 864 48 = 27033607754 :=
    oddScaledBlock_step (w := 548546352) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 864 49 = 27581552959 :=
    oddScaledBlock_step (w := 547945205) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 864 50 = 28128898333 :=
    oddScaledBlock_step (w := 547345374) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 864 51 = 28675645189 :=
    oddScaledBlock_step (w := 546746856) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 864 52 = 29221794834 :=
    oddScaledBlock_step (w := 546149645) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 864 53 = 29767348571 :=
    oddScaledBlock_step (w := 545553737) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 864 54 = 30312307699 :=
    oddScaledBlock_step (w := 544959128) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 864 55 = 30856673512 :=
    oddScaledBlock_step (w := 544365813) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 864 56 = 31400447302 :=
    oddScaledBlock_step (w := 543773790) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 864 57 = 31943630354 :=
    oddScaledBlock_step (w := 543183052) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 864 58 = 32486223951 :=
    oddScaledBlock_step (w := 542593597) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 864 59 = 33028229371 :=
    oddScaledBlock_step (w := 542005420) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 864 60 = 33569647887 :=
    oddScaledBlock_step (w := 541418516) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 864 61 = 34110480769 :=
    oddScaledBlock_step (w := 540832882) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 864 62 = 34650729283 :=
    oddScaledBlock_step (w := 540248514) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 864 63 = 35190394690 :=
    oddScaledBlock_step (w := 539665407) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 864 64 = 35729478247 :=
    oddScaledBlock_step (w := 539083557) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 864 65 = 36267981208 :=
    oddScaledBlock_step (w := 538502961) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 864 66 = 36805904822 :=
    oddScaledBlock_step (w := 537923614) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 864 67 = 37343250335 :=
    oddScaledBlock_step (w := 537345513) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 864 68 = 37880018987 :=
    oddScaledBlock_step (w := 536768652) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 864 69 = 38416212016 :=
    oddScaledBlock_step (w := 536193029) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 864 70 = 38951830655 :=
    oddScaledBlock_step (w := 535618639) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 864 71 = 39486876133 :=
    oddScaledBlock_step (w := 535045478) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 864 72 = 40021349676 :=
    oddScaledBlock_step (w := 534473543) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 864 73 = 40555252505 :=
    oddScaledBlock_step (w := 533902829) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 864 74 = 41088585838 :=
    oddScaledBlock_step (w := 533333333) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 864 75 = 41621350888 :=
    oddScaledBlock_step (w := 532765050) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 864 76 = 42153548865 :=
    oddScaledBlock_step (w := 532197977) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 864 77 = 42685180975 :=
    oddScaledBlock_step (w := 531632110) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 864 78 = 43216248420 :=
    oddScaledBlock_step (w := 531067445) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 864 79 = 43746752398 :=
    oddScaledBlock_step (w := 530503978) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 864 80 = 44276694104 :=
    oddScaledBlock_step (w := 529941706) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 864 81 = 44806074728 :=
    oddScaledBlock_step (w := 529380624) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 864 82 = 45334895457 :=
    oddScaledBlock_step (w := 528820729) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 864 83 = 45863157474 :=
    oddScaledBlock_step (w := 528262017) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 864 84 = 46390861959 :=
    oddScaledBlock_step (w := 527704485) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 864 85 = 46918010087 :=
    oddScaledBlock_step (w := 527148128) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 864 86 = 47444603030 :=
    oddScaledBlock_step (w := 526592943) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 864 87 = 47970641956 :=
    oddScaledBlock_step (w := 526038926) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 864 88 = 48496128030 :=
    oddScaledBlock_step (w := 525486074) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 864 89 = 49021062413 :=
    oddScaledBlock_step (w := 524934383) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 864 90 = 49545446261 :=
    oddScaledBlock_step (w := 524383848) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 864 91 = 50069280729 :=
    oddScaledBlock_step (w := 523834468) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 864 92 = 50592566966 :=
    oddScaledBlock_step (w := 523286237) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 864 93 = 51115306119 :=
    oddScaledBlock_step (w := 522739153) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 864 94 = 51637499330 :=
    oddScaledBlock_step (w := 522193211) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 864 95 = 52159147738 :=
    oddScaledBlock_step (w := 521648408) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 864 96 = 52680252480 :=
    oddScaledBlock_step (w := 521104742) b95 (by norm_num)
  exact b96

theorem block_960_1056 :
    oddScaledBlock 1000000000000 960 96 = 47655085931 := by
  have b0 : oddScaledBlock 1000000000000 960 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 960 1 = 520562207 :=
    oddScaledBlock_step (w := 520562207) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 960 2 = 1040583007 :=
    oddScaledBlock_step (w := 520020800) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 960 3 = 1560063526 :=
    oddScaledBlock_step (w := 519480519) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 960 4 = 2079004885 :=
    oddScaledBlock_step (w := 518941359) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 960 5 = 2597408202 :=
    oddScaledBlock_step (w := 518403317) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 960 6 = 3115274592 :=
    oddScaledBlock_step (w := 517866390) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 960 7 = 3632605166 :=
    oddScaledBlock_step (w := 517330574) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 960 8 = 4149401031 :=
    oddScaledBlock_step (w := 516795865) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 960 9 = 4665663292 :=
    oddScaledBlock_step (w := 516262261) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 960 10 = 5181393049 :=
    oddScaledBlock_step (w := 515729757) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 960 11 = 5696591400 :=
    oddScaledBlock_step (w := 515198351) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 960 12 = 6211259439 :=
    oddScaledBlock_step (w := 514668039) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 960 13 = 6725398256 :=
    oddScaledBlock_step (w := 514138817) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 960 14 = 7239008939 :=
    oddScaledBlock_step (w := 513610683) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 960 15 = 7752092571 :=
    oddScaledBlock_step (w := 513083632) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 960 16 = 8264650233 :=
    oddScaledBlock_step (w := 512557662) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 960 17 = 8776683003 :=
    oddScaledBlock_step (w := 512032770) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 960 18 = 9288191954 :=
    oddScaledBlock_step (w := 511508951) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 960 19 = 9799178157 :=
    oddScaledBlock_step (w := 510986203) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 960 20 = 10309642679 :=
    oddScaledBlock_step (w := 510464522) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 960 21 = 10819586585 :=
    oddScaledBlock_step (w := 509943906) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 960 22 = 11329010935 :=
    oddScaledBlock_step (w := 509424350) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 960 23 = 11837916787 :=
    oddScaledBlock_step (w := 508905852) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 960 24 = 12346305195 :=
    oddScaledBlock_step (w := 508388408) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 960 25 = 12854177211 :=
    oddScaledBlock_step (w := 507872016) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 960 26 = 13361533882 :=
    oddScaledBlock_step (w := 507356671) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 960 27 = 13868376254 :=
    oddScaledBlock_step (w := 506842372) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 960 28 = 14374705367 :=
    oddScaledBlock_step (w := 506329113) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 960 29 = 14880522261 :=
    oddScaledBlock_step (w := 505816894) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 960 30 = 15385827970 :=
    oddScaledBlock_step (w := 505305709) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 960 31 = 15890623527 :=
    oddScaledBlock_step (w := 504795557) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 960 32 = 16394909961 :=
    oddScaledBlock_step (w := 504286434) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 960 33 = 16898688298 :=
    oddScaledBlock_step (w := 503778337) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 960 34 = 17401959561 :=
    oddScaledBlock_step (w := 503271263) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 960 35 = 17904724769 :=
    oddScaledBlock_step (w := 502765208) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 960 36 = 18406984939 :=
    oddScaledBlock_step (w := 502260170) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 960 37 = 18908741085 :=
    oddScaledBlock_step (w := 501756146) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 960 38 = 19409994217 :=
    oddScaledBlock_step (w := 501253132) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 960 39 = 19910745343 :=
    oddScaledBlock_step (w := 500751126) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 960 40 = 20410995468 :=
    oddScaledBlock_step (w := 500250125) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 960 41 = 20910745592 :=
    oddScaledBlock_step (w := 499750124) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 960 42 = 21409996715 :=
    oddScaledBlock_step (w := 499251123) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 960 43 = 21908749832 :=
    oddScaledBlock_step (w := 498753117) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 960 44 = 22407005935 :=
    oddScaledBlock_step (w := 498256103) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 960 45 = 22904766014 :=
    oddScaledBlock_step (w := 497760079) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 960 46 = 23402031056 :=
    oddScaledBlock_step (w := 497265042) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 960 47 = 23898802044 :=
    oddScaledBlock_step (w := 496770988) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 960 48 = 24395079959 :=
    oddScaledBlock_step (w := 496277915) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 960 49 = 24890865779 :=
    oddScaledBlock_step (w := 495785820) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 960 50 = 25386160479 :=
    oddScaledBlock_step (w := 495294700) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 960 51 = 25880965031 :=
    oddScaledBlock_step (w := 494804552) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 960 52 = 26375280404 :=
    oddScaledBlock_step (w := 494315373) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 960 53 = 26869107564 :=
    oddScaledBlock_step (w := 493827160) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 960 54 = 27362447475 :=
    oddScaledBlock_step (w := 493339911) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 960 55 = 27855301097 :=
    oddScaledBlock_step (w := 492853622) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 960 56 = 28347669388 :=
    oddScaledBlock_step (w := 492368291) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 960 57 = 28839553303 :=
    oddScaledBlock_step (w := 491883915) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 960 58 = 29330953794 :=
    oddScaledBlock_step (w := 491400491) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 960 59 = 29821871810 :=
    oddScaledBlock_step (w := 490918016) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 960 60 = 30312308298 :=
    oddScaledBlock_step (w := 490436488) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 960 61 = 30802264201 :=
    oddScaledBlock_step (w := 489955903) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 960 62 = 31291740461 :=
    oddScaledBlock_step (w := 489476260) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 960 63 = 31780738016 :=
    oddScaledBlock_step (w := 488997555) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 960 64 = 32269257801 :=
    oddScaledBlock_step (w := 488519785) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 960 65 = 32757300748 :=
    oddScaledBlock_step (w := 488042947) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 960 66 = 33244867788 :=
    oddScaledBlock_step (w := 487567040) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 960 67 = 33731959848 :=
    oddScaledBlock_step (w := 487092060) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 960 68 = 34218577852 :=
    oddScaledBlock_step (w := 486618004) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 960 69 = 34704722723 :=
    oddScaledBlock_step (w := 486144871) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 960 70 = 35190395379 :=
    oddScaledBlock_step (w := 485672656) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 960 71 = 35675596737 :=
    oddScaledBlock_step (w := 485201358) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 960 72 = 36160327711 :=
    oddScaledBlock_step (w := 484730974) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 960 73 = 36644589212 :=
    oddScaledBlock_step (w := 484261501) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 960 74 = 37128382148 :=
    oddScaledBlock_step (w := 483792936) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 960 75 = 37611707425 :=
    oddScaledBlock_step (w := 483325277) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 960 76 = 38094565947 :=
    oddScaledBlock_step (w := 482858522) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 960 77 = 38576958614 :=
    oddScaledBlock_step (w := 482392667) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 960 78 = 39058886324 :=
    oddScaledBlock_step (w := 481927710) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 960 79 = 39540349973 :=
    oddScaledBlock_step (w := 481463649) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 960 80 = 40021350454 :=
    oddScaledBlock_step (w := 481000481) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 960 81 = 40501888656 :=
    oddScaledBlock_step (w := 480538202) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 960 82 = 40981965468 :=
    oddScaledBlock_step (w := 480076812) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 960 83 = 41461581774 :=
    oddScaledBlock_step (w := 479616306) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 960 84 = 41940738458 :=
    oddScaledBlock_step (w := 479156684) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 960 85 = 42419436399 :=
    oddScaledBlock_step (w := 478697941) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 960 86 = 42897676475 :=
    oddScaledBlock_step (w := 478240076) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 960 87 = 43375459561 :=
    oddScaledBlock_step (w := 477783086) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 960 88 = 43852786529 :=
    oddScaledBlock_step (w := 477326968) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 960 89 = 44329658250 :=
    oddScaledBlock_step (w := 476871721) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 960 90 = 44806075591 :=
    oddScaledBlock_step (w := 476417341) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 960 91 = 45282039417 :=
    oddScaledBlock_step (w := 475963826) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 960 92 = 45757550591 :=
    oddScaledBlock_step (w := 475511174) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 960 93 = 46232609973 :=
    oddScaledBlock_step (w := 475059382) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 960 94 = 46707218421 :=
    oddScaledBlock_step (w := 474608448) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 960 95 = 47181376789 :=
    oddScaledBlock_step (w := 474158368) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 960 96 = 47655085931 :=
    oddScaledBlock_step (w := 473709142) b95 (by norm_num)
  exact b96

theorem block_1056_1152 :
    oddScaledBlock 1000000000000 1056 96 = 43505685460 := by
  have b0 : oddScaledBlock 1000000000000 1056 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1056 1 = 473260766 :=
    oddScaledBlock_step (w := 473260766) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1056 2 = 946074004 :=
    oddScaledBlock_step (w := 472813238) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1056 3 = 1418440560 :=
    oddScaledBlock_step (w := 472366556) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1056 4 = 1890361277 :=
    oddScaledBlock_step (w := 471920717) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1056 5 = 2361836996 :=
    oddScaledBlock_step (w := 471475719) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1056 6 = 2832868555 :=
    oddScaledBlock_step (w := 471031559) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1056 7 = 3303456790 :=
    oddScaledBlock_step (w := 470588235) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1056 8 = 3773602535 :=
    oddScaledBlock_step (w := 470145745) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1056 9 = 4243306621 :=
    oddScaledBlock_step (w := 469704086) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1056 10 = 4712569877 :=
    oddScaledBlock_step (w := 469263256) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1056 11 = 5181393130 :=
    oddScaledBlock_step (w := 468823253) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1056 12 = 5649777204 :=
    oddScaledBlock_step (w := 468384074) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1056 13 = 6117722922 :=
    oddScaledBlock_step (w := 467945718) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1056 14 = 6585231103 :=
    oddScaledBlock_step (w := 467508181) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1056 15 = 7052302564 :=
    oddScaledBlock_step (w := 467071461) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1056 16 = 7518938121 :=
    oddScaledBlock_step (w := 466635557) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1056 17 = 7985138587 :=
    oddScaledBlock_step (w := 466200466) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1056 18 = 8450904772 :=
    oddScaledBlock_step (w := 465766185) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1056 19 = 8916237484 :=
    oddScaledBlock_step (w := 465332712) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1056 20 = 9381137530 :=
    oddScaledBlock_step (w := 464900046) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1056 21 = 9845605713 :=
    oddScaledBlock_step (w := 464468183) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1056 22 = 10309642835 :=
    oddScaledBlock_step (w := 464037122) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1056 23 = 10773249696 :=
    oddScaledBlock_step (w := 463606861) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1056 24 = 11236427092 :=
    oddScaledBlock_step (w := 463177396) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1056 25 = 11699175819 :=
    oddScaledBlock_step (w := 462748727) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1056 26 = 12161496669 :=
    oddScaledBlock_step (w := 462320850) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1056 27 = 12623390433 :=
    oddScaledBlock_step (w := 461893764) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1056 28 = 13084857899 :=
    oddScaledBlock_step (w := 461467466) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1056 29 = 13545899853 :=
    oddScaledBlock_step (w := 461041954) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1056 30 = 14006517080 :=
    oddScaledBlock_step (w := 460617227) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1056 31 = 14466710361 :=
    oddScaledBlock_step (w := 460193281) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1056 32 = 14926480475 :=
    oddScaledBlock_step (w := 459770114) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1056 33 = 15385828201 :=
    oddScaledBlock_step (w := 459347726) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1056 34 = 15844754313 :=
    oddScaledBlock_step (w := 458926112) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1056 35 = 16303259585 :=
    oddScaledBlock_step (w := 458505272) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1056 36 = 16761344788 :=
    oddScaledBlock_step (w := 458085203) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1056 37 = 17219010691 :=
    oddScaledBlock_step (w := 457665903) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1056 38 = 17676258061 :=
    oddScaledBlock_step (w := 457247370) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1056 39 = 18133087663 :=
    oddScaledBlock_step (w := 456829602) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1056 40 = 18589500259 :=
    oddScaledBlock_step (w := 456412596) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1056 41 = 19045496611 :=
    oddScaledBlock_step (w := 455996352) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1056 42 = 19501077476 :=
    oddScaledBlock_step (w := 455580865) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1056 43 = 19956243611 :=
    oddScaledBlock_step (w := 455166135) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1056 44 = 20410995771 :=
    oddScaledBlock_step (w := 454752160) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1056 45 = 20865334707 :=
    oddScaledBlock_step (w := 454338936) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1056 46 = 21319261170 :=
    oddScaledBlock_step (w := 453926463) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1056 47 = 21772775909 :=
    oddScaledBlock_step (w := 453514739) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1056 48 = 22225879669 :=
    oddScaledBlock_step (w := 453103760) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1056 49 = 22678573195 :=
    oddScaledBlock_step (w := 452693526) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1056 50 = 23130857229 :=
    oddScaledBlock_step (w := 452284034) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1056 51 = 23582732511 :=
    oddScaledBlock_step (w := 451875282) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1056 52 = 24034199779 :=
    oddScaledBlock_step (w := 451467268) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1056 53 = 24485259769 :=
    oddScaledBlock_step (w := 451059990) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1056 54 = 24935913216 :=
    oddScaledBlock_step (w := 450653447) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1056 55 = 25386160852 :=
    oddScaledBlock_step (w := 450247636) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1056 56 = 25836003407 :=
    oddScaledBlock_step (w := 449842555) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1056 57 = 26285441609 :=
    oddScaledBlock_step (w := 449438202) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1056 58 = 26734476184 :=
    oddScaledBlock_step (w := 449034575) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1056 59 = 27183107857 :=
    oddScaledBlock_step (w := 448631673) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1056 60 = 27631337350 :=
    oddScaledBlock_step (w := 448229493) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1056 61 = 28079165384 :=
    oddScaledBlock_step (w := 447828034) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1056 62 = 28526592677 :=
    oddScaledBlock_step (w := 447427293) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1056 63 = 28973619945 :=
    oddScaledBlock_step (w := 447027268) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1056 64 = 29420247903 :=
    oddScaledBlock_step (w := 446627958) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1056 65 = 29866477264 :=
    oddScaledBlock_step (w := 446229361) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1056 66 = 30312308739 :=
    oddScaledBlock_step (w := 445831475) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1056 67 = 30757743037 :=
    oddScaledBlock_step (w := 445434298) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1056 68 = 31202780865 :=
    oddScaledBlock_step (w := 445037828) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1056 69 = 31647422928 :=
    oddScaledBlock_step (w := 444642063) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1056 70 = 32091669929 :=
    oddScaledBlock_step (w := 444247001) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1056 71 = 32535522569 :=
    oddScaledBlock_step (w := 443852640) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1056 72 = 32978981549 :=
    oddScaledBlock_step (w := 443458980) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1056 73 = 33422047565 :=
    oddScaledBlock_step (w := 443066016) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1056 74 = 33864721314 :=
    oddScaledBlock_step (w := 442673749) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1056 75 = 34307003490 :=
    oddScaledBlock_step (w := 442282176) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1056 76 = 34748894784 :=
    oddScaledBlock_step (w := 441891294) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1056 77 = 35190395887 :=
    oddScaledBlock_step (w := 441501103) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1056 78 = 35631507488 :=
    oddScaledBlock_step (w := 441111601) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1056 79 = 36072230273 :=
    oddScaledBlock_step (w := 440722785) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1056 80 = 36512564927 :=
    oddScaledBlock_step (w := 440334654) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1056 81 = 36952512133 :=
    oddScaledBlock_step (w := 439947206) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1056 82 = 37392072572 :=
    oddScaledBlock_step (w := 439560439) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1056 83 = 37831246924 :=
    oddScaledBlock_step (w := 439174352) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1056 84 = 38270035866 :=
    oddScaledBlock_step (w := 438788942) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1056 85 = 38708440074 :=
    oddScaledBlock_step (w := 438404208) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1056 86 = 39146460222 :=
    oddScaledBlock_step (w := 438020148) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1056 87 = 39584096983 :=
    oddScaledBlock_step (w := 437636761) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1056 88 = 40021351027 :=
    oddScaledBlock_step (w := 437254044) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1056 89 = 40458223023 :=
    oddScaledBlock_step (w := 436871996) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1056 90 = 40894713638 :=
    oddScaledBlock_step (w := 436490615) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1056 91 = 41330823537 :=
    oddScaledBlock_step (w := 436109899) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1056 92 = 41766553384 :=
    oddScaledBlock_step (w := 435729847) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1056 93 = 42201903841 :=
    oddScaledBlock_step (w := 435350457) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1056 94 = 42636875567 :=
    oddScaledBlock_step (w := 434971726) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1056 95 = 43071469221 :=
    oddScaledBlock_step (w := 434593654) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1056 96 = 43505685460 :=
    oddScaledBlock_step (w := 434216239) b95 (by norm_num)
  exact b96

theorem block_1152_1248 :
    oddScaledBlock 1000000000000 1152 96 = 40021351468 := by
  have b0 : oddScaledBlock 1000000000000 1152 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1152 1 = 433839479 :=
    oddScaledBlock_step (w := 433839479) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1152 2 = 867302851 :=
    oddScaledBlock_step (w := 433463372) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1152 3 = 1300390767 :=
    oddScaledBlock_step (w := 433087916) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1152 4 = 1733103878 :=
    oddScaledBlock_step (w := 432713111) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1152 5 = 2165442831 :=
    oddScaledBlock_step (w := 432338953) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1152 6 = 2597408273 :=
    oddScaledBlock_step (w := 431965442) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1152 7 = 3029000849 :=
    oddScaledBlock_step (w := 431592576) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1152 8 = 3460221202 :=
    oddScaledBlock_step (w := 431220353) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1152 9 = 3891069974 :=
    oddScaledBlock_step (w := 430848772) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1152 10 = 4321547804 :=
    oddScaledBlock_step (w := 430477830) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1152 11 = 4751655330 :=
    oddScaledBlock_step (w := 430107526) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1152 12 = 5181393189 :=
    oddScaledBlock_step (w := 429737859) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1152 13 = 5610762016 :=
    oddScaledBlock_step (w := 429368827) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1152 14 = 6039762445 :=
    oddScaledBlock_step (w := 429000429) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1152 15 = 6468395106 :=
    oddScaledBlock_step (w := 428632661) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1152 16 = 6896660630 :=
    oddScaledBlock_step (w := 428265524) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1152 17 = 7324559645 :=
    oddScaledBlock_step (w := 427899015) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1152 18 = 7752092778 :=
    oddScaledBlock_step (w := 427533133) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1152 19 = 8179260654 :=
    oddScaledBlock_step (w := 427167876) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1152 20 = 8606063897 :=
    oddScaledBlock_step (w := 426803243) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1152 21 = 9032503129 :=
    oddScaledBlock_step (w := 426439232) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1152 22 = 9458578970 :=
    oddScaledBlock_step (w := 426075841) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1152 23 = 9884292039 :=
    oddScaledBlock_step (w := 425713069) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1152 24 = 10309642953 :=
    oddScaledBlock_step (w := 425350914) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1152 25 = 10734632328 :=
    oddScaledBlock_step (w := 424989375) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1152 26 = 11159260778 :=
    oddScaledBlock_step (w := 424628450) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1152 27 = 11583528915 :=
    oddScaledBlock_step (w := 424268137) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1152 28 = 12007437350 :=
    oddScaledBlock_step (w := 423908435) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1152 29 = 12430986693 :=
    oddScaledBlock_step (w := 423549343) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1152 30 = 12854177552 :=
    oddScaledBlock_step (w := 423190859) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1152 31 = 13277010532 :=
    oddScaledBlock_step (w := 422832980) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1152 32 = 13699486239 :=
    oddScaledBlock_step (w := 422475707) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1152 33 = 14121605276 :=
    oddScaledBlock_step (w := 422119037) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1152 34 = 14543368245 :=
    oddScaledBlock_step (w := 421762969) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1152 35 = 14964775746 :=
    oddScaledBlock_step (w := 421407501) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1152 36 = 15385828377 :=
    oddScaledBlock_step (w := 421052631) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1152 37 = 15806526736 :=
    oddScaledBlock_step (w := 420698359) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1152 38 = 16226871418 :=
    oddScaledBlock_step (w := 420344682) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1152 39 = 16646863018 :=
    oddScaledBlock_step (w := 419991600) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1152 40 = 17066502128 :=
    oddScaledBlock_step (w := 419639110) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1152 41 = 17485789339 :=
    oddScaledBlock_step (w := 419287211) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1152 42 = 17904725241 :=
    oddScaledBlock_step (w := 418935902) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1152 43 = 18323310423 :=
    oddScaledBlock_step (w := 418585182) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1152 44 = 18741545471 :=
    oddScaledBlock_step (w := 418235048) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1152 45 = 19159430970 :=
    oddScaledBlock_step (w := 417885499) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1152 46 = 19576967504 :=
    oddScaledBlock_step (w := 417536534) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1152 47 = 19994155655 :=
    oddScaledBlock_step (w := 417188151) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1152 48 = 20410996005 :=
    oddScaledBlock_step (w := 416840350) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1152 49 = 20827489132 :=
    oddScaledBlock_step (w := 416493127) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1152 50 = 21243635615 :=
    oddScaledBlock_step (w := 416146483) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1152 51 = 21659436030 :=
    oddScaledBlock_step (w := 415800415) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1152 52 = 22074890953 :=
    oddScaledBlock_step (w := 415454923) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1152 53 = 22490000957 :=
    oddScaledBlock_step (w := 415110004) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1152 54 = 22904766614 :=
    oddScaledBlock_step (w := 414765657) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1152 55 = 23319188495 :=
    oddScaledBlock_step (w := 414421881) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1152 56 = 23733267169 :=
    oddScaledBlock_step (w := 414078674) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1152 57 = 24147003205 :=
    oddScaledBlock_step (w := 413736036) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1152 58 = 24560397169 :=
    oddScaledBlock_step (w := 413393964) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1152 59 = 24973449626 :=
    oddScaledBlock_step (w := 413052457) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1152 60 = 25386161140 :=
    oddScaledBlock_step (w := 412711514) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1152 61 = 25798532274 :=
    oddScaledBlock_step (w := 412371134) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1152 62 = 26210563588 :=
    oddScaledBlock_step (w := 412031314) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1152 63 = 26622255642 :=
    oddScaledBlock_step (w := 411692054) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1152 64 = 27033608994 :=
    oddScaledBlock_step (w := 411353352) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1152 65 = 27444624201 :=
    oddScaledBlock_step (w := 411015207) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1152 66 = 27855301819 :=
    oddScaledBlock_step (w := 410677618) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1152 67 = 28265642401 :=
    oddScaledBlock_step (w := 410340582) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1152 68 = 28675646501 :=
    oddScaledBlock_step (w := 410004100) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1152 69 = 29085314669 :=
    oddScaledBlock_step (w := 409668168) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1152 70 = 29494647456 :=
    oddScaledBlock_step (w := 409332787) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1152 71 = 29903645411 :=
    oddScaledBlock_step (w := 408997955) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1152 72 = 30312309080 :=
    oddScaledBlock_step (w := 408663669) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1152 73 = 30720639010 :=
    oddScaledBlock_step (w := 408329930) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1152 74 = 31128635746 :=
    oddScaledBlock_step (w := 407996736) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1152 75 = 31536299830 :=
    oddScaledBlock_step (w := 407664084) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1152 76 = 31943631805 :=
    oddScaledBlock_step (w := 407331975) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1152 77 = 32350632212 :=
    oddScaledBlock_step (w := 407000407) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1152 78 = 32757301589 :=
    oddScaledBlock_step (w := 406669377) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1152 79 = 33163640475 :=
    oddScaledBlock_step (w := 406338886) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1152 80 = 33569649407 :=
    oddScaledBlock_step (w := 406008932) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1152 81 = 33975328920 :=
    oddScaledBlock_step (w := 405679513) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1152 82 = 34380679548 :=
    oddScaledBlock_step (w := 405350628) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1152 83 = 34785701824 :=
    oddScaledBlock_step (w := 405022276) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1152 84 = 35190396279 :=
    oddScaledBlock_step (w := 404694455) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1152 85 = 35594763444 :=
    oddScaledBlock_step (w := 404367165) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1152 86 = 35998803848 :=
    oddScaledBlock_step (w := 404040404) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1152 87 = 36402518018 :=
    oddScaledBlock_step (w := 403714170) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1152 88 = 36805906481 :=
    oddScaledBlock_step (w := 403388463) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1152 89 = 37208969761 :=
    oddScaledBlock_step (w := 403063280) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1152 90 = 37611708383 :=
    oddScaledBlock_step (w := 402738622) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1152 91 = 38014122869 :=
    oddScaledBlock_step (w := 402414486) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1152 92 = 38416213741 :=
    oddScaledBlock_step (w := 402090872) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1152 93 = 38817981519 :=
    oddScaledBlock_step (w := 401767778) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1152 94 = 39219426721 :=
    oddScaledBlock_step (w := 401445202) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1152 95 = 39620549865 :=
    oddScaledBlock_step (w := 401123144) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1152 96 = 40021351468 :=
    oddScaledBlock_step (w := 400801603) b95 (by norm_num)
  exact b96

theorem block_1248_1344 :
    oddScaledBlock 1000000000000 1248 96 = 37053984187 := by
  have b0 : oddScaledBlock 1000000000000 1248 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1248 1 = 400480576 :=
    oddScaledBlock_step (w := 400480576) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1248 2 = 800640640 :=
    oddScaledBlock_step (w := 400160064) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1248 3 = 1200480703 :=
    oddScaledBlock_step (w := 399840063) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1248 4 = 1600001278 :=
    oddScaledBlock_step (w := 399520575) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1248 5 = 1999202874 :=
    oddScaledBlock_step (w := 399201596) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1248 6 = 2398086001 :=
    oddScaledBlock_step (w := 398883127) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1248 7 = 2796651166 :=
    oddScaledBlock_step (w := 398565165) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1248 8 = 3194898876 :=
    oddScaledBlock_step (w := 398247710) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1248 9 = 3592829636 :=
    oddScaledBlock_step (w := 397930760) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1248 10 = 3990443950 :=
    oddScaledBlock_step (w := 397614314) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1248 11 = 4387742321 :=
    oddScaledBlock_step (w := 397298371) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1248 12 = 4784725250 :=
    oddScaledBlock_step (w := 396982929) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1248 13 = 5181393238 :=
    oddScaledBlock_step (w := 396667988) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1248 14 = 5577746785 :=
    oddScaledBlock_step (w := 396353547) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1248 15 = 5973786388 :=
    oddScaledBlock_step (w := 396039603) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1248 16 = 6369512545 :=
    oddScaledBlock_step (w := 395726157) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1248 17 = 6764925751 :=
    oddScaledBlock_step (w := 395413206) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1248 18 = 7160026501 :=
    oddScaledBlock_step (w := 395100750) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1248 19 = 7554815288 :=
    oddScaledBlock_step (w := 394788787) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1248 20 = 7949292605 :=
    oddScaledBlock_step (w := 394477317) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1248 21 = 8343458943 :=
    oddScaledBlock_step (w := 394166338) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1248 22 = 8737314791 :=
    oddScaledBlock_step (w := 393855848) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1248 23 = 9130860639 :=
    oddScaledBlock_step (w := 393545848) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1248 24 = 9524096974 :=
    oddScaledBlock_step (w := 393236335) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1248 25 = 9917024282 :=
    oddScaledBlock_step (w := 392927308) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1248 26 = 10309643049 :=
    oddScaledBlock_step (w := 392618767) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1248 27 = 10701953759 :=
    oddScaledBlock_step (w := 392310710) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1248 28 = 11093956895 :=
    oddScaledBlock_step (w := 392003136) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1248 29 = 11485652938 :=
    oddScaledBlock_step (w := 391696043) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1248 30 = 11877042370 :=
    oddScaledBlock_step (w := 391389432) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1248 31 = 12268125670 :=
    oddScaledBlock_step (w := 391083300) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1248 32 = 12658903317 :=
    oddScaledBlock_step (w := 390777647) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1248 33 = 13049375788 :=
    oddScaledBlock_step (w := 390472471) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1248 34 = 13439543560 :=
    oddScaledBlock_step (w := 390167772) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1248 35 = 13829407107 :=
    oddScaledBlock_step (w := 389863547) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1248 36 = 14218966904 :=
    oddScaledBlock_step (w := 389559797) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1248 37 = 14608223424 :=
    oddScaledBlock_step (w := 389256520) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1248 38 = 14997177138 :=
    oddScaledBlock_step (w := 388953714) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1248 39 = 15385828517 :=
    oddScaledBlock_step (w := 388651379) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1248 40 = 15774178031 :=
    oddScaledBlock_step (w := 388349514) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1248 41 = 16162226148 :=
    oddScaledBlock_step (w := 388048117) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1248 42 = 16549973336 :=
    oddScaledBlock_step (w := 387747188) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1248 43 = 16937420062 :=
    oddScaledBlock_step (w := 387446726) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1248 44 = 17324566790 :=
    oddScaledBlock_step (w := 387146728) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1248 45 = 17711413985 :=
    oddScaledBlock_step (w := 386847195) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1248 46 = 18097962110 :=
    oddScaledBlock_step (w := 386548125) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1248 47 = 18484211627 :=
    oddScaledBlock_step (w := 386249517) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1248 48 = 18870162997 :=
    oddScaledBlock_step (w := 385951370) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1248 49 = 19255816679 :=
    oddScaledBlock_step (w := 385653682) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1248 50 = 19641173133 :=
    oddScaledBlock_step (w := 385356454) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1248 51 = 20026232817 :=
    oddScaledBlock_step (w := 385059684) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1248 52 = 20410996187 :=
    oddScaledBlock_step (w := 384763370) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1248 53 = 20795463699 :=
    oddScaledBlock_step (w := 384467512) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1248 54 = 21179635808 :=
    oddScaledBlock_step (w := 384172109) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1248 55 = 21563512967 :=
    oddScaledBlock_step (w := 383877159) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1248 56 = 21947095629 :=
    oddScaledBlock_step (w := 383582662) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1248 57 = 22330384245 :=
    oddScaledBlock_step (w := 383288616) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1248 58 = 22713379266 :=
    oddScaledBlock_step (w := 382995021) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1248 59 = 23096081141 :=
    oddScaledBlock_step (w := 382701875) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1248 60 = 23478490318 :=
    oddScaledBlock_step (w := 382409177) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1248 61 = 23860607245 :=
    oddScaledBlock_step (w := 382116927) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1248 62 = 24242432369 :=
    oddScaledBlock_step (w := 381825124) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1248 63 = 24623966134 :=
    oddScaledBlock_step (w := 381533765) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1248 64 = 25005208985 :=
    oddScaledBlock_step (w := 381242851) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1248 65 = 25386161365 :=
    oddScaledBlock_step (w := 380952380) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1248 66 = 25766823717 :=
    oddScaledBlock_step (w := 380662352) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1248 67 = 26147196482 :=
    oddScaledBlock_step (w := 380372765) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1248 68 = 26527280100 :=
    oddScaledBlock_step (w := 380083618) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1248 69 = 26907075010 :=
    oddScaledBlock_step (w := 379794910) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1248 70 = 27286581651 :=
    oddScaledBlock_step (w := 379506641) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1248 71 = 27665800460 :=
    oddScaledBlock_step (w := 379218809) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1248 72 = 28044731873 :=
    oddScaledBlock_step (w := 378931413) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1248 73 = 28423376325 :=
    oddScaledBlock_step (w := 378644452) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1248 74 = 28801734251 :=
    oddScaledBlock_step (w := 378357926) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1248 75 = 29179806084 :=
    oddScaledBlock_step (w := 378071833) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1248 76 = 29557592257 :=
    oddScaledBlock_step (w := 377786173) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1248 77 = 29935093200 :=
    oddScaledBlock_step (w := 377500943) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1248 78 = 30312309344 :=
    oddScaledBlock_step (w := 377216144) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1248 79 = 30689241119 :=
    oddScaledBlock_step (w := 376931775) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1248 80 = 31065888953 :=
    oddScaledBlock_step (w := 376647834) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1248 81 = 31442253273 :=
    oddScaledBlock_step (w := 376364320) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1248 82 = 31818334506 :=
    oddScaledBlock_step (w := 376081233) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1248 83 = 32194133077 :=
    oddScaledBlock_step (w := 375798571) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1248 84 = 32569649411 :=
    oddScaledBlock_step (w := 375516334) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1248 85 = 32944883932 :=
    oddScaledBlock_step (w := 375234521) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1248 86 = 33319837062 :=
    oddScaledBlock_step (w := 374953130) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1248 87 = 33694509223 :=
    oddScaledBlock_step (w := 374672161) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1248 88 = 34068900836 :=
    oddScaledBlock_step (w := 374391613) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1248 89 = 34443012321 :=
    oddScaledBlock_step (w := 374111485) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1248 90 = 34816844096 :=
    oddScaledBlock_step (w := 373831775) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1248 91 = 35190396580 :=
    oddScaledBlock_step (w := 373552484) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1248 92 = 35563670189 :=
    oddScaledBlock_step (w := 373273609) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1248 93 = 35936665340 :=
    oddScaledBlock_step (w := 372995151) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1248 94 = 36309382447 :=
    oddScaledBlock_step (w := 372717107) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1248 95 = 36681821925 :=
    oddScaledBlock_step (w := 372439478) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1248 96 = 37053984187 :=
    oddScaledBlock_step (w := 372162262) b95 (by norm_num)
  exact b96

theorem block_1344_1440 :
    oddScaledBlock 1000000000000 1344 96 = 34496434208 := by
  have b0 : oddScaledBlock 1000000000000 1344 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1344 1 = 371885459 :=
    oddScaledBlock_step (w := 371885459) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1344 2 = 743494526 :=
    oddScaledBlock_step (w := 371609067) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1344 3 = 1114827611 :=
    oddScaledBlock_step (w := 371333085) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1344 4 = 1485885124 :=
    oddScaledBlock_step (w := 371057513) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1344 5 = 1856667474 :=
    oddScaledBlock_step (w := 370782350) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1344 6 = 2227175069 :=
    oddScaledBlock_step (w := 370507595) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1344 7 = 2597408315 :=
    oddScaledBlock_step (w := 370233246) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1344 8 = 2967367619 :=
    oddScaledBlock_step (w := 369959304) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1344 9 = 3337053386 :=
    oddScaledBlock_step (w := 369685767) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1344 10 = 3706466019 :=
    oddScaledBlock_step (w := 369412633) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1344 11 = 4075605923 :=
    oddScaledBlock_step (w := 369139904) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1344 12 = 4444473499 :=
    oddScaledBlock_step (w := 368867576) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1344 13 = 4813069149 :=
    oddScaledBlock_step (w := 368595650) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1344 14 = 5181393274 :=
    oddScaledBlock_step (w := 368324125) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1344 15 = 5549446273 :=
    oddScaledBlock_step (w := 368052999) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1344 16 = 5917228545 :=
    oddScaledBlock_step (w := 367782272) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1344 17 = 6284740489 :=
    oddScaledBlock_step (w := 367511944) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1344 18 = 6651982501 :=
    oddScaledBlock_step (w := 367242012) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1344 19 = 7018954978 :=
    oddScaledBlock_step (w := 366972477) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1344 20 = 7385658315 :=
    oddScaledBlock_step (w := 366703337) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1344 21 = 7752092906 :=
    oddScaledBlock_step (w := 366434591) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1344 22 = 8118259145 :=
    oddScaledBlock_step (w := 366166239) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1344 23 = 8484157425 :=
    oddScaledBlock_step (w := 365898280) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1344 24 = 8849788137 :=
    oddScaledBlock_step (w := 365630712) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1344 25 = 9215151673 :=
    oddScaledBlock_step (w := 365363536) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1344 26 = 9580248423 :=
    oddScaledBlock_step (w := 365096750) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1344 27 = 9945078776 :=
    oddScaledBlock_step (w := 364830353) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1344 28 = 10309643121 :=
    oddScaledBlock_step (w := 364564345) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1344 29 = 10673941845 :=
    oddScaledBlock_step (w := 364298724) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1344 30 = 11037975336 :=
    oddScaledBlock_step (w := 364033491) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1344 31 = 11401743979 :=
    oddScaledBlock_step (w := 363768643) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1344 32 = 11765248159 :=
    oddScaledBlock_step (w := 363504180) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1344 33 = 12128488260 :=
    oddScaledBlock_step (w := 363240101) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1344 34 = 12491464666 :=
    oddScaledBlock_step (w := 362976406) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1344 35 = 12854177759 :=
    oddScaledBlock_step (w := 362713093) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1344 36 = 13216627922 :=
    oddScaledBlock_step (w := 362450163) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1344 37 = 13578815535 :=
    oddScaledBlock_step (w := 362187613) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1344 38 = 13940740978 :=
    oddScaledBlock_step (w := 361925443) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1344 39 = 14302404630 :=
    oddScaledBlock_step (w := 361663652) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1344 40 = 14663806870 :=
    oddScaledBlock_step (w := 361402240) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1344 41 = 15024948076 :=
    oddScaledBlock_step (w := 361141206) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1344 42 = 15385828624 :=
    oddScaledBlock_step (w := 360880548) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1344 43 = 15746448890 :=
    oddScaledBlock_step (w := 360620266) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1344 44 = 16106809250 :=
    oddScaledBlock_step (w := 360360360) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1344 45 = 16466910078 :=
    oddScaledBlock_step (w := 360100828) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1344 46 = 16826751747 :=
    oddScaledBlock_step (w := 359841669) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1344 47 = 17186334630 :=
    oddScaledBlock_step (w := 359582883) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1344 48 = 17545659099 :=
    oddScaledBlock_step (w := 359324469) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1344 49 = 17904725526 :=
    oddScaledBlock_step (w := 359066427) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1344 50 = 18263534280 :=
    oddScaledBlock_step (w := 358808754) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1344 51 = 18622085732 :=
    oddScaledBlock_step (w := 358551452) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1344 52 = 18980380250 :=
    oddScaledBlock_step (w := 358294518) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1344 53 = 19338418202 :=
    oddScaledBlock_step (w := 358037952) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1344 54 = 19696199955 :=
    oddScaledBlock_step (w := 357781753) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1344 55 = 20053725875 :=
    oddScaledBlock_step (w := 357525920) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1344 56 = 20410996328 :=
    oddScaledBlock_step (w := 357270453) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1344 57 = 20768011679 :=
    oddScaledBlock_step (w := 357015351) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1344 58 = 21124772292 :=
    oddScaledBlock_step (w := 356760613) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1344 59 = 21481278530 :=
    oddScaledBlock_step (w := 356506238) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1344 60 = 21837530756 :=
    oddScaledBlock_step (w := 356252226) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1344 61 = 22193529332 :=
    oddScaledBlock_step (w := 355998576) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1344 62 = 22549274618 :=
    oddScaledBlock_step (w := 355745286) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1344 63 = 22904766974 :=
    oddScaledBlock_step (w := 355492356) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1344 64 = 23260006760 :=
    oddScaledBlock_step (w := 355239786) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1344 65 = 23614994335 :=
    oddScaledBlock_step (w := 354987575) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1344 66 = 23969730056 :=
    oddScaledBlock_step (w := 354735721) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1344 67 = 24324214281 :=
    oddScaledBlock_step (w := 354484225) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1344 68 = 24678447366 :=
    oddScaledBlock_step (w := 354233085) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1344 69 = 25032429666 :=
    oddScaledBlock_step (w := 353982300) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1344 70 = 25386161537 :=
    oddScaledBlock_step (w := 353731871) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1344 71 = 25739643332 :=
    oddScaledBlock_step (w := 353481795) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1344 72 = 26092875405 :=
    oddScaledBlock_step (w := 353232073) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1344 73 = 26445858108 :=
    oddScaledBlock_step (w := 352982703) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1344 74 = 26798591794 :=
    oddScaledBlock_step (w := 352733686) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1344 75 = 27151076813 :=
    oddScaledBlock_step (w := 352485019) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1344 76 = 27503313516 :=
    oddScaledBlock_step (w := 352236703) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1344 77 = 27855302252 :=
    oddScaledBlock_step (w := 351988736) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1344 78 = 28207043370 :=
    oddScaledBlock_step (w := 351741118) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1344 79 = 28558537218 :=
    oddScaledBlock_step (w := 351493848) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1344 80 = 28909784144 :=
    oddScaledBlock_step (w := 351246926) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1344 81 = 29260784495 :=
    oddScaledBlock_step (w := 351000351) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1344 82 = 29611538616 :=
    oddScaledBlock_step (w := 350754121) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1344 83 = 29962046852 :=
    oddScaledBlock_step (w := 350508236) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1344 84 = 30312309549 :=
    oddScaledBlock_step (w := 350262697) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1344 85 = 30662327049 :=
    oddScaledBlock_step (w := 350017500) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1344 86 = 31012099696 :=
    oddScaledBlock_step (w := 349772647) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1344 87 = 31361627833 :=
    oddScaledBlock_step (w := 349528137) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1344 88 = 31710911800 :=
    oddScaledBlock_step (w := 349283967) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1344 89 = 32059951939 :=
    oddScaledBlock_step (w := 349040139) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1344 90 = 32408748590 :=
    oddScaledBlock_step (w := 348796651) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1344 91 = 32757302092 :=
    oddScaledBlock_step (w := 348553502) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1344 92 = 33105612785 :=
    oddScaledBlock_step (w := 348310693) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1344 93 = 33453681006 :=
    oddScaledBlock_step (w := 348068221) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1344 94 = 33801507092 :=
    oddScaledBlock_step (w := 347826086) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1344 95 = 34149091381 :=
    oddScaledBlock_step (w := 347584289) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1344 96 = 34496434208 :=
    oddScaledBlock_step (w := 347342827) b95 (by norm_num)
  exact b96

theorem block_1440_1536 :
    oddScaledBlock 1000000000000 1440 96 = 32269259308 := by
  have b0 : oddScaledBlock 1000000000000 1440 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1440 1 = 347101700 :=
    oddScaledBlock_step (w := 347101700) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1440 2 = 693962608 :=
    oddScaledBlock_step (w := 346860908) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1440 3 = 1040583058 :=
    oddScaledBlock_step (w := 346620450) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1440 4 = 1386963383 :=
    oddScaledBlock_step (w := 346380325) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1440 5 = 1733103916 :=
    oddScaledBlock_step (w := 346140533) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1440 6 = 2079004988 :=
    oddScaledBlock_step (w := 345901072) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1440 7 = 2424666930 :=
    oddScaledBlock_step (w := 345661942) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1440 8 = 2770090073 :=
    oddScaledBlock_step (w := 345423143) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1440 9 = 3115274746 :=
    oddScaledBlock_step (w := 345184673) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1440 10 = 3460221279 :=
    oddScaledBlock_step (w := 344946533) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1440 11 = 3804930000 :=
    oddScaledBlock_step (w := 344708721) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1440 12 = 4149401236 :=
    oddScaledBlock_step (w := 344471236) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1440 13 = 4493635315 :=
    oddScaledBlock_step (w := 344234079) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1440 14 = 4837632563 :=
    oddScaledBlock_step (w := 343997248) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1440 15 = 5181393305 :=
    oddScaledBlock_step (w := 343760742) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1440 16 = 5524917867 :=
    oddScaledBlock_step (w := 343524562) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1440 17 = 5868206572 :=
    oddScaledBlock_step (w := 343288705) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1440 18 = 6211259745 :=
    oddScaledBlock_step (w := 343053173) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1440 19 = 6554077708 :=
    oddScaledBlock_step (w := 342817963) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1440 20 = 6896660784 :=
    oddScaledBlock_step (w := 342583076) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1440 21 = 7239009294 :=
    oddScaledBlock_step (w := 342348510) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1440 22 = 7581123560 :=
    oddScaledBlock_step (w := 342114266) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1440 23 = 7923003901 :=
    oddScaledBlock_step (w := 341880341) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1440 24 = 8264650638 :=
    oddScaledBlock_step (w := 341646737) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1440 25 = 8606064089 :=
    oddScaledBlock_step (w := 341413451) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1440 26 = 8947244573 :=
    oddScaledBlock_step (w := 341180484) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1440 27 = 9288192407 :=
    oddScaledBlock_step (w := 340947834) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1440 28 = 9628907909 :=
    oddScaledBlock_step (w := 340715502) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1440 29 = 9969391395 :=
    oddScaledBlock_step (w := 340483486) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1440 30 = 10309643181 :=
    oddScaledBlock_step (w := 340251786) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1440 31 = 10649663582 :=
    oddScaledBlock_step (w := 340020401) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1440 32 = 10989452912 :=
    oddScaledBlock_step (w := 339789330) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1440 33 = 11329011485 :=
    oddScaledBlock_step (w := 339558573) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1440 34 = 11668339615 :=
    oddScaledBlock_step (w := 339328130) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1440 35 = 12007437614 :=
    oddScaledBlock_step (w := 339097999) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1440 36 = 12346305794 :=
    oddScaledBlock_step (w := 338868180) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1440 37 = 12684944466 :=
    oddScaledBlock_step (w := 338638672) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1440 38 = 13023353941 :=
    oddScaledBlock_step (w := 338409475) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1440 39 = 13361534529 :=
    oddScaledBlock_step (w := 338180588) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1440 40 = 13699486539 :=
    oddScaledBlock_step (w := 337952010) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1440 41 = 14037210280 :=
    oddScaledBlock_step (w := 337723741) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1440 42 = 14374706061 :=
    oddScaledBlock_step (w := 337495781) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1440 43 = 14711974189 :=
    oddScaledBlock_step (w := 337268128) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1440 44 = 15049014970 :=
    oddScaledBlock_step (w := 337040781) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1440 45 = 15385828712 :=
    oddScaledBlock_step (w := 336813742) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1440 46 = 15722415719 :=
    oddScaledBlock_step (w := 336587007) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1440 47 = 16058776297 :=
    oddScaledBlock_step (w := 336360578) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1440 48 = 16394910750 :=
    oddScaledBlock_step (w := 336134453) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1440 49 = 16730819382 :=
    oddScaledBlock_step (w := 335908632) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1440 50 = 17066502497 :=
    oddScaledBlock_step (w := 335683115) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1440 51 = 17401960397 :=
    oddScaledBlock_step (w := 335457900) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1440 52 = 17737193383 :=
    oddScaledBlock_step (w := 335232986) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1440 53 = 18072201758 :=
    oddScaledBlock_step (w := 335008375) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1440 54 = 18406985822 :=
    oddScaledBlock_step (w := 334784064) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1440 55 = 18741545875 :=
    oddScaledBlock_step (w := 334560053) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1440 56 = 19075882217 :=
    oddScaledBlock_step (w := 334336342) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1440 57 = 19409995147 :=
    oddScaledBlock_step (w := 334112930) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1440 58 = 19743884963 :=
    oddScaledBlock_step (w := 333889816) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1440 59 = 20077551963 :=
    oddScaledBlock_step (w := 333667000) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1440 60 = 20410996444 :=
    oddScaledBlock_step (w := 333444481) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1440 61 = 20744218703 :=
    oddScaledBlock_step (w := 333222259) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1440 62 = 21077219036 :=
    oddScaledBlock_step (w := 333000333) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1440 63 = 21409997738 :=
    oddScaledBlock_step (w := 332778702) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1440 64 = 21742555104 :=
    oddScaledBlock_step (w := 332557366) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1440 65 = 22074891428 :=
    oddScaledBlock_step (w := 332336324) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1440 66 = 22407007004 :=
    oddScaledBlock_step (w := 332115576) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1440 67 = 22738902125 :=
    oddScaledBlock_step (w := 331895121) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1440 68 = 23070577083 :=
    oddScaledBlock_step (w := 331674958) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1440 69 = 23402032170 :=
    oddScaledBlock_step (w := 331455087) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1440 70 = 23733267678 :=
    oddScaledBlock_step (w := 331235508) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1440 71 = 24064283897 :=
    oddScaledBlock_step (w := 331016219) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1440 72 = 24395081118 :=
    oddScaledBlock_step (w := 330797221) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1440 73 = 24725659630 :=
    oddScaledBlock_step (w := 330578512) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1440 74 = 25056019722 :=
    oddScaledBlock_step (w := 330360092) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1440 75 = 25386161683 :=
    oddScaledBlock_step (w := 330141961) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1440 76 = 25716085800 :=
    oddScaledBlock_step (w := 329924117) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1440 77 = 26045792361 :=
    oddScaledBlock_step (w := 329706561) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1440 78 = 26375281652 :=
    oddScaledBlock_step (w := 329489291) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1440 79 = 26704553960 :=
    oddScaledBlock_step (w := 329272308) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1440 80 = 27033609570 :=
    oddScaledBlock_step (w := 329055610) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1440 81 = 27362448767 :=
    oddScaledBlock_step (w := 328839197) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1440 82 = 27691071836 :=
    oddScaledBlock_step (w := 328623069) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1440 83 = 28019479060 :=
    oddScaledBlock_step (w := 328407224) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1440 84 = 28347670723 :=
    oddScaledBlock_step (w := 328191663) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1440 85 = 28675647108 :=
    oddScaledBlock_step (w := 327976385) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1440 86 = 29003408497 :=
    oddScaledBlock_step (w := 327761389) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1440 87 = 29330955172 :=
    oddScaledBlock_step (w := 327546675) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1440 88 = 29658287414 :=
    oddScaledBlock_step (w := 327332242) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1440 89 = 29985405503 :=
    oddScaledBlock_step (w := 327118089) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1440 90 = 30312309720 :=
    oddScaledBlock_step (w := 326904217) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1440 91 = 30639000343 :=
    oddScaledBlock_step (w := 326690623) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1440 92 = 30965477652 :=
    oddScaledBlock_step (w := 326477309) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1440 93 = 31291741926 :=
    oddScaledBlock_step (w := 326264274) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1440 94 = 31617793442 :=
    oddScaledBlock_step (w := 326051516) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1440 95 = 31943632477 :=
    oddScaledBlock_step (w := 325839035) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1440 96 = 32269259308 :=
    oddScaledBlock_step (w := 325626831) b95 (by norm_num)
  exact b96

theorem block_1536_1632 :
    oddScaledBlock 1000000000000 1536 96 = 30312309853 := by
  have b0 : oddScaledBlock 1000000000000 1536 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1536 1 = 325414904 :=
    oddScaledBlock_step (w := 325414904) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1536 2 = 650618156 :=
    oddScaledBlock_step (w := 325203252) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1536 3 = 975610031 :=
    oddScaledBlock_step (w := 324991875) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1536 4 = 1300390803 :=
    oddScaledBlock_step (w := 324780772) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1536 5 = 1624960747 :=
    oddScaledBlock_step (w := 324569944) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1536 6 = 1949320137 :=
    oddScaledBlock_step (w := 324359390) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1536 7 = 2273469245 :=
    oddScaledBlock_step (w := 324149108) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1536 8 = 2597408344 :=
    oddScaledBlock_step (w := 323939099) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1536 9 = 2921137706 :=
    oddScaledBlock_step (w := 323729362) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1536 10 = 3244657602 :=
    oddScaledBlock_step (w := 323519896) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1536 11 = 3567968303 :=
    oddScaledBlock_step (w := 323310701) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1536 12 = 3891070080 :=
    oddScaledBlock_step (w := 323101777) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1536 13 = 4213963202 :=
    oddScaledBlock_step (w := 322893122) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1536 14 = 4536647939 :=
    oddScaledBlock_step (w := 322684737) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1536 15 = 4859124559 :=
    oddScaledBlock_step (w := 322476620) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1536 16 = 5181393331 :=
    oddScaledBlock_step (w := 322268772) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1536 17 = 5503454522 :=
    oddScaledBlock_step (w := 322061191) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1536 18 = 5825308400 :=
    oddScaledBlock_step (w := 321853878) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1536 19 = 6146955231 :=
    oddScaledBlock_step (w := 321646831) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1536 20 = 6468395282 :=
    oddScaledBlock_step (w := 321440051) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1536 21 = 6789628818 :=
    oddScaledBlock_step (w := 321233536) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1536 22 = 7110656105 :=
    oddScaledBlock_step (w := 321027287) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1536 23 = 7431477407 :=
    oddScaledBlock_step (w := 320821302) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1536 24 = 7752092988 :=
    oddScaledBlock_step (w := 320615581) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1536 25 = 8072503112 :=
    oddScaledBlock_step (w := 320410124) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1536 26 = 8392708043 :=
    oddScaledBlock_step (w := 320204931) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1536 27 = 8712708043 :=
    oddScaledBlock_step (w := 320000000) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1536 28 = 9032503373 :=
    oddScaledBlock_step (w := 319795330) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1536 29 = 9352094296 :=
    oddScaledBlock_step (w := 319590923) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1536 30 = 9671481073 :=
    oddScaledBlock_step (w := 319386777) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1536 31 = 9990663964 :=
    oddScaledBlock_step (w := 319182891) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1536 32 = 10309643230 :=
    oddScaledBlock_step (w := 318979266) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1536 33 = 10628419130 :=
    oddScaledBlock_step (w := 318775900) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1536 34 = 10946991923 :=
    oddScaledBlock_step (w := 318572793) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1536 35 = 11265361868 :=
    oddScaledBlock_step (w := 318369945) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1536 36 = 11583529224 :=
    oddScaledBlock_step (w := 318167356) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1536 37 = 11901494247 :=
    oddScaledBlock_step (w := 317965023) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1536 38 = 12219257195 :=
    oddScaledBlock_step (w := 317762948) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1536 39 = 12536818325 :=
    oddScaledBlock_step (w := 317561130) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1536 40 = 12854177893 :=
    oddScaledBlock_step (w := 317359568) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1536 41 = 13171336154 :=
    oddScaledBlock_step (w := 317158261) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1536 42 = 13488293364 :=
    oddScaledBlock_step (w := 316957210) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1536 43 = 13805049778 :=
    oddScaledBlock_step (w := 316756414) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1536 44 = 14121605650 :=
    oddScaledBlock_step (w := 316555872) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1536 45 = 14437961233 :=
    oddScaledBlock_step (w := 316355583) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1536 46 = 14754116781 :=
    oddScaledBlock_step (w := 316155548) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1536 47 = 15070072547 :=
    oddScaledBlock_step (w := 315955766) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1536 48 = 15385828783 :=
    oddScaledBlock_step (w := 315756236) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1536 49 = 15701385741 :=
    oddScaledBlock_step (w := 315556958) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1536 50 = 16016743672 :=
    oddScaledBlock_step (w := 315357931) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1536 51 = 16331902827 :=
    oddScaledBlock_step (w := 315159155) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1536 52 = 16646863456 :=
    oddScaledBlock_step (w := 314960629) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1536 53 = 16961625810 :=
    oddScaledBlock_step (w := 314762354) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1536 54 = 17276190138 :=
    oddScaledBlock_step (w := 314564328) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1536 55 = 17590556689 :=
    oddScaledBlock_step (w := 314366551) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1536 56 = 17904725711 :=
    oddScaledBlock_step (w := 314169022) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1536 57 = 18218697453 :=
    oddScaledBlock_step (w := 313971742) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1536 58 = 18532472162 :=
    oddScaledBlock_step (w := 313774709) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1536 59 = 18846050086 :=
    oddScaledBlock_step (w := 313577924) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1536 60 = 19159431471 :=
    oddScaledBlock_step (w := 313381385) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1536 61 = 19472616563 :=
    oddScaledBlock_step (w := 313185092) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1536 62 = 19785605608 :=
    oddScaledBlock_step (w := 312989045) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1536 63 = 20098398851 :=
    oddScaledBlock_step (w := 312793243) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1536 64 = 20410996537 :=
    oddScaledBlock_step (w := 312597686) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1536 65 = 20723398911 :=
    oddScaledBlock_step (w := 312402374) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1536 66 = 21035606216 :=
    oddScaledBlock_step (w := 312207305) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1536 67 = 21347618696 :=
    oddScaledBlock_step (w := 312012480) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1536 68 = 21659436594 :=
    oddScaledBlock_step (w := 311817898) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1536 69 = 21971060152 :=
    oddScaledBlock_step (w := 311623558) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1536 70 = 22282489613 :=
    oddScaledBlock_step (w := 311429461) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1536 71 = 22593725218 :=
    oddScaledBlock_step (w := 311235605) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1536 72 = 22904767208 :=
    oddScaledBlock_step (w := 311041990) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1536 73 = 23215615824 :=
    oddScaledBlock_step (w := 310848616) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1536 74 = 23526271307 :=
    oddScaledBlock_step (w := 310655483) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1536 75 = 23836733896 :=
    oddScaledBlock_step (w := 310462589) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1536 76 = 24147003830 :=
    oddScaledBlock_step (w := 310269934) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1536 77 = 24457081349 :=
    oddScaledBlock_step (w := 310077519) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1536 78 = 24766966691 :=
    oddScaledBlock_step (w := 309885342) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1536 79 = 25076660094 :=
    oddScaledBlock_step (w := 309693403) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1536 80 = 25386161796 :=
    oddScaledBlock_step (w := 309501702) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1536 81 = 25695472034 :=
    oddScaledBlock_step (w := 309310238) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1536 82 = 26004591044 :=
    oddScaledBlock_step (w := 309119010) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1536 83 = 26313519063 :=
    oddScaledBlock_step (w := 308928019) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1536 84 = 26622256327 :=
    oddScaledBlock_step (w := 308737264) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1536 85 = 26930803071 :=
    oddScaledBlock_step (w := 308546744) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1536 86 = 27239159531 :=
    oddScaledBlock_step (w := 308356460) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1536 87 = 27547325940 :=
    oddScaledBlock_step (w := 308166409) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1536 88 = 27855302533 :=
    oddScaledBlock_step (w := 307976593) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1536 89 = 28163089544 :=
    oddScaledBlock_step (w := 307787011) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1536 90 = 28470687206 :=
    oddScaledBlock_step (w := 307597662) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1536 91 = 28778095751 :=
    oddScaledBlock_step (w := 307408545) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1536 92 = 29085315413 :=
    oddScaledBlock_step (w := 307219662) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1536 93 = 29392346423 :=
    oddScaledBlock_step (w := 307031010) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1536 94 = 29699189012 :=
    oddScaledBlock_step (w := 306842589) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1536 95 = 30005843412 :=
    oddScaledBlock_step (w := 306654400) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1536 96 = 30312309853 :=
    oddScaledBlock_step (w := 306466441) b95 (by norm_num)
  exact b96

theorem block_1632_1728 :
    oddScaledBlock 1000000000000 1632 96 = 28579206028 := by
  have b0 : oddScaledBlock 1000000000000 1632 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1632 1 = 306278713 :=
    oddScaledBlock_step (w := 306278713) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1632 2 = 612369928 :=
    oddScaledBlock_step (w := 306091215) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1632 3 = 918273874 :=
    oddScaledBlock_step (w := 305903946) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1632 4 = 1223990780 :=
    oddScaledBlock_step (w := 305716906) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1632 5 = 1529520874 :=
    oddScaledBlock_step (w := 305530094) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1632 6 = 1834864385 :=
    oddScaledBlock_step (w := 305343511) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1632 7 = 2140021540 :=
    oddScaledBlock_step (w := 305157155) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1632 8 = 2444992567 :=
    oddScaledBlock_step (w := 304971027) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1632 9 = 2749777693 :=
    oddScaledBlock_step (w := 304785126) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1632 10 = 3054377144 :=
    oddScaledBlock_step (w := 304599451) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1632 11 = 3358791147 :=
    oddScaledBlock_step (w := 304414003) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1632 12 = 3663019927 :=
    oddScaledBlock_step (w := 304228780) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1632 13 = 3967063709 :=
    oddScaledBlock_step (w := 304043782) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1632 14 = 4270922718 :=
    oddScaledBlock_step (w := 303859009) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1632 15 = 4574597178 :=
    oddScaledBlock_step (w := 303674460) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1632 16 = 4878087314 :=
    oddScaledBlock_step (w := 303490136) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1632 17 = 5181393349 :=
    oddScaledBlock_step (w := 303306035) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1632 18 = 5484515507 :=
    oddScaledBlock_step (w := 303122158) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1632 19 = 5787454010 :=
    oddScaledBlock_step (w := 302938503) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1632 20 = 6090209081 :=
    oddScaledBlock_step (w := 302755071) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1632 21 = 6392780941 :=
    oddScaledBlock_step (w := 302571860) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1632 22 = 6695169813 :=
    oddScaledBlock_step (w := 302388872) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1632 23 = 6997375917 :=
    oddScaledBlock_step (w := 302206104) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1632 24 = 7299399474 :=
    oddScaledBlock_step (w := 302023557) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1632 25 = 7601240705 :=
    oddScaledBlock_step (w := 301841231) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1632 26 = 7902899830 :=
    oddScaledBlock_step (w := 301659125) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1632 27 = 8204377068 :=
    oddScaledBlock_step (w := 301477238) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1632 28 = 8505672638 :=
    oddScaledBlock_step (w := 301295570) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1632 29 = 8806786760 :=
    oddScaledBlock_step (w := 301114122) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1632 30 = 9107719651 :=
    oddScaledBlock_step (w := 300932891) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1632 31 = 9408471530 :=
    oddScaledBlock_step (w := 300751879) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1632 32 = 9709042615 :=
    oddScaledBlock_step (w := 300571085) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1632 33 = 10009433122 :=
    oddScaledBlock_step (w := 300390507) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1632 34 = 10309643269 :=
    oddScaledBlock_step (w := 300210147) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1632 35 = 10609673272 :=
    oddScaledBlock_step (w := 300030003) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1632 36 = 10909523346 :=
    oddScaledBlock_step (w := 299850074) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1632 37 = 11209193708 :=
    oddScaledBlock_step (w := 299670362) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1632 38 = 11508684573 :=
    oddScaledBlock_step (w := 299490865) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1632 39 = 11807996156 :=
    oddScaledBlock_step (w := 299311583) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1632 40 = 12107128671 :=
    oddScaledBlock_step (w := 299132515) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1632 41 = 12406082333 :=
    oddScaledBlock_step (w := 298953662) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1632 42 = 12704857355 :=
    oddScaledBlock_step (w := 298775022) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1632 43 = 13003453950 :=
    oddScaledBlock_step (w := 298596595) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1632 44 = 13301872332 :=
    oddScaledBlock_step (w := 298418382) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1632 45 = 13600112713 :=
    oddScaledBlock_step (w := 298240381) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1632 46 = 13898175306 :=
    oddScaledBlock_step (w := 298062593) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1632 47 = 14196060322 :=
    oddScaledBlock_step (w := 297885016) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1632 48 = 14493767973 :=
    oddScaledBlock_step (w := 297707651) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1632 49 = 14791298469 :=
    oddScaledBlock_step (w := 297530496) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1632 50 = 15088652022 :=
    oddScaledBlock_step (w := 297353553) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1632 51 = 15385828842 :=
    oddScaledBlock_step (w := 297176820) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1632 52 = 15682829139 :=
    oddScaledBlock_step (w := 297000297) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1632 53 = 15979653122 :=
    oddScaledBlock_step (w := 296823983) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1632 54 = 16276301000 :=
    oddScaledBlock_step (w := 296647878) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1632 55 = 16572772983 :=
    oddScaledBlock_step (w := 296471983) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1632 56 = 16869069279 :=
    oddScaledBlock_step (w := 296296296) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1632 57 = 17165190096 :=
    oddScaledBlock_step (w := 296120817) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1632 58 = 17461135642 :=
    oddScaledBlock_step (w := 295945546) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1632 59 = 17756906124 :=
    oddScaledBlock_step (w := 295770482) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1632 60 = 18052501749 :=
    oddScaledBlock_step (w := 295595625) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1632 61 = 18347922723 :=
    oddScaledBlock_step (w := 295420974) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1632 62 = 18643169253 :=
    oddScaledBlock_step (w := 295246530) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1632 63 = 18938241545 :=
    oddScaledBlock_step (w := 295072292) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1632 64 = 19233139805 :=
    oddScaledBlock_step (w := 294898260) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1632 65 = 19527864237 :=
    oddScaledBlock_step (w := 294724432) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1632 66 = 19822415047 :=
    oddScaledBlock_step (w := 294550810) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1632 67 = 20116792438 :=
    oddScaledBlock_step (w := 294377391) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1632 68 = 20410996615 :=
    oddScaledBlock_step (w := 294204177) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1632 69 = 20705027782 :=
    oddScaledBlock_step (w := 294031167) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1632 70 = 20998886142 :=
    oddScaledBlock_step (w := 293858360) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1632 71 = 21292571898 :=
    oddScaledBlock_step (w := 293685756) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1632 72 = 21586085252 :=
    oddScaledBlock_step (w := 293513354) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1632 73 = 21879426407 :=
    oddScaledBlock_step (w := 293341155) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1632 74 = 22172595565 :=
    oddScaledBlock_step (w := 293169158) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1632 75 = 22465592928 :=
    oddScaledBlock_step (w := 292997363) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1632 76 = 22758418696 :=
    oddScaledBlock_step (w := 292825768) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1632 77 = 23051073071 :=
    oddScaledBlock_step (w := 292654375) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1632 78 = 23343556253 :=
    oddScaledBlock_step (w := 292483182) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1632 79 = 23635868442 :=
    oddScaledBlock_step (w := 292312189) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1632 80 = 23928009838 :=
    oddScaledBlock_step (w := 292141396) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1632 81 = 24219980640 :=
    oddScaledBlock_step (w := 291970802) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1632 82 = 24511781048 :=
    oddScaledBlock_step (w := 291800408) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1632 83 = 24803411260 :=
    oddScaledBlock_step (w := 291630212) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1632 84 = 25094871475 :=
    oddScaledBlock_step (w := 291460215) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1632 85 = 25386161891 :=
    oddScaledBlock_step (w := 291290416) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1632 86 = 25677282706 :=
    oddScaledBlock_step (w := 291120815) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1632 87 = 25968234117 :=
    oddScaledBlock_step (w := 290951411) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1632 88 = 26259016321 :=
    oddScaledBlock_step (w := 290782204) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1632 89 = 26549629514 :=
    oddScaledBlock_step (w := 290613193) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1632 90 = 26840073893 :=
    oddScaledBlock_step (w := 290444379) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1632 91 = 27130349654 :=
    oddScaledBlock_step (w := 290275761) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1632 92 = 27420456993 :=
    oddScaledBlock_step (w := 290107339) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1632 93 = 27710396105 :=
    oddScaledBlock_step (w := 289939112) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1632 94 = 28000167185 :=
    oddScaledBlock_step (w := 289771080) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1632 95 = 28289770428 :=
    oddScaledBlock_step (w := 289603243) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1632 96 = 28579206028 :=
    oddScaledBlock_step (w := 289435600) b95 (by norm_num)
  exact b96

theorem block_1728_1824 :
    oddScaledBlock 1000000000000 1728 96 = 27033609869 := by
  have b0 : oddScaledBlock 1000000000000 1728 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1728 1 = 289268151 :=
    oddScaledBlock_step (w := 289268151) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1728 2 = 578369047 :=
    oddScaledBlock_step (w := 289100896) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1728 3 = 867302881 :=
    oddScaledBlock_step (w := 288933834) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1728 4 = 1156069846 :=
    oddScaledBlock_step (w := 288766965) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1728 5 = 1444670134 :=
    oddScaledBlock_step (w := 288600288) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1728 6 = 1733103938 :=
    oddScaledBlock_step (w := 288433804) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1728 7 = 2021371450 :=
    oddScaledBlock_step (w := 288267512) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1728 8 = 2309472861 :=
    oddScaledBlock_step (w := 288101411) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1728 9 = 2597408363 :=
    oddScaledBlock_step (w := 287935502) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1728 10 = 2885178147 :=
    oddScaledBlock_step (w := 287769784) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1728 11 = 3172782403 :=
    oddScaledBlock_step (w := 287604256) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1728 12 = 3460221322 :=
    oddScaledBlock_step (w := 287438919) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1728 13 = 3747495093 :=
    oddScaledBlock_step (w := 287273771) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1728 14 = 4034603907 :=
    oddScaledBlock_step (w := 287108814) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1728 15 = 4321547952 :=
    oddScaledBlock_step (w := 286944045) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1728 16 = 4608327418 :=
    oddScaledBlock_step (w := 286779466) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1728 17 = 4894942493 :=
    oddScaledBlock_step (w := 286615075) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1728 18 = 5181393366 :=
    oddScaledBlock_step (w := 286450873) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1728 19 = 5467680225 :=
    oddScaledBlock_step (w := 286286859) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1728 20 = 5753803257 :=
    oddScaledBlock_step (w := 286123032) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1728 21 = 6039762650 :=
    oddScaledBlock_step (w := 285959393) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1728 22 = 6325558591 :=
    oddScaledBlock_step (w := 285795941) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1728 23 = 6611191267 :=
    oddScaledBlock_step (w := 285632676) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1728 24 = 6896660864 :=
    oddScaledBlock_step (w := 285469597) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1728 25 = 7181967568 :=
    oddScaledBlock_step (w := 285306704) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1728 26 = 7467111565 :=
    oddScaledBlock_step (w := 285143997) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1728 27 = 7752093041 :=
    oddScaledBlock_step (w := 284981476) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1728 28 = 8036912180 :=
    oddScaledBlock_step (w := 284819139) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1728 29 = 8321569168 :=
    oddScaledBlock_step (w := 284656988) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1728 30 = 8606064189 :=
    oddScaledBlock_step (w := 284495021) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1728 31 = 8890397427 :=
    oddScaledBlock_step (w := 284333238) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1728 32 = 9174569066 :=
    oddScaledBlock_step (w := 284171639) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1728 33 = 9458579290 :=
    oddScaledBlock_step (w := 284010224) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1728 34 = 9742428282 :=
    oddScaledBlock_step (w := 283848992) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1728 35 = 10026116225 :=
    oddScaledBlock_step (w := 283687943) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1728 36 = 10309643301 :=
    oddScaledBlock_step (w := 283527076) b35 (by norm_num)
  have b37 : oddScaledBlock 1000000000000 1728 37 = 10593009693 :=
    oddScaledBlock_step (w := 283366392) b36 (by norm_num)
  have b38 : oddScaledBlock 1000000000000 1728 38 = 10876215583 :=
    oddScaledBlock_step (w := 283205890) b37 (by norm_num)
  have b39 : oddScaledBlock 1000000000000 1728 39 = 11159261153 :=
    oddScaledBlock_step (w := 283045570) b38 (by norm_num)
  have b40 : oddScaledBlock 1000000000000 1728 40 = 11442146584 :=
    oddScaledBlock_step (w := 282885431) b39 (by norm_num)
  have b41 : oddScaledBlock 1000000000000 1728 41 = 11724872057 :=
    oddScaledBlock_step (w := 282725473) b40 (by norm_num)
  have b42 : oddScaledBlock 1000000000000 1728 42 = 12007437753 :=
    oddScaledBlock_step (w := 282565696) b41 (by norm_num)
  have b43 : oddScaledBlock 1000000000000 1728 43 = 12289843852 :=
    oddScaledBlock_step (w := 282406099) b42 (by norm_num)
  have b44 : oddScaledBlock 1000000000000 1728 44 = 12572090535 :=
    oddScaledBlock_step (w := 282246683) b43 (by norm_num)
  have b45 : oddScaledBlock 1000000000000 1728 45 = 12854177982 :=
    oddScaledBlock_step (w := 282087447) b44 (by norm_num)
  have b46 : oddScaledBlock 1000000000000 1728 46 = 13136106372 :=
    oddScaledBlock_step (w := 281928390) b45 (by norm_num)
  have b47 : oddScaledBlock 1000000000000 1728 47 = 13417875884 :=
    oddScaledBlock_step (w := 281769512) b46 (by norm_num)
  have b48 : oddScaledBlock 1000000000000 1728 48 = 13699486697 :=
    oddScaledBlock_step (w := 281610813) b47 (by norm_num)
  have b49 : oddScaledBlock 1000000000000 1728 49 = 13980938990 :=
    oddScaledBlock_step (w := 281452293) b48 (by norm_num)
  have b50 : oddScaledBlock 1000000000000 1728 50 = 14262232942 :=
    oddScaledBlock_step (w := 281293952) b49 (by norm_num)
  have b51 : oddScaledBlock 1000000000000 1728 51 = 14543368730 :=
    oddScaledBlock_step (w := 281135788) b50 (by norm_num)
  have b52 : oddScaledBlock 1000000000000 1728 52 = 14824346532 :=
    oddScaledBlock_step (w := 280977802) b51 (by norm_num)
  have b53 : oddScaledBlock 1000000000000 1728 53 = 15105166526 :=
    oddScaledBlock_step (w := 280819994) b52 (by norm_num)
  have b54 : oddScaledBlock 1000000000000 1728 54 = 15385828889 :=
    oddScaledBlock_step (w := 280662363) b53 (by norm_num)
  have b55 : oddScaledBlock 1000000000000 1728 55 = 15666333797 :=
    oddScaledBlock_step (w := 280504908) b54 (by norm_num)
  have b56 : oddScaledBlock 1000000000000 1728 56 = 15946681428 :=
    oddScaledBlock_step (w := 280347631) b55 (by norm_num)
  have b57 : oddScaledBlock 1000000000000 1728 57 = 16226871957 :=
    oddScaledBlock_step (w := 280190529) b56 (by norm_num)
  have b58 : oddScaledBlock 1000000000000 1728 58 = 16506905561 :=
    oddScaledBlock_step (w := 280033604) b57 (by norm_num)
  have b59 : oddScaledBlock 1000000000000 1728 59 = 16786782415 :=
    oddScaledBlock_step (w := 279876854) b58 (by norm_num)
  have b60 : oddScaledBlock 1000000000000 1728 60 = 17066502694 :=
    oddScaledBlock_step (w := 279720279) b59 (by norm_num)
  have b61 : oddScaledBlock 1000000000000 1728 61 = 17346066574 :=
    oddScaledBlock_step (w := 279563880) b60 (by norm_num)
  have b62 : oddScaledBlock 1000000000000 1728 62 = 17625474229 :=
    oddScaledBlock_step (w := 279407655) b61 (by norm_num)
  have b63 : oddScaledBlock 1000000000000 1728 63 = 17904725834 :=
    oddScaledBlock_step (w := 279251605) b62 (by norm_num)
  have b64 : oddScaledBlock 1000000000000 1728 64 = 18183821563 :=
    oddScaledBlock_step (w := 279095729) b63 (by norm_num)
  have b65 : oddScaledBlock 1000000000000 1728 65 = 18462761590 :=
    oddScaledBlock_step (w := 278940027) b64 (by norm_num)
  have b66 : oddScaledBlock 1000000000000 1728 66 = 18741546089 :=
    oddScaledBlock_step (w := 278784499) b65 (by norm_num)
  have b67 : oddScaledBlock 1000000000000 1728 67 = 19020175233 :=
    oddScaledBlock_step (w := 278629144) b66 (by norm_num)
  have b68 : oddScaledBlock 1000000000000 1728 68 = 19298649195 :=
    oddScaledBlock_step (w := 278473962) b67 (by norm_num)
  have b69 : oddScaledBlock 1000000000000 1728 69 = 19576968148 :=
    oddScaledBlock_step (w := 278318953) b68 (by norm_num)
  have b70 : oddScaledBlock 1000000000000 1728 70 = 19855132264 :=
    oddScaledBlock_step (w := 278164116) b69 (by norm_num)
  have b71 : oddScaledBlock 1000000000000 1728 71 = 20133141716 :=
    oddScaledBlock_step (w := 278009452) b70 (by norm_num)
  have b72 : oddScaledBlock 1000000000000 1728 72 = 20410996675 :=
    oddScaledBlock_step (w := 277854959) b71 (by norm_num)
  have b73 : oddScaledBlock 1000000000000 1728 73 = 20688697313 :=
    oddScaledBlock_step (w := 277700638) b72 (by norm_num)
  have b74 : oddScaledBlock 1000000000000 1728 74 = 20966243802 :=
    oddScaledBlock_step (w := 277546489) b73 (by norm_num)
  have b75 : oddScaledBlock 1000000000000 1728 75 = 21243636312 :=
    oddScaledBlock_step (w := 277392510) b74 (by norm_num)
  have b76 : oddScaledBlock 1000000000000 1728 76 = 21520875014 :=
    oddScaledBlock_step (w := 277238702) b75 (by norm_num)
  have b77 : oddScaledBlock 1000000000000 1728 77 = 21797960079 :=
    oddScaledBlock_step (w := 277085065) b76 (by norm_num)
  have b78 : oddScaledBlock 1000000000000 1728 78 = 22074891676 :=
    oddScaledBlock_step (w := 276931597) b77 (by norm_num)
  have b79 : oddScaledBlock 1000000000000 1728 79 = 22351669976 :=
    oddScaledBlock_step (w := 276778300) b78 (by norm_num)
  have b80 : oddScaledBlock 1000000000000 1728 80 = 22628295148 :=
    oddScaledBlock_step (w := 276625172) b79 (by norm_num)
  have b81 : oddScaledBlock 1000000000000 1728 81 = 22904767362 :=
    oddScaledBlock_step (w := 276472214) b80 (by norm_num)
  have b82 : oddScaledBlock 1000000000000 1728 82 = 23181086787 :=
    oddScaledBlock_step (w := 276319425) b81 (by norm_num)
  have b83 : oddScaledBlock 1000000000000 1728 83 = 23457253591 :=
    oddScaledBlock_step (w := 276166804) b82 (by norm_num)
  have b84 : oddScaledBlock 1000000000000 1728 84 = 23733267943 :=
    oddScaledBlock_step (w := 276014352) b83 (by norm_num)
  have b85 : oddScaledBlock 1000000000000 1728 85 = 24009130011 :=
    oddScaledBlock_step (w := 275862068) b84 (by norm_num)
  have b86 : oddScaledBlock 1000000000000 1728 86 = 24284839964 :=
    oddScaledBlock_step (w := 275709953) b85 (by norm_num)
  have b87 : oddScaledBlock 1000000000000 1728 87 = 24560397968 :=
    oddScaledBlock_step (w := 275558004) b86 (by norm_num)
  have b88 : oddScaledBlock 1000000000000 1728 88 = 24835804192 :=
    oddScaledBlock_step (w := 275406224) b87 (by norm_num)
  have b89 : oddScaledBlock 1000000000000 1728 89 = 25111058802 :=
    oddScaledBlock_step (w := 275254610) b88 (by norm_num)
  have b90 : oddScaledBlock 1000000000000 1728 90 = 25386161965 :=
    oddScaledBlock_step (w := 275103163) b89 (by norm_num)
  have b91 : oddScaledBlock 1000000000000 1728 91 = 25661113848 :=
    oddScaledBlock_step (w := 274951883) b90 (by norm_num)
  have b92 : oddScaledBlock 1000000000000 1728 92 = 25935914617 :=
    oddScaledBlock_step (w := 274800769) b91 (by norm_num)
  have b93 : oddScaledBlock 1000000000000 1728 93 = 26210564438 :=
    oddScaledBlock_step (w := 274649821) b92 (by norm_num)
  have b94 : oddScaledBlock 1000000000000 1728 94 = 26485063477 :=
    oddScaledBlock_step (w := 274499039) b93 (by norm_num)
  have b95 : oddScaledBlock 1000000000000 1728 95 = 26759411899 :=
    oddScaledBlock_step (w := 274348422) b94 (by norm_num)
  have b96 : oddScaledBlock 1000000000000 1728 96 = 27033609869 :=
    oddScaledBlock_step (w := 274197970) b95 (by norm_num)
  exact b96

theorem block_1824_1860 :
    oddScaledBlock 1000000000000 1824 36 = 9772297780 := by
  have b0 : oddScaledBlock 1000000000000 1824 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 1824 1 = 274047684 :=
    oddScaledBlock_step (w := 274047684) b0 (by norm_num)
  have b2 : oddScaledBlock 1000000000000 1824 2 = 547945246 :=
    oddScaledBlock_step (w := 273897562) b1 (by norm_num)
  have b3 : oddScaledBlock 1000000000000 1824 3 = 821692850 :=
    oddScaledBlock_step (w := 273747604) b2 (by norm_num)
  have b4 : oddScaledBlock 1000000000000 1824 4 = 1095290661 :=
    oddScaledBlock_step (w := 273597811) b3 (by norm_num)
  have b5 : oddScaledBlock 1000000000000 1824 5 = 1368738842 :=
    oddScaledBlock_step (w := 273448181) b4 (by norm_num)
  have b6 : oddScaledBlock 1000000000000 1824 6 = 1642037557 :=
    oddScaledBlock_step (w := 273298715) b5 (by norm_num)
  have b7 : oddScaledBlock 1000000000000 1824 7 = 1915186969 :=
    oddScaledBlock_step (w := 273149412) b6 (by norm_num)
  have b8 : oddScaledBlock 1000000000000 1824 8 = 2188187242 :=
    oddScaledBlock_step (w := 273000273) b7 (by norm_num)
  have b9 : oddScaledBlock 1000000000000 1824 9 = 2461038538 :=
    oddScaledBlock_step (w := 272851296) b8 (by norm_num)
  have b10 : oddScaledBlock 1000000000000 1824 10 = 2733741019 :=
    oddScaledBlock_step (w := 272702481) b9 (by norm_num)
  have b11 : oddScaledBlock 1000000000000 1824 11 = 3006294848 :=
    oddScaledBlock_step (w := 272553829) b10 (by norm_num)
  have b12 : oddScaledBlock 1000000000000 1824 12 = 3278700187 :=
    oddScaledBlock_step (w := 272405339) b11 (by norm_num)
  have b13 : oddScaledBlock 1000000000000 1824 13 = 3550957197 :=
    oddScaledBlock_step (w := 272257010) b12 (by norm_num)
  have b14 : oddScaledBlock 1000000000000 1824 14 = 3823066040 :=
    oddScaledBlock_step (w := 272108843) b13 (by norm_num)
  have b15 : oddScaledBlock 1000000000000 1824 15 = 4095026877 :=
    oddScaledBlock_step (w := 271960837) b14 (by norm_num)
  have b16 : oddScaledBlock 1000000000000 1824 16 = 4366839869 :=
    oddScaledBlock_step (w := 271812992) b15 (by norm_num)
  have b17 : oddScaledBlock 1000000000000 1824 17 = 4638505177 :=
    oddScaledBlock_step (w := 271665308) b16 (by norm_num)
  have b18 : oddScaledBlock 1000000000000 1824 18 = 4910022961 :=
    oddScaledBlock_step (w := 271517784) b17 (by norm_num)
  have b19 : oddScaledBlock 1000000000000 1824 19 = 5181393381 :=
    oddScaledBlock_step (w := 271370420) b18 (by norm_num)
  have b20 : oddScaledBlock 1000000000000 1824 20 = 5452616597 :=
    oddScaledBlock_step (w := 271223216) b19 (by norm_num)
  have b21 : oddScaledBlock 1000000000000 1824 21 = 5723692769 :=
    oddScaledBlock_step (w := 271076172) b20 (by norm_num)
  have b22 : oddScaledBlock 1000000000000 1824 22 = 5994622056 :=
    oddScaledBlock_step (w := 270929287) b21 (by norm_num)
  have b23 : oddScaledBlock 1000000000000 1824 23 = 6265404617 :=
    oddScaledBlock_step (w := 270782561) b22 (by norm_num)
  have b24 : oddScaledBlock 1000000000000 1824 24 = 6536040611 :=
    oddScaledBlock_step (w := 270635994) b23 (by norm_num)
  have b25 : oddScaledBlock 1000000000000 1824 25 = 6806530197 :=
    oddScaledBlock_step (w := 270489586) b24 (by norm_num)
  have b26 : oddScaledBlock 1000000000000 1824 26 = 7076873533 :=
    oddScaledBlock_step (w := 270343336) b25 (by norm_num)
  have b27 : oddScaledBlock 1000000000000 1824 27 = 7347070776 :=
    oddScaledBlock_step (w := 270197243) b26 (by norm_num)
  have b28 : oddScaledBlock 1000000000000 1824 28 = 7617122085 :=
    oddScaledBlock_step (w := 270051309) b27 (by norm_num)
  have b29 : oddScaledBlock 1000000000000 1824 29 = 7887027618 :=
    oddScaledBlock_step (w := 269905533) b28 (by norm_num)
  have b30 : oddScaledBlock 1000000000000 1824 30 = 8156787531 :=
    oddScaledBlock_step (w := 269759913) b29 (by norm_num)
  have b31 : oddScaledBlock 1000000000000 1824 31 = 8426401982 :=
    oddScaledBlock_step (w := 269614451) b30 (by norm_num)
  have b32 : oddScaledBlock 1000000000000 1824 32 = 8695871127 :=
    oddScaledBlock_step (w := 269469145) b31 (by norm_num)
  have b33 : oddScaledBlock 1000000000000 1824 33 = 8965195123 :=
    oddScaledBlock_step (w := 269323996) b32 (by norm_num)
  have b34 : oddScaledBlock 1000000000000 1824 34 = 9234374127 :=
    oddScaledBlock_step (w := 269179004) b33 (by norm_num)
  have b35 : oddScaledBlock 1000000000000 1824 35 = 9503408294 :=
    oddScaledBlock_step (w := 269034167) b34 (by norm_num)
  have b36 : oddScaledBlock 1000000000000 1824 36 = 9772297780 :=
    oddScaledBlock_step (w := 268889486) b35 (by norm_num)
  exact b36

theorem rounded_1860 :
    oddScaledBlock 1000000000000 0 1860 = 4745920901495 := by
  have b0 : oddScaledBlock 1000000000000 0 0 = 0 := by rw [oddScaledBlock]
  have b1 : oddScaledBlock 1000000000000 0 96 = 3263931369230 :=
    oddScaledBlock_join b0 block_0_96
  have b2 : oddScaledBlock 1000000000000 0 192 = 3610503264084 :=
    oddScaledBlock_join b1 block_96_192
  have b3 : oddScaledBlock 1000000000000 0 288 = 3813235504131 :=
    oddScaledBlock_join b2 block_192_288
  have b4 : oddScaledBlock 1000000000000 0 384 = 3957076430421 :=
    oddScaledBlock_join b3 block_288_384
  have b5 : oddScaledBlock 1000000000000 0 480 = 4068648155171 :=
    oddScaledBlock_join b4 block_384_480
  have b6 : oddScaledBlock 1000000000000 0 576 = 4159808905897 :=
    oddScaledBlock_join b5 block_480_576
  have b7 : oddScaledBlock 1000000000000 0 672 = 4236884229107 :=
    oddScaledBlock_join b6 block_576_672
  have b8 : oddScaledBlock 1000000000000 0 768 = 4303649914558 :=
    oddScaledBlock_join b7 block_672_768
  have b9 : oddScaledBlock 1000000000000 0 864 = 4362541424923 :=
    oddScaledBlock_join b8 block_768_864
  have b10 : oddScaledBlock 1000000000000 0 960 = 4415221677403 :=
    oddScaledBlock_join b9 block_864_960
  have b11 : oddScaledBlock 1000000000000 0 1056 = 4462876763334 :=
    oddScaledBlock_join b10 block_960_1056
  have b12 : oddScaledBlock 1000000000000 0 1152 = 4506382448794 :=
    oddScaledBlock_join b11 block_1056_1152
  have b13 : oddScaledBlock 1000000000000 0 1248 = 4546403800262 :=
    oddScaledBlock_join b12 block_1152_1248
  have b14 : oddScaledBlock 1000000000000 0 1344 = 4583457784449 :=
    oddScaledBlock_join b13 block_1248_1344
  have b15 : oddScaledBlock 1000000000000 0 1440 = 4617954218657 :=
    oddScaledBlock_join b14 block_1344_1440
  have b16 : oddScaledBlock 1000000000000 0 1536 = 4650223477965 :=
    oddScaledBlock_join b15 block_1440_1536
  have b17 : oddScaledBlock 1000000000000 0 1632 = 4680535787818 :=
    oddScaledBlock_join b16 block_1536_1632
  have b18 : oddScaledBlock 1000000000000 0 1728 = 4709114993846 :=
    oddScaledBlock_join b17 block_1632_1728
  have b19 : oddScaledBlock 1000000000000 0 1824 = 4736148603715 :=
    oddScaledBlock_join b18 block_1728_1824
  have b20 : oddScaledBlock 1000000000000 0 1860 = 4745920901495 :=
    oddScaledBlock_join b19 block_1824_1860
  exact b20

theorem harmonic_1860_lower :
    (4745920901495/1000000000000:ℝ) ≤ (oddHarmonic 1860:ℝ) := by
  exact oddScaledBlock_zero_lower (by norm_num) rounded_1860

end Subcubic.HarmonicCertificate
