import Goldbach.Rung7DeletionCosts
import Goldbach.PrimeTable100k

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung7
namespace Budget
open PrimeTable (blockPrefix)
open PrimeTable100k FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def squarePrimes : List ℕ := (blockPrefix sourceBlock 1000).filter (fun p => decide (31 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix1000_eq_filter : blockPrefix sourceBlock 1000 = (List.range' 0 100000).filter primeFlag := by
  exact prefix_eq_filter (by norm_num)

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 31 ≤ p ∧ p < 100000 ∧ p.Prime := by
  rw [squarePrimes,prefix1000_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 31 ≤ p ∧ p < 100000 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix1000_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem square_window_subset {N : ℕ} (hN : N ≤ 10000000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_thirty_one hd,?_,hp⟩
  have hle : q ≤ 100000 := by nlinarith
  have hne : q ≠ 100000 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(263523136+32950*(p : ℤ)^2)) (263523136*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (164749*scale*(263523136+(p : ℤ)^2)) (32805*263523136*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+32950/263523136) ((164749/32805 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263523136))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(32950/263523136 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (263523136+32950*(p : ℤ)^2) (by positivity : (0 : ℤ) < 263523136*(p : ℤ)^2))).2
  change (((263523136+32950*(p : ℤ)^2 : ℤ) : ℝ)/((263523136*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(32950/263523136 : ℝ) =
      (((263523136+32950*(p : ℤ)^2 : ℤ) : ℝ)/((263523136*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (164749/32805 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263523136) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (164749*(263523136+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 32805*263523136*(p : ℤ)^2))).2
  change (((164749*(263523136+(p : ℤ)^2) : ℤ) : ℝ)/((32805*263523136*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (164749/32805 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263523136) =
      (((164749*(263523136+(p : ℤ)^2) : ℤ) : ℝ)/((32805*263523136*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(164749*(263523136+(p : ℤ)^2)) = 164749*scale*(263523136+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/- Complete finite sums, kernel checked in blocks and assembled by induction. -/
private def squareBlockChunks : List (List (ℕ × ℤ)) := [
 [
  (15, 14587455371562),
  (21, 7235384547406),
  (16, 2581231044642),
  (16, 1333307097240),
  (17, 854189551994),
  (14, 462378647200),
  (16, 389294471380),
  (14, 253171235672),
  (15, 210716839444),
  (14, 156062620604),
  (16, 146252486972),
  (12, 92049586456),
  (15, 96919261482),
  (11, 61906077770),
  (17, 81141087622),
  (12, 50309181710),
  (15, 56298770978),
  (12, 39758523326),
  (12, 35603617520),
  (13, 34695832516),
  (14, 33901021412),
  (10, 22323213956),
  (15, 30294121960),
  (15, 27662926014),
  (10, 17184384212),
  (11, 17407714354),
  (15, 21866845948),
  (14, 19159689362),
  (12, 15329025114),
  (11, 13152369642),
  (12, 13445798356),
  (10, 10478050534),
  (11, 10929341874),
  (15, 14049434864),
  (11, 9674768714),
  (14, 11698557138),
  (13, 10302951432),
  (12, 9032439268),
  (11, 7877364454),
  (11, 7556067296),
  (15, 9779261748),
  (9, 5610475734),
  (16, 9514018312),
  (9, 5100468812),
  (11, 5994877398),
  (12, 6285710524),
  (12, 6030879964),
  (12, 5787048566),
  (8, 3728412168),
  (15, 6717720190)
 ],
 [
  (12, 5190394346),
  (11, 4586531786),
  (10, 4021697794),
  (10, 3887335950),
  (13, 4902156750),
  (13, 4747543246),
  (12, 4221664686),
  (10, 3424391866),
  (16, 5309882722),
  (7, 2256464204),
  (12, 3748155268),
  (11, 3342804706),
  (13, 3838329958),
  (15, 4309235422),
  (8, 2231811510),
  (11, 2986702246),
  (10, 2647896322),
  (12, 3104901486),
  (12, 3026319986),
  (13, 3193681768),
  (9, 2167787086),
  (10, 2348398722),
  (11, 2527204174),
  (9, 2020835888),
  (11, 2404608884),
  (15, 3213354602),
  (12, 2514248958),
  (10, 2055137626),
  (10, 2009397148),
  (10, 1975207832),
  (11, 2122101820),
  (10, 1894557440),
  (14, 2597339900),
  (9, 1638054594),
  (8, 1432954152),
  (12, 2106413392),
  (13, 2237657940),
  (11, 1864743768),
  (13, 2164789466),
  (9, 1470763684),
  (11, 1772062864),
  (12, 1896583282),
  (11, 1711071718),
  (11, 1682886918),
  (15, 2259414182),
  (7, 1039136410),
  (13, 1898577976),
  (11, 1580465190),
  (12, 1700952896),
  (9, 1258765304)
 ],
 [
  (11, 1511186986),
  (12, 1626952994),
  (10, 1336506570),
  (12, 1584415502),
  (10, 1299456856),
  (8, 1027113776),
  (12, 1521160534),
  (11, 1375563538),
  (10, 1232508788),
  (10, 1218461248),
  (10, 1202334136),
  (11, 1307733212),
  (10, 1173333114),
  (10, 1160496808),
  (11, 1260563104),
  (9, 1019961174),
  (8, 896031124),
  (9, 997940044),
  (12, 1317108180),
  (13, 1410519810),
  (9, 965844292),
  (11, 1169178280),
  (12, 1260541768),
  (9, 935585896),
  (13, 1337918184),
  (12, 1223092040),
  (12, 1211210478),
  (10, 998925880),
  (9, 890433468),
  (12, 1176727956),
  (11, 1069058632),
  (12, 1154420442),
  (9, 857776788),
  (10, 944730916),
  (11, 1029662372),
  (8, 742103914),
  (12, 1103186128),
  (12, 1094960888),
  (9, 814073832),
  (11, 987875408),
  (10, 889882680),
  (8, 705830620),
  (7, 613085628),
  (9, 782318024),
  (12, 1035599782),
  (12, 1026718206),
  (10, 849079420),
  (14, 1179834140),
  (12, 1003481968),
  (8, 664450120)
 ],
 [
  (9, 741849306),
  (12, 982528690),
  (12, 974903236),
  (12, 968964612),
  (11, 882045172),
  (8, 637112374),
  (13, 1028897874),
  (12, 942793000),
  (9, 702893118),
  (10, 776490772),
  (12, 924758256),
  (9, 689513696),
  (8, 609487498),
  (9, 681354674),
  (12, 902803060),
  (7, 523502646),
  (13, 966430914),
  (7, 517495312),
  (9, 661385388),
  (12, 877044366),
  (11, 799407184),
  (9, 650290448),
  (9, 646912322),
  (12, 857481996),
  (13, 923985946),
  (10, 706826196),
  (8, 562827924),
  (10, 699927586),
  (8, 557123492),
  (14, 970191416),
  (10, 689179662),
  (11, 754613394),
  (11, 751093732),
  (11, 747649976),
  (11, 744001508),
  (10, 673170414),
  (6, 401779846),
  (11, 733496212),
  (5, 331856760),
  (8, 528923160),
  (11, 723770292),
  (7, 458427006),
  (11, 717688852),
  (9, 584403170),
  (16, 1034784846),
  (11, 708306020),
  (7, 448665510),
  (10, 638681620),
  (10, 636119306),
  (12, 759958378)
 ],
 [
  (9, 568014094),
  (13, 817399106),
  (9, 563489694),
  (12, 748213192),
  (8, 497124800),
  (10, 619066226),
  (7, 431674300),
  (12, 737408910),
  (9, 550740516),
  (9, 549051070),
  (11, 668952512),
  (13, 787291350),
  (7, 422537512),
  (11, 661575526),
  (10, 599293766),
  (13, 776573354),
  (9, 536081452),
  (11, 652816220),
  (11, 650706248),
  (8, 471608218),
  (13, 764020744),
  (12, 703093948),
  (9, 525341894),
  (9, 523899418),
  (8, 464320774),
  (9, 520916022),
  (12, 692219296),
  (11, 632786344),
  (8, 458890442),
  (9, 514747790),
  (16, 912383466),
  (8, 454730446),
  (10, 566926802),
  (9, 508869276),
  (6, 338243888),
  (12, 674572744),
  (12, 672901628),
  (9, 503230404),
  (13, 724999216),
  (9, 500637242),
  (13, 721241556),
  (12, 664183296),
  (7, 386473058),
  (8, 440361622),
  (10, 549216280),
  (8, 438311100),
  (9, 491681542),
  (8, 435970090),
  (8, 435048658),
  (11, 596756366)
 ],
 [
  (8, 432935618),
  (11, 593936930),
  (7, 377157848),
  (12, 645110534),
  (10, 536292710),
  (8, 427900102),
  (12, 640673740),
  (10, 532599352),
  (8, 425184368),
  (12, 636390098),
  (8, 423390248),
  (11, 580862344),
  (11, 579597776),
  (10, 525766022),
  (10, 524731120),
  (8, 418876634),
  (10, 522401470),
  (11, 573844850),
  (12, 624541804),
  (10, 519417592),
  (10, 518389034),
  (8, 413972606),
  (10, 516298766),
  (5, 257672024),
  (10, 514483044),
  (8, 410824070),
  (9, 461218026),
  (14, 716103158),
  (9, 459672158),
  (11, 560712960),
  (11, 559624370),
  (7, 355556862),
  (9, 456273748),
  (7, 354314206),
  (11, 555807258),
  (12, 605185060),
  (14, 704977986),
  (10, 502680916),
  (9, 451689888),
  (8, 400893338),
  (9, 450251016),
  (11, 549304296),
  (10, 498614280),
  (11, 547498374),
  (9, 447338104),
  (10, 496119092),
  (8, 396320322),
  (7, 346248860),
  (10, 493870020),
  (7, 345191390)
 ],
 [
  (9, 443099052),
  (12, 590009146),
  (9, 441841408),
  (9, 441210016),
  (9, 440473648),
  (9, 439903072),
  (9, 439186826),
  (8, 389950588),
  (13, 632714426),
  (8, 388803236),
  (10, 485304276),
  (12, 581517234),
  (11, 532411640),
  (12, 579983336),
  (4, 193003732),
  (10, 482101150),
  (10, 481417268),
  (10, 480771542),
  (7, 336070412),
  (6, 287681520),
  (13, 622569410),
  (9, 430451130),
  (9, 429948340),
  (13, 620293738),
  (11, 524220078),
  (11, 523548022),
  (9, 427886058),
  (10, 474781078),
  (8, 379433640),
  (13, 615726654),
  (10, 473090060),
  (10, 472520886),
  (6, 283221594),
  (12, 565796316),
  (10, 470917420),
  (12, 564406256),
  (10, 469954658),
  (12, 563177330),
  (10, 468807274),
  (8, 374649706),
  (6, 280698780),
  (9, 420552988),
  (11, 513441382),
  (11, 512961282),
  (10, 465751954),
  (10, 465322450),
  (11, 511285460),
  (9, 417917278),
  (10, 463832648),
  (7, 324375078)
 ],
 [
  (10, 462845166),
  (9, 416251066),
  (9, 415772836),
  (9, 415392824),
  (9, 415017592),
  (13, 598819748),
  (4, 184085720),
  (7, 321799776),
  (12, 551168980),
  (10, 458821186),
  (10, 458449318),
  (8, 366417236),
  (10, 457564010),
  (9, 411459964),
  (9, 411002840),
  (11, 501933914),
  (10, 455888988),
  (12, 546585790),
  (9, 409583398),
  (11, 500224984),
  (10, 454340342),
  (8, 363109934),
  (7, 317499244),
  (12, 543796442),
  (8, 362193072),
  (15, 678582992),
  (10, 451985128),
  (5, 225786536),
  (10, 451239334),
  (9, 405740756),
  (6, 270313342),
  (9, 405109168),
  (10, 449789868),
  (10, 449470128),
  (6, 269452480),
  (7, 314100500),
  (12, 538062152),
  (11, 492875750),
  (9, 402929938),
  (10, 447371492),
  (8, 357599852),
  (12, 536027148),
  (9, 401748518),
  (12, 535222364),
  (7, 311990308),
  (9, 400857648),
  (8, 356044132),
  (11, 489191586),
  (12, 533264572),
  (8, 355251984)
 ],
 [
  (9, 399384332),
  (11, 487790832),
  (8, 354510094),
  (5, 221404966),
  (10, 442503748),
  (10, 442222072),
  (7, 309337696),
  (7, 309135712),
  (13, 573755130),
  (8, 352842730),
  (9, 396692148),
  (11, 484501488),
  (13, 572261724),
  (8, 351874512),
  (7, 307724362),
  (10, 439339210),
  (13, 570798948),
  (7, 307139484),
  (11, 482336984),
  (12, 525860362),
  (10, 437954786),
  (10, 437647490),
  (10, 437407608),
  (10, 437138532),
  (15, 655322596),
  (7, 305623482),
  (9, 392701358),
  (13, 566950972),
  (8, 348680060),
  (10, 435601494),
  (9, 391823702),
  (7, 304570618),
  (8, 347881842),
  (7, 304212590),
  (9, 390914220),
  (8, 347256886),
  (10, 433886334),
  (11, 476957266),
  (5, 216680272),
  (11, 476431114),
  (10, 432912952),
  (10, 432697882),
  (13, 562175102),
  (6, 259297776),
  (6, 259169894),
  (11, 474954718),
  (11, 474680662),
  (10, 431295406),
  (9, 387965014),
  (10, 430857688)
 ],
 [
  (6, 258384736),
  (11, 473454838),
  (7, 301116810),
  (10, 430003626),
  (8, 343820828),
  (10, 429546998),
  (9, 386391044),
  (7, 300392972),
  (11, 471824526),
  (7, 300084238),
  (9, 385637980),
  (10, 428287860),
  (7, 299669042),
  (9, 385129568),
  (10, 427684236),
  (9, 384747020),
  (11, 470025688),
  (8, 341694318),
  (11, 469617456),
  (6, 256028678),
  (7, 298554046),
  (10, 426346302),
  (9, 383506568),
  (10, 425949340),
  (8, 340614510),
  (12, 510695834),
  (9, 382847122),
  (11, 467728388),
  (8, 340027470),
  (11, 467327790),
  (7, 297254430),
  (10, 424461458),
  (7, 296992506),
  (8, 339290016),
  (12, 508708836),
  (9, 381379428),
  (9, 381228938),
  (10, 423386342),
  (11, 465563546),
  (6, 253829936),
  (10, 422916344),
  (12, 507275604),
  (9, 380309004),
  (9, 380144022),
  (11, 464449448),
  (8, 337650988),
  (10, 421894662),
  (9, 379551678),
  (10, 421581988),
  (10, 421401196)
 ],
 [
  (10, 421236020),
  (10, 421108818),
  (9, 378831782),
  (10, 420767654),
  (7, 294434380),
  (12, 504534672),
  (5, 210145678),
  (8, 336112348),
  (9, 377982510),
  (9, 377850342),
  (7, 293788016),
  (10, 419527240),
  (9, 377454702),
  (8, 335398066),
  (14, 586740354),
  (11, 460838974),
  (10, 418796046),
  (8, 334919690),
  (11, 460358676),
  (9, 376528686),
  (8, 334580558),
  (10, 418074226),
  (9, 376142624),
  (9, 376014030),
  (4, 167059212),
  (12, 501030514),
  (8, 333901180),
  (9, 375533288),
  (9, 375398424),
  (11, 458670060),
  (9, 375143010),
  (11, 458374582),
  (9, 374906822),
  (7, 291509170),
  (8, 333064632),
  (9, 374552318),
  (12, 499260276),
  (8, 332725074),
  (11, 457346614),
  (8, 332526220),
  (8, 332430786),
  (9, 373862552),
  (6, 249154094),
  (9, 373641330),
  (13, 539546252),
  (11, 456394750),
  (9, 373311108),
  (10, 414652852),
  (6, 248715502),
  (9, 372974088)
 ],
 [
  (9, 372868536),
  (7, 289933746),
  (10, 414072794),
  (10, 413933508),
  (6, 248288744),
  (7, 289594718),
  (14, 579014780),
  (8, 330769018),
  (12, 496031164),
  (10, 413243758),
  (9, 371801490),
  (9, 371707514),
  (9, 371604742),
  (7, 288937726),
  (11, 453933160),
  (12, 495076916),
  (8, 329953094),
  (10, 412342246),
  (11, 453450960),
  (13, 535750298),
  (8, 329594000),
  (11, 453086926),
  (10, 411792630),
  (10, 411679684),
  (6, 246943632),
  (8, 329177120),
  (9, 370226128),
  (12, 493516912),
  (9, 370048208),
  (8, 328848980),
  (10, 410952590),
  (11, 451930194),
  (8, 328615910),
  (10, 410644704),
  (10, 410558146),
  (7, 287312516),
  (10, 410345548),
  (9, 369220864),
  (3, 123038336),
  (12, 492068846),
  (12, 491946156),
  (10, 409860430),
  (10, 409770348),
  (10, 409647244),
  (11, 450525512),
  (7, 286632572),
  (12, 491251568),
  (10, 409278920),
  (5, 204592408),
  (7, 286361194)
 ],
 [
  (9, 368099546),
  (10, 408923032),
  (9, 367934152),
  (8, 326977722),
  (7, 286041776),
  (5, 204277962),
  (13, 531002582),
  (11, 449200926),
  (7, 285784714),
  (9, 367383414),
  (9, 367291330),
  (6, 244808666),
  (8, 326332866),
  (8, 326265204),
  (10, 407744444),
  (9, 366900840),
  (13, 529853912),
  (7, 285250402),
  (7, 285185520),
  (10, 407312822),
  (10, 407237482),
  (9, 366436488),
  (8, 325659460),
  (7, 284898340),
  (9, 366208390),
  (9, 366137316),
  (9, 366068516),
  (8, 325327430),
  (8, 325260754),
  (11, 447140580),
  (7, 284483462),
  (8, 325067944),
  (6, 243748646),
  (13, 528025490),
  (11, 446701878),
  (9, 365410302),
  (13, 527723924),
  (11, 446449536),
  (8, 324637044),
  (7, 284001880),
  (9, 365071676),
  (8, 324441442),
  (7, 283836464),
  (8, 324328134),
  (8, 324259384),
  (6, 243146456),
  (11, 445703668),
  (7, 283570580),
  (8, 324021698),
  (8, 323972164)
 ],
 [
  (10, 404886514),
  (12, 485778580),
  (8, 323789672),
  (8, 323732970),
  (9, 364141754),
  (12, 485423586),
  (10, 404452592),
  (10, 404393208),
  (10, 404312788),
  (9, 363813472),
  (8, 323332816),
  (9, 363693302),
  (4, 161611464),
  (9, 363565352),
  (9, 363504158),
  (10, 403826396),
  (7, 282633096),
  (10, 403694084),
  (9, 363258978),
  (9, 363203022),
  (9, 363143038),
  (11, 443764564),
  (10, 403361772),
  (7, 282300878),
  (13, 524192266),
  (10, 403159146),
  (7, 282170888),
  (11, 443331488),
  (9, 362673272),
  (12, 483481318),
  (7, 281981428),
  (6, 241668292),
  (9, 362447382),
  (6, 241585770),
  (9, 362318160),
  (9, 362274554),
  (8, 321963586),
  (10, 402399476),
  (9, 362096398),
  (7, 281598524),
  (8, 321778176),
  (10, 402151048),
  (8, 321679096),
  (8, 321624288),
  (14, 562754216),
  (3, 120571476),
  (6, 241105794),
  (7, 281255342),
  (10, 401737176),
  (7, 281172590)
 ],
 [
  (10, 401621528),
  (12, 481870100),
  (10, 401504180),
  (9, 361298974),
  (9, 361243246),
  (9, 361196020),
  (9, 361147598),
  (7, 280849824),
  (9, 361037780),
  (14, 561538236),
  (7, 280730452),
  (9, 360888632),
  (9, 360838110),
  (13, 521139856),
  (11, 440907480),
  (9, 360689128),
  (6, 240422220),
  (8, 320531538),
  (12, 480723320),
  (11, 440600574),
  (9, 360443116),
  (8, 320358662),
  (11, 440430362),
  (8, 320270328),
  (8, 320220584),
  (6, 240140140),
  (11, 440195498),
  (9, 360118608),
  (8, 320053874),
  (12, 480030940),
  (10, 399972972),
  (6, 239951914),
  (5, 199931068),
  (10, 399817972),
  (8, 319812208),
  (10, 399712026),
  (11, 439629934),
  (7, 279732050),
  (9, 359604974),
  (7, 279659530),
  (9, 359516480),
  (10, 399412654),
  (10, 399368310),
  (9, 359385600),
  (8, 319418122),
  (11, 439143790),
  (6, 239504312),
  (12, 478952416),
  (11, 438978702),
  (6, 239422382)
 ],
 [
  (8, 319188904),
  (8, 319143750),
  (10, 398890176),
  (10, 398838130),
  (6, 239281966),
  (12, 478498546),
  (10, 398699964),
  (12, 478382724),
  (5, 199302888),
  (10, 398554796),
  (8, 318810830),
  (7, 278931660),
  (10, 398424460),
  (7, 278863686),
  (9, 358498796),
  (9, 358462360),
  (9, 358419362),
  (7, 278737954),
  (9, 358342306),
  (8, 318491212),
  (9, 358262400),
  (7, 278615762),
  (12, 477574932),
  (9, 358141798),
  (9, 358100390),
  (13, 517204316),
  (10, 397804354),
  (11, 437542234),
  (8, 318175862),
  (7, 278371168),
  (7, 278348226),
  (11, 437350534),
  (7, 278287520),
  (7, 278263824),
  (8, 317973444),
  (11, 437169208),
  (7, 278169436),
  (9, 357607428),
  (10, 397302186),
  (7, 278084370),
  (5, 198610352),
  (11, 436899008),
  (8, 317712752),
  (12, 476518942),
  (7, 277943470),
  (7, 277912044),
  (14, 555771610),
  (3, 119080150),
  (13, 515977022),
  (11, 436546350)
 ],
 [
  (5, 198410992),
  (10, 396782972),
  (11, 436421338),
  (8, 317366160),
  (8, 317331604),
  (6, 237977220),
  (13, 515566786),
  (10, 396550740),
  (8, 317214872),
  (9, 356833136),
  (14, 555016924),
  (9, 356757902),
  (8, 317088468),
  (8, 317061102),
  (6, 237777178),
  (10, 396254040),
  (10, 396214546),
  (10, 396180288),
  (7, 277296516),
  (10, 396107068),
  (11, 435681884),
  (9, 356424382),
  (10, 395999652),
  (9, 356363032),
  (9, 356324188),
  (9, 356298372),
  (8, 316685826),
  (11, 435395010),
  (7, 277046050),
  (6, 237447664),
  (10, 395709542),
  (4, 158272668),
  (13, 514336618),
  (7, 276921872),
  (12, 474688804),
  (7, 276871222),
  (8, 316404398),
  (8, 316375476),
  (7, 276802940),
  (8, 316321972),
  (8, 316292884),
  (10, 395330080),
  (8, 316241366),
  (9, 355740166),
  (12, 474279762),
  (8, 316162614),
  (8, 316129634),
  (9, 355621024),
  (7, 276571150),
  (8, 316051516)
 ],
 [
  (10, 395032070),
  (8, 316002220),
  (9, 355475218),
  (8, 315950654),
  (9, 355414972),
  (8, 315898358),
  (11, 434327400),
  (7, 276367630),
  (9, 355301382),
  (6, 236847854),
  (7, 276300294),
  (11, 434149950),
  (12, 473577182),
  (11, 434077884),
  (8, 315669436),
  (10, 394556400),
  (5, 197260912),
  (8, 315596748),
  (7, 276125586),
  (9, 354989678),
  (7, 276083596),
  (10, 394374904),
  (10, 394340484),
  (6, 236589422),
  (9, 354856110),
  (13, 512528928),
  (12, 473065306),
  (9, 354773858),
  (8, 315329878),
  (9, 354719576),
  (8, 315285762),
  (4, 157630010),
  (7, 275832456),
  (7, 275812614),
  (8, 315187894),
  (5, 196978582),
  (9, 354536450),
  (8, 315117614),
  (13, 512036040),
  (7, 275689538),
  (11, 433197088),
  (8, 315033340),
  (10, 393760144),
  (9, 354353990),
  (8, 314961718),
  (12, 472408334),
  (11, 433009968),
  (6, 236166764),
  (10, 393589264),
  (9, 354205804)
 ],
 [
  (13, 511598690),
  (10, 393504136),
  (9, 354132250),
  (7, 275414232),
  (9, 354083986),
  (8, 314719946),
  (9, 354033708),
  (6, 236007380),
  (8, 314656230),
  (10, 393292184),
  (7, 275283114),
  (12, 471883542),
  (8, 314566698),
  (10, 393181792),
  (9, 353841466),
  (8, 314503684),
  (5, 196552878),
  (7, 275157042),
  (9, 353753194),
  (10, 393027756),
  (7, 275102990),
  (9, 353678922),
  (10, 392953538),
  (13, 510799822),
  (9, 353610760),
  (8, 314298960),
  (12, 471415862),
  (10, 392823466),
  (11, 432078802),
  (8, 314218200),
  (8, 314196482),
  (10, 392723912),
  (10, 392697114),
  (8, 314140902),
  (10, 392646262),
  (8, 314100970),
  (5, 196302642),
  (7, 274805300),
  (8, 314040654),
  (12, 471033934),
  (8, 314002916),
  (7, 274738456),
  (8, 313965890),
  (11, 431675458),
  (9, 353167246),
  (11, 431621476),
  (7, 274652796),
  (9, 353101144),
  (9, 353082938),
  (8, 313831520)
 ],
 [
  (10, 392264780),
  (9, 353019342),
  (12, 470663938),
  (7, 274537458),
  (11, 431391146),
  (9, 352934566),
  (6, 235279436),
  (12, 470526682),
  (9, 352873920),
  (10, 392058494),
  (8, 313629312),
  (7, 274406358),
  (10, 391989420),
  (6, 235181844),
  (12, 470332562),
  (7, 274344802),
  (6, 235139596),
  (12, 470251866),
  (7, 274300196),
  (9, 352649848),
  (7, 274271392),
  (10, 391790014),
  (5, 195884768),
  (10, 391744902),
  (7, 274207122),
  (11, 430873538),
  (7, 274178510),
  (6, 234994724),
  (11, 430802026),
  (8, 313293654),
  (7, 274119014),
  (5, 195788924),
  (9, 352398296),
  (9, 352378920),
  (11, 430662738),
  (8, 313192238),
  (7, 274028488),
  (8, 313160970),
  (12, 469711192),
  (11, 430547408),
  (8, 313108878),
  (11, 430503700),
  (8, 313075246),
  (8, 313057074),
  (7, 273913050),
  (9, 352154486),
  (8, 313010914),
  (10, 391244688),
  (10, 391223908),
  (8, 312962570)
 ]
]

private def squareBlockStats (b : ℕ) : ℕ × ℤ :=
  (squareBlockChunks.getD (b/50) []).getD (b%50) (0,0)

set_option maxRecDepth 30000 in

private theorem square_chunk_00 : ∀ j : Fin 10, 10*0+j.val < 1000 →
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*0+j.val)).1 ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*0+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10, 10*1+j.val < 1000 →
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*1+j.val)).1 ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*1+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10, 10*2+j.val < 1000 →
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*2+j.val)).1 ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*2+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10, 10*3+j.val < 1000 →
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*3+j.val)).1 ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*3+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10, 10*4+j.val < 1000 →
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*4+j.val)).1 ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*4+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10, 10*5+j.val < 1000 →
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*5+j.val)).1 ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*5+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10, 10*6+j.val < 1000 →
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*6+j.val)).1 ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*6+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10, 10*7+j.val < 1000 →
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*7+j.val)).1 ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*7+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10, 10*8+j.val < 1000 →
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*8+j.val)).1 ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*8+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10, 10*9+j.val < 1000 →
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*9+j.val)).1 ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*9+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10, 10*10+j.val < 1000 →
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*10+j.val)).1 ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*10+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10, 10*11+j.val < 1000 →
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*11+j.val)).1 ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*11+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10, 10*12+j.val < 1000 →
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*12+j.val)).1 ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*12+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10, 10*13+j.val < 1000 →
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*13+j.val)).1 ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*13+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10, 10*14+j.val < 1000 →
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*14+j.val)).1 ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*14+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10, 10*15+j.val < 1000 →
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*15+j.val)).1 ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*15+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10, 10*16+j.val < 1000 →
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*16+j.val)).1 ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*16+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10, 10*17+j.val < 1000 →
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*17+j.val)).1 ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*17+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_18 : ∀ j : Fin 10, 10*18+j.val < 1000 →
    ((sourceBlock (10*18+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*18+j.val)).1 ∧
    (((sourceBlock (10*18+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*18+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_19 : ∀ j : Fin 10, 10*19+j.val < 1000 →
    ((sourceBlock (10*19+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*19+j.val)).1 ∧
    (((sourceBlock (10*19+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*19+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_20 : ∀ j : Fin 10, 10*20+j.val < 1000 →
    ((sourceBlock (10*20+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*20+j.val)).1 ∧
    (((sourceBlock (10*20+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*20+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_21 : ∀ j : Fin 10, 10*21+j.val < 1000 →
    ((sourceBlock (10*21+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*21+j.val)).1 ∧
    (((sourceBlock (10*21+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*21+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_22 : ∀ j : Fin 10, 10*22+j.val < 1000 →
    ((sourceBlock (10*22+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*22+j.val)).1 ∧
    (((sourceBlock (10*22+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*22+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_23 : ∀ j : Fin 10, 10*23+j.val < 1000 →
    ((sourceBlock (10*23+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*23+j.val)).1 ∧
    (((sourceBlock (10*23+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*23+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_24 : ∀ j : Fin 10, 10*24+j.val < 1000 →
    ((sourceBlock (10*24+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*24+j.val)).1 ∧
    (((sourceBlock (10*24+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*24+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_25 : ∀ j : Fin 10, 10*25+j.val < 1000 →
    ((sourceBlock (10*25+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*25+j.val)).1 ∧
    (((sourceBlock (10*25+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*25+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_26 : ∀ j : Fin 10, 10*26+j.val < 1000 →
    ((sourceBlock (10*26+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*26+j.val)).1 ∧
    (((sourceBlock (10*26+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*26+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_27 : ∀ j : Fin 10, 10*27+j.val < 1000 →
    ((sourceBlock (10*27+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*27+j.val)).1 ∧
    (((sourceBlock (10*27+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*27+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_28 : ∀ j : Fin 10, 10*28+j.val < 1000 →
    ((sourceBlock (10*28+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*28+j.val)).1 ∧
    (((sourceBlock (10*28+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*28+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_29 : ∀ j : Fin 10, 10*29+j.val < 1000 →
    ((sourceBlock (10*29+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*29+j.val)).1 ∧
    (((sourceBlock (10*29+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*29+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_30 : ∀ j : Fin 10, 10*30+j.val < 1000 →
    ((sourceBlock (10*30+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*30+j.val)).1 ∧
    (((sourceBlock (10*30+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*30+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_31 : ∀ j : Fin 10, 10*31+j.val < 1000 →
    ((sourceBlock (10*31+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*31+j.val)).1 ∧
    (((sourceBlock (10*31+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*31+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_32 : ∀ j : Fin 10, 10*32+j.val < 1000 →
    ((sourceBlock (10*32+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*32+j.val)).1 ∧
    (((sourceBlock (10*32+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*32+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_33 : ∀ j : Fin 10, 10*33+j.val < 1000 →
    ((sourceBlock (10*33+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*33+j.val)).1 ∧
    (((sourceBlock (10*33+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*33+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_34 : ∀ j : Fin 10, 10*34+j.val < 1000 →
    ((sourceBlock (10*34+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*34+j.val)).1 ∧
    (((sourceBlock (10*34+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*34+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_35 : ∀ j : Fin 10, 10*35+j.val < 1000 →
    ((sourceBlock (10*35+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*35+j.val)).1 ∧
    (((sourceBlock (10*35+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*35+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_36 : ∀ j : Fin 10, 10*36+j.val < 1000 →
    ((sourceBlock (10*36+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*36+j.val)).1 ∧
    (((sourceBlock (10*36+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*36+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_37 : ∀ j : Fin 10, 10*37+j.val < 1000 →
    ((sourceBlock (10*37+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*37+j.val)).1 ∧
    (((sourceBlock (10*37+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*37+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_38 : ∀ j : Fin 10, 10*38+j.val < 1000 →
    ((sourceBlock (10*38+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*38+j.val)).1 ∧
    (((sourceBlock (10*38+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*38+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_39 : ∀ j : Fin 10, 10*39+j.val < 1000 →
    ((sourceBlock (10*39+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*39+j.val)).1 ∧
    (((sourceBlock (10*39+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*39+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_40 : ∀ j : Fin 10, 10*40+j.val < 1000 →
    ((sourceBlock (10*40+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*40+j.val)).1 ∧
    (((sourceBlock (10*40+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*40+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_41 : ∀ j : Fin 10, 10*41+j.val < 1000 →
    ((sourceBlock (10*41+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*41+j.val)).1 ∧
    (((sourceBlock (10*41+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*41+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_42 : ∀ j : Fin 10, 10*42+j.val < 1000 →
    ((sourceBlock (10*42+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*42+j.val)).1 ∧
    (((sourceBlock (10*42+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*42+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_43 : ∀ j : Fin 10, 10*43+j.val < 1000 →
    ((sourceBlock (10*43+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*43+j.val)).1 ∧
    (((sourceBlock (10*43+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*43+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_44 : ∀ j : Fin 10, 10*44+j.val < 1000 →
    ((sourceBlock (10*44+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*44+j.val)).1 ∧
    (((sourceBlock (10*44+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*44+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_45 : ∀ j : Fin 10, 10*45+j.val < 1000 →
    ((sourceBlock (10*45+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*45+j.val)).1 ∧
    (((sourceBlock (10*45+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*45+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_46 : ∀ j : Fin 10, 10*46+j.val < 1000 →
    ((sourceBlock (10*46+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*46+j.val)).1 ∧
    (((sourceBlock (10*46+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*46+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_47 : ∀ j : Fin 10, 10*47+j.val < 1000 →
    ((sourceBlock (10*47+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*47+j.val)).1 ∧
    (((sourceBlock (10*47+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*47+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_48 : ∀ j : Fin 10, 10*48+j.val < 1000 →
    ((sourceBlock (10*48+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*48+j.val)).1 ∧
    (((sourceBlock (10*48+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*48+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_49 : ∀ j : Fin 10, 10*49+j.val < 1000 →
    ((sourceBlock (10*49+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*49+j.val)).1 ∧
    (((sourceBlock (10*49+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*49+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_50 : ∀ j : Fin 10, 10*50+j.val < 1000 →
    ((sourceBlock (10*50+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*50+j.val)).1 ∧
    (((sourceBlock (10*50+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*50+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_51 : ∀ j : Fin 10, 10*51+j.val < 1000 →
    ((sourceBlock (10*51+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*51+j.val)).1 ∧
    (((sourceBlock (10*51+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*51+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_52 : ∀ j : Fin 10, 10*52+j.val < 1000 →
    ((sourceBlock (10*52+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*52+j.val)).1 ∧
    (((sourceBlock (10*52+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*52+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_53 : ∀ j : Fin 10, 10*53+j.val < 1000 →
    ((sourceBlock (10*53+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*53+j.val)).1 ∧
    (((sourceBlock (10*53+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*53+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_54 : ∀ j : Fin 10, 10*54+j.val < 1000 →
    ((sourceBlock (10*54+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*54+j.val)).1 ∧
    (((sourceBlock (10*54+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*54+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_55 : ∀ j : Fin 10, 10*55+j.val < 1000 →
    ((sourceBlock (10*55+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*55+j.val)).1 ∧
    (((sourceBlock (10*55+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*55+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_56 : ∀ j : Fin 10, 10*56+j.val < 1000 →
    ((sourceBlock (10*56+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*56+j.val)).1 ∧
    (((sourceBlock (10*56+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*56+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_57 : ∀ j : Fin 10, 10*57+j.val < 1000 →
    ((sourceBlock (10*57+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*57+j.val)).1 ∧
    (((sourceBlock (10*57+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*57+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_58 : ∀ j : Fin 10, 10*58+j.val < 1000 →
    ((sourceBlock (10*58+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*58+j.val)).1 ∧
    (((sourceBlock (10*58+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*58+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_59 : ∀ j : Fin 10, 10*59+j.val < 1000 →
    ((sourceBlock (10*59+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*59+j.val)).1 ∧
    (((sourceBlock (10*59+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*59+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_60 : ∀ j : Fin 10, 10*60+j.val < 1000 →
    ((sourceBlock (10*60+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*60+j.val)).1 ∧
    (((sourceBlock (10*60+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*60+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_61 : ∀ j : Fin 10, 10*61+j.val < 1000 →
    ((sourceBlock (10*61+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*61+j.val)).1 ∧
    (((sourceBlock (10*61+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*61+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_62 : ∀ j : Fin 10, 10*62+j.val < 1000 →
    ((sourceBlock (10*62+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*62+j.val)).1 ∧
    (((sourceBlock (10*62+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*62+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_63 : ∀ j : Fin 10, 10*63+j.val < 1000 →
    ((sourceBlock (10*63+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*63+j.val)).1 ∧
    (((sourceBlock (10*63+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*63+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_64 : ∀ j : Fin 10, 10*64+j.val < 1000 →
    ((sourceBlock (10*64+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*64+j.val)).1 ∧
    (((sourceBlock (10*64+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*64+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_65 : ∀ j : Fin 10, 10*65+j.val < 1000 →
    ((sourceBlock (10*65+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*65+j.val)).1 ∧
    (((sourceBlock (10*65+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*65+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_66 : ∀ j : Fin 10, 10*66+j.val < 1000 →
    ((sourceBlock (10*66+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*66+j.val)).1 ∧
    (((sourceBlock (10*66+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*66+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_67 : ∀ j : Fin 10, 10*67+j.val < 1000 →
    ((sourceBlock (10*67+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*67+j.val)).1 ∧
    (((sourceBlock (10*67+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*67+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_68 : ∀ j : Fin 10, 10*68+j.val < 1000 →
    ((sourceBlock (10*68+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*68+j.val)).1 ∧
    (((sourceBlock (10*68+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*68+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_69 : ∀ j : Fin 10, 10*69+j.val < 1000 →
    ((sourceBlock (10*69+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*69+j.val)).1 ∧
    (((sourceBlock (10*69+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*69+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_70 : ∀ j : Fin 10, 10*70+j.val < 1000 →
    ((sourceBlock (10*70+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*70+j.val)).1 ∧
    (((sourceBlock (10*70+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*70+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_71 : ∀ j : Fin 10, 10*71+j.val < 1000 →
    ((sourceBlock (10*71+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*71+j.val)).1 ∧
    (((sourceBlock (10*71+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*71+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_72 : ∀ j : Fin 10, 10*72+j.val < 1000 →
    ((sourceBlock (10*72+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*72+j.val)).1 ∧
    (((sourceBlock (10*72+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*72+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_73 : ∀ j : Fin 10, 10*73+j.val < 1000 →
    ((sourceBlock (10*73+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*73+j.val)).1 ∧
    (((sourceBlock (10*73+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*73+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_74 : ∀ j : Fin 10, 10*74+j.val < 1000 →
    ((sourceBlock (10*74+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*74+j.val)).1 ∧
    (((sourceBlock (10*74+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*74+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_75 : ∀ j : Fin 10, 10*75+j.val < 1000 →
    ((sourceBlock (10*75+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*75+j.val)).1 ∧
    (((sourceBlock (10*75+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*75+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_76 : ∀ j : Fin 10, 10*76+j.val < 1000 →
    ((sourceBlock (10*76+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*76+j.val)).1 ∧
    (((sourceBlock (10*76+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*76+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_77 : ∀ j : Fin 10, 10*77+j.val < 1000 →
    ((sourceBlock (10*77+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*77+j.val)).1 ∧
    (((sourceBlock (10*77+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*77+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_78 : ∀ j : Fin 10, 10*78+j.val < 1000 →
    ((sourceBlock (10*78+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*78+j.val)).1 ∧
    (((sourceBlock (10*78+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*78+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_79 : ∀ j : Fin 10, 10*79+j.val < 1000 →
    ((sourceBlock (10*79+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*79+j.val)).1 ∧
    (((sourceBlock (10*79+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*79+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_80 : ∀ j : Fin 10, 10*80+j.val < 1000 →
    ((sourceBlock (10*80+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*80+j.val)).1 ∧
    (((sourceBlock (10*80+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*80+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_81 : ∀ j : Fin 10, 10*81+j.val < 1000 →
    ((sourceBlock (10*81+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*81+j.val)).1 ∧
    (((sourceBlock (10*81+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*81+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_82 : ∀ j : Fin 10, 10*82+j.val < 1000 →
    ((sourceBlock (10*82+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*82+j.val)).1 ∧
    (((sourceBlock (10*82+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*82+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_83 : ∀ j : Fin 10, 10*83+j.val < 1000 →
    ((sourceBlock (10*83+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*83+j.val)).1 ∧
    (((sourceBlock (10*83+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*83+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_84 : ∀ j : Fin 10, 10*84+j.val < 1000 →
    ((sourceBlock (10*84+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*84+j.val)).1 ∧
    (((sourceBlock (10*84+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*84+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_85 : ∀ j : Fin 10, 10*85+j.val < 1000 →
    ((sourceBlock (10*85+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*85+j.val)).1 ∧
    (((sourceBlock (10*85+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*85+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_86 : ∀ j : Fin 10, 10*86+j.val < 1000 →
    ((sourceBlock (10*86+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*86+j.val)).1 ∧
    (((sourceBlock (10*86+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*86+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_87 : ∀ j : Fin 10, 10*87+j.val < 1000 →
    ((sourceBlock (10*87+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*87+j.val)).1 ∧
    (((sourceBlock (10*87+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*87+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_88 : ∀ j : Fin 10, 10*88+j.val < 1000 →
    ((sourceBlock (10*88+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*88+j.val)).1 ∧
    (((sourceBlock (10*88+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*88+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_89 : ∀ j : Fin 10, 10*89+j.val < 1000 →
    ((sourceBlock (10*89+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*89+j.val)).1 ∧
    (((sourceBlock (10*89+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*89+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_90 : ∀ j : Fin 10, 10*90+j.val < 1000 →
    ((sourceBlock (10*90+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*90+j.val)).1 ∧
    (((sourceBlock (10*90+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*90+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_91 : ∀ j : Fin 10, 10*91+j.val < 1000 →
    ((sourceBlock (10*91+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*91+j.val)).1 ∧
    (((sourceBlock (10*91+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*91+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_92 : ∀ j : Fin 10, 10*92+j.val < 1000 →
    ((sourceBlock (10*92+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*92+j.val)).1 ∧
    (((sourceBlock (10*92+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*92+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_93 : ∀ j : Fin 10, 10*93+j.val < 1000 →
    ((sourceBlock (10*93+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*93+j.val)).1 ∧
    (((sourceBlock (10*93+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*93+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_94 : ∀ j : Fin 10, 10*94+j.val < 1000 →
    ((sourceBlock (10*94+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*94+j.val)).1 ∧
    (((sourceBlock (10*94+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*94+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_95 : ∀ j : Fin 10, 10*95+j.val < 1000 →
    ((sourceBlock (10*95+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*95+j.val)).1 ∧
    (((sourceBlock (10*95+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*95+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_96 : ∀ j : Fin 10, 10*96+j.val < 1000 →
    ((sourceBlock (10*96+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*96+j.val)).1 ∧
    (((sourceBlock (10*96+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*96+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_97 : ∀ j : Fin 10, 10*97+j.val < 1000 →
    ((sourceBlock (10*97+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*97+j.val)).1 ∧
    (((sourceBlock (10*97+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*97+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_98 : ∀ j : Fin 10, 10*98+j.val < 1000 →
    ((sourceBlock (10*98+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*98+j.val)).1 ∧
    (((sourceBlock (10*98+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*98+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_99 : ∀ j : Fin 10, 10*99+j.val < 1000 →
    ((sourceBlock (10*99+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*99+j.val)).1 ∧
    (((sourceBlock (10*99+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*99+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 100) :
    ∀ j : Fin 10, 10*c+j.val < 1000 →
    ((sourceBlock (10*c+j.val)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (10*c+j.val)).1 ∧
    (((sourceBlock (10*c+j.val)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*c+j.val)).2 := by
  interval_cases c
  · exact square_chunk_00
  · exact square_chunk_01
  · exact square_chunk_02
  · exact square_chunk_03
  · exact square_chunk_04
  · exact square_chunk_05
  · exact square_chunk_06
  · exact square_chunk_07
  · exact square_chunk_08
  · exact square_chunk_09
  · exact square_chunk_10
  · exact square_chunk_11
  · exact square_chunk_12
  · exact square_chunk_13
  · exact square_chunk_14
  · exact square_chunk_15
  · exact square_chunk_16
  · exact square_chunk_17
  · exact square_chunk_18
  · exact square_chunk_19
  · exact square_chunk_20
  · exact square_chunk_21
  · exact square_chunk_22
  · exact square_chunk_23
  · exact square_chunk_24
  · exact square_chunk_25
  · exact square_chunk_26
  · exact square_chunk_27
  · exact square_chunk_28
  · exact square_chunk_29
  · exact square_chunk_30
  · exact square_chunk_31
  · exact square_chunk_32
  · exact square_chunk_33
  · exact square_chunk_34
  · exact square_chunk_35
  · exact square_chunk_36
  · exact square_chunk_37
  · exact square_chunk_38
  · exact square_chunk_39
  · exact square_chunk_40
  · exact square_chunk_41
  · exact square_chunk_42
  · exact square_chunk_43
  · exact square_chunk_44
  · exact square_chunk_45
  · exact square_chunk_46
  · exact square_chunk_47
  · exact square_chunk_48
  · exact square_chunk_49
  · exact square_chunk_50
  · exact square_chunk_51
  · exact square_chunk_52
  · exact square_chunk_53
  · exact square_chunk_54
  · exact square_chunk_55
  · exact square_chunk_56
  · exact square_chunk_57
  · exact square_chunk_58
  · exact square_chunk_59
  · exact square_chunk_60
  · exact square_chunk_61
  · exact square_chunk_62
  · exact square_chunk_63
  · exact square_chunk_64
  · exact square_chunk_65
  · exact square_chunk_66
  · exact square_chunk_67
  · exact square_chunk_68
  · exact square_chunk_69
  · exact square_chunk_70
  · exact square_chunk_71
  · exact square_chunk_72
  · exact square_chunk_73
  · exact square_chunk_74
  · exact square_chunk_75
  · exact square_chunk_76
  · exact square_chunk_77
  · exact square_chunk_78
  · exact square_chunk_79
  · exact square_chunk_80
  · exact square_chunk_81
  · exact square_chunk_82
  · exact square_chunk_83
  · exact square_chunk_84
  · exact square_chunk_85
  · exact square_chunk_86
  · exact square_chunk_87
  · exact square_chunk_88
  · exact square_chunk_89
  · exact square_chunk_90
  · exact square_chunk_91
  · exact square_chunk_92
  · exact square_chunk_93
  · exact square_chunk_94
  · exact square_chunk_95
  · exact square_chunk_96
  · exact square_chunk_97
  · exact square_chunk_98
  · exact square_chunk_99

private theorem square_block_certificate (b : ℕ) (hb : b < 1000) :
    ((sourceBlock (b)).filter (fun p => decide (31 ≤ p))).length = (squareBlockStats (b)).1 ∧
    (((sourceBlock (b)).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = (squareBlockStats (b)).2 := by
  have he : 10*(b/10)+b%10 = b := by omega
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩ (show 10*(b/10)+b%10 < 1000 from by omega)
  simpa only [he] using h

private theorem square_prefix_count (n : ℕ) (hn : n ≤ 1000) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (31 ≤ p))).length = ((List.range n).map (fun b => (squareBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.length_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).1]

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 9582 := by
  rw [squarePrimes, square_prefix_count 1000 (by omega)]
  decide +kernel

private theorem square_prefix_ticks (n : ℕ) (hn : n ≤ 1000) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (31 ≤ p))).map squareCostTicks).sum = ((List.range n).map (fun b => (squareBlockStats b).2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).2]

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 29689830894260 := by
  rw [squarePrimes, square_prefix_ticks 1000 (by omega)]
  decide +kernel



theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (3/100 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung7
end SourcePower
end Goldbach
