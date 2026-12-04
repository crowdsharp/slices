import Pass70ProductCheck
import Pass70Witness00
import Pass70Witness01
import Pass70Witness02
import Pass70Witness03
import Pass70Witness04
import Pass70Witness05
import Pass70Witness06
import Pass70Witness07
import Pass70Witness08
import Pass70Witness09
import Pass70Witness10
import Pass70Witness11
import Pass70Witness12
import Pass70Witness13
import Pass70Witness14
import Pass70Witness15
import Pass70Witness16
import Pass70Witness17
import Pass70Witness18
import Pass70Witness19
import Pass70Witness20
import Pass70Witness21
import Pass70Witness22
import Pass70Witness23
import Pass70Witness24
import Pass70Witness25
import Pass70Witness26
import Pass70Witness27
import Pass70Witness28
import Pass70Witness29
import Pass70Witness30
import Pass70Witness31

namespace TwinBrunSieve.Certificate70

private theorem bound000 : twinPrefix 139 ≤ (660927942321987:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes000 Witness.segment000 initial_prefix

private theorem bound001 : twinPrefix 317 ≤ (660459782433460:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes001 Witness.segment001 bound000

private theorem bound002 : twinPrefix 521 ≤ (660334973091078:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes002 Witness.segment002 bound001

private theorem bound003 : twinPrefix 733 ≤ (660280058061764:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes003 Witness.segment003 bound002

private theorem bound004 : twinPrefix 953 ≤ (660249870242907:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes004 Witness.segment004 bound003

private theorem bound005 : twinPrefix 1181 ≤ (660231054906376:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes005 Witness.segment005 bound004

private theorem bound006 : twinPrefix 1429 ≤ (660218421860543:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes006 Witness.segment006 bound005

private theorem bound007 : twinPrefix 1627 ≤ (660209373842500:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes007 Witness.segment007 bound006

private theorem bound008 : twinPrefix 1889 ≤ (660202584227522:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes008 Witness.segment008 bound007

private theorem bound009 : twinPrefix 2137 ≤ (660197406255048:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes009 Witness.segment009 bound008

private theorem bound010 : twinPrefix 2383 ≤ (660193303363236:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes010 Witness.segment010 bound009

private theorem bound011 : twinPrefix 2663 ≤ (660189975019302:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes011 Witness.segment011 bound010

private theorem bound012 : twinPrefix 2887 ≤ (660187209140178:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes012 Witness.segment012 bound011

private theorem bound013 : twinPrefix 3181 ≤ (660184904496685:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes013 Witness.segment013 bound012

private theorem bound014 : twinPrefix 3449 ≤ (660182971752794:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes014 Witness.segment014 bound013

private theorem bound015 : twinPrefix 3677 ≤ (660181305819240:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes015 Witness.segment015 bound014

private theorem bound016 : twinPrefix 3931 ≤ (660179853662042:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes016 Witness.segment016 bound015

private theorem bound017 : twinPrefix 4219 ≤ (660178584501944:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes017 Witness.segment017 bound016

private theorem bound018 : twinPrefix 4493 ≤ (660177468419855:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes018 Witness.segment018 bound017

private theorem bound019 : twinPrefix 4783 ≤ (660176483270379:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes019 Witness.segment019 bound018

private theorem bound020 : twinPrefix 5023 ≤ (660175607606758:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes020 Witness.segment020 bound019

private theorem bound021 : twinPrefix 5333 ≤ (660174820947932:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes021 Witness.segment021 bound020

private theorem bound022 : twinPrefix 5591 ≤ (660174114532729:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes022 Witness.segment022 bound021

private theorem bound023 : twinPrefix 5857 ≤ (660173472683736:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes023 Witness.segment023 bound022

private theorem bound024 : twinPrefix 6151 ≤ (660172887604360:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes024 Witness.segment024 bound023

private theorem bound025 : twinPrefix 6397 ≤ (660172352987100:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes025 Witness.segment025 bound024

private theorem bound026 : twinPrefix 6709 ≤ (660171864390015:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes026 Witness.segment026 bound025

private theorem bound027 : twinPrefix 6983 ≤ (660171415106475:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes027 Witness.segment027 bound026

private theorem bound028 : twinPrefix 7297 ≤ (660171000212451:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes028 Witness.segment028 bound027

private theorem bound029 : twinPrefix 7577 ≤ (660170620116652:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes029 Witness.segment029 bound028

private theorem bound030 : twinPrefix 7873 ≤ (660170265284577:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes030 Witness.segment030 bound029

private theorem bound031 : twinPrefix 8171 ≤ (660169936846569:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes031 Witness.segment031 bound030

private theorem bound032 : twinPrefix 8461 ≤ (660169631370933:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes032 Witness.segment032 bound031

private theorem bound033 : twinPrefix 8741 ≤ (660169347166561:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes033 Witness.segment033 bound032

private theorem bound034 : twinPrefix 9029 ≤ (660169079655756:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes034 Witness.segment034 bound033

private theorem bound035 : twinPrefix 9323 ≤ (660168829014346:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes035 Witness.segment035 bound034

private theorem bound036 : twinPrefix 9613 ≤ (660168592727292:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes036 Witness.segment036 bound035

private theorem bound037 : twinPrefix 9871 ≤ (660168370221390:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes037 Witness.segment037 bound036

private theorem bound038 : twinPrefix 10177 ≤ (660168160561430:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes038 Witness.segment038 bound037

private theorem bound039 : twinPrefix 10477 ≤ (660167962565492:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes039 Witness.segment039 bound038

private theorem bound040 : twinPrefix 10789 ≤ (660167775958715:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes040 Witness.segment040 bound039

private theorem bound041 : twinPrefix 11113 ≤ (660167599955485:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes041 Witness.segment041 bound040

private theorem bound042 : twinPrefix 11423 ≤ (660167433454406:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes042 Witness.segment042 bound041

private theorem bound043 : twinPrefix 11777 ≤ (660167276135120:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes043 Witness.segment043 bound042

private theorem bound044 : twinPrefix 12041 ≤ (660167126933243:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes044 Witness.segment044 bound043

private theorem bound045 : twinPrefix 12343 ≤ (660166984774539:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes045 Witness.segment045 bound044

private theorem bound046 : twinPrefix 12611 ≤ (660166849186767:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes046 Witness.segment046 bound045

private theorem bound047 : twinPrefix 12917 ≤ (660166719465306:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes047 Witness.segment047 bound046

private theorem bound048 : twinPrefix 13187 ≤ (660166595522762:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes048 Witness.segment048 bound047

private theorem bound049 : twinPrefix 13523 ≤ (660166477285680:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes049 Witness.segment049 bound048

private theorem bound050 : twinPrefix 13829 ≤ (660166364492027:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes050 Witness.segment050 bound049

private theorem bound051 : twinPrefix 14153 ≤ (660166256410406:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes051 Witness.segment051 bound050

private theorem bound052 : twinPrefix 14489 ≤ (660166153619627:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes052 Witness.segment052 bound051

private theorem bound053 : twinPrefix 14767 ≤ (660166055039965:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes053 Witness.segment053 bound052

private theorem bound054 : twinPrefix 15083 ≤ (660165960104846:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes054 Witness.segment054 bound053

private theorem bound055 : twinPrefix 15359 ≤ (660165868997735:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes055 Witness.segment055 bound054

private theorem bound056 : twinPrefix 15649 ≤ (660165781155696:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes056 Witness.segment056 bound055

private theorem bound057 : twinPrefix 15937 ≤ (660165696514097:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes057 Witness.segment057 bound056

private theorem bound058 : twinPrefix 16267 ≤ (660165615137233:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes058 Witness.segment058 bound057

private theorem bound059 : twinPrefix 16619 ≤ (660165537071219:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes059 Witness.segment059 bound058

private theorem bound060 : twinPrefix 16937 ≤ (660165462051028:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes060 Witness.segment060 bound059

private theorem bound061 : twinPrefix 17257 ≤ (660165389763581:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes061 Witness.segment061 bound060

private theorem bound062 : twinPrefix 17551 ≤ (660165320079619:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes062 Witness.segment062 bound061

private theorem bound063 : twinPrefix 17891 ≤ (660165252779800:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes063 Witness.segment063 bound062

private theorem bound064 : twinPrefix 18169 ≤ (660165187775753:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes064 Witness.segment064 bound063

private theorem bound065 : twinPrefix 18451 ≤ (660165124784073:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes065 Witness.segment065 bound064

private theorem bound066 : twinPrefix 18803 ≤ (660165063948550:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes066 Witness.segment066 bound065

private theorem bound067 : twinPrefix 19211 ≤ (660165005613537:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes067 Witness.segment067 bound066

private theorem bound068 : twinPrefix 19477 ≤ (660164949254194:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes068 Witness.segment068 bound067

private theorem bound069 : twinPrefix 19813 ≤ (660164894528330:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes069 Witness.segment069 bound068

private theorem bound070 : twinPrefix 20113 ≤ (660164841556835:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes070 Witness.segment070 bound069

private theorem bound071 : twinPrefix 20407 ≤ (660164790102157:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes071 Witness.segment071 bound070

private theorem bound072 : twinPrefix 20753 ≤ (660164740289806:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes072 Witness.segment072 bound071

private theorem bound073 : twinPrefix 21067 ≤ (660164692046311:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes073 Witness.segment073 bound072

private theorem bound074 : twinPrefix 21397 ≤ (660164645216585:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes074 Witness.segment074 bound073

private theorem bound075 : twinPrefix 21683 ≤ (660164599711740:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes075 Witness.segment075 bound074

private theorem bound076 : twinPrefix 22013 ≤ (660164555463339:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes076 Witness.segment076 bound075

private theorem bound077 : twinPrefix 22291 ≤ (660164512403601:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes077 Witness.segment077 bound076

private theorem bound078 : twinPrefix 22643 ≤ (660164470608306:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes078 Witness.segment078 bound077

private theorem bound079 : twinPrefix 22963 ≤ (660164429964294:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes079 Witness.segment079 bound078

private theorem bound080 : twinPrefix 23269 ≤ (660164390387181:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes080 Witness.segment080 bound079

private theorem bound081 : twinPrefix 23603 ≤ (660164351954835:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes081 Witness.segment081 bound080

private theorem bound082 : twinPrefix 23893 ≤ (660164314513180:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes082 Witness.segment082 bound081

private theorem bound083 : twinPrefix 24169 ≤ (660164277951195:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes083 Witness.segment083 bound082

private theorem bound084 : twinPrefix 24533 ≤ (660164242356893:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes084 Witness.segment084 bound083

private theorem bound085 : twinPrefix 24919 ≤ (660164207851081:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes085 Witness.segment085 bound084

private theorem bound086 : twinPrefix 25247 ≤ (660164174294913:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes086 Witness.segment086 bound085

private theorem bound087 : twinPrefix 25589 ≤ (660164141603452:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes087 Witness.segment087 bound086

private theorem bound088 : twinPrefix 25913 ≤ (660164109727656:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes088 Witness.segment088 bound087

private theorem bound089 : twinPrefix 26227 ≤ (660164078636206:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes089 Witness.segment089 bound088

private theorem bound090 : twinPrefix 26557 ≤ (660164048283179:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes090 Witness.segment090 bound089

private theorem bound091 : twinPrefix 26861 ≤ (660164018680171:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes091 Witness.segment091 bound090

private theorem bound092 : twinPrefix 27191 ≤ (660163989726667:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes092 Witness.segment092 bound091

private theorem bound093 : twinPrefix 27551 ≤ (660163961550247:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes093 Witness.segment093 bound092

private theorem bound094 : twinPrefix 27851 ≤ (660163934081597:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes094 Witness.segment094 bound093

private theorem bound095 : twinPrefix 28201 ≤ (660163907196164:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes095 Witness.segment095 bound094

private theorem bound096 : twinPrefix 28549 ≤ (660163880990345:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes096 Witness.segment096 bound095

private theorem bound097 : twinPrefix 28813 ≤ (660163855296563:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes097 Witness.segment097 bound096

private theorem bound098 : twinPrefix 29167 ≤ (660163830167602:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes098 Witness.segment098 bound097

private theorem bound099 : twinPrefix 29473 ≤ (660163805595029:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes099 Witness.segment099 bound098

private theorem bound100 : twinPrefix 29863 ≤ (660163781598136:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes100 Witness.segment100 bound099

private theorem bound101 : twinPrefix 30197 ≤ (660163758191520:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes101 Witness.segment101 bound100

private theorem bound102 : twinPrefix 30553 ≤ (660163735297114:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes102 Witness.segment102 bound101

private theorem bound103 : twinPrefix 30871 ≤ (660163712926572:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes103 Witness.segment103 bound102

private theorem bound104 : twinPrefix 31193 ≤ (660163691022786:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes104 Witness.segment104 bound103

private theorem bound105 : twinPrefix 31541 ≤ (660163669539549:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes105 Witness.segment105 bound104

private theorem bound106 : twinPrefix 31891 ≤ (660163648534023:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes106 Witness.segment106 bound105

private theorem bound107 : twinPrefix 32237 ≤ (660163628014066:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes107 Witness.segment107 bound106

private theorem bound108 : twinPrefix 32531 ≤ (660163607869116:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes108 Witness.segment108 bound107

private theorem bound109 : twinPrefix 32839 ≤ (660163588091809:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes109 Witness.segment109 bound108

private theorem bound110 : twinPrefix 33161 ≤ (660163568703633:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes110 Witness.segment110 bound109

private theorem bound111 : twinPrefix 33493 ≤ (660163549694646:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes111 Witness.segment111 bound110

private theorem bound112 : twinPrefix 33773 ≤ (660163531024404:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes112 Witness.segment112 bound111

private theorem bound113 : twinPrefix 34157 ≤ (660163512705217:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes113 Witness.segment113 bound112

private theorem bound114 : twinPrefix 34471 ≤ (660163494763902:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes114 Witness.segment114 bound113

private theorem bound115 : twinPrefix 34763 ≤ (660163477141128:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes115 Witness.segment115 bound114

private theorem bound116 : twinPrefix 35129 ≤ (660163459864922:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes116 Witness.segment116 bound115

private theorem bound117 : twinPrefix 35491 ≤ (660163442925045:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes117 Witness.segment117 bound116

private theorem bound118 : twinPrefix 35863 ≤ (660163426325458:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes118 Witness.segment118 bound117

private theorem bound119 : twinPrefix 36191 ≤ (660163410046145:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes119 Witness.segment119 bound118

private theorem bound120 : twinPrefix 36541 ≤ (660163394079137:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes120 Witness.segment120 bound119

private theorem bound121 : twinPrefix 36833 ≤ (660163378387023:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes121 Witness.segment121 bound120

private theorem bound122 : twinPrefix 37171 ≤ (660163362948205:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes122 Witness.segment122 bound121

private theorem bound123 : twinPrefix 37507 ≤ (660163347800351:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes123 Witness.segment123 bound122

private theorem bound124 : twinPrefix 37847 ≤ (660163332898905:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes124 Witness.segment124 bound123

private theorem bound125 : twinPrefix 38219 ≤ (660163318295299:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes125 Witness.segment125 bound124

private theorem bound126 : twinPrefix 38603 ≤ (660163303965943:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes126 Witness.segment126 bound125

private theorem bound127 : twinPrefix 38903 ≤ (660163289893929:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes127 Witness.segment127 bound126

private theorem bound128 : twinPrefix 39227 ≤ (660163276057305:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes128 Witness.segment128 bound127

private theorem bound129 : twinPrefix 39563 ≤ (660163262441300:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes129 Witness.segment129 bound128

private theorem bound130 : twinPrefix 39883 ≤ (660163249068407:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes130 Witness.segment130 bound129

private theorem bound131 : twinPrefix 40237 ≤ (660163235912937:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes131 Witness.segment131 bound130

private theorem bound132 : twinPrefix 40627 ≤ (660163223003249:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes132 Witness.segment132 bound131

private theorem bound133 : twinPrefix 40973 ≤ (660163210324125:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes133 Witness.segment133 bound132

private theorem bound134 : twinPrefix 41269 ≤ (660163197844747:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes134 Witness.segment134 bound133

private theorem bound135 : twinPrefix 41621 ≤ (660163185563020:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes135 Witness.segment135 bound134

private theorem bound136 : twinPrefix 41953 ≤ (660163173469485:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes136 Witness.segment136 bound135

private theorem bound137 : twinPrefix 42257 ≤ (660163161552487:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes137 Witness.segment137 bound136

private theorem bound138 : twinPrefix 42557 ≤ (660163149805865:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes138 Witness.segment138 bound137

private theorem bound139 : twinPrefix 42859 ≤ (660163138229256:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes139 Witness.segment139 bound138

private theorem bound140 : twinPrefix 43237 ≤ (660163126828785:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes140 Witness.segment140 bound139

private theorem bound141 : twinPrefix 43627 ≤ (660163115641614:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes141 Witness.segment141 bound140

private theorem bound142 : twinPrefix 43991 ≤ (660163104638817:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes142 Witness.segment142 bound141

private theorem bound143 : twinPrefix 44279 ≤ (660163093797256:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes143 Witness.segment143 bound142

private theorem bound144 : twinPrefix 44651 ≤ (660163083128331:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes144 Witness.segment144 bound143

private theorem bound145 : twinPrefix 44983 ≤ (660163072615025:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes145 Witness.segment145 bound144

private theorem bound146 : twinPrefix 45343 ≤ (660163062270341:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes146 Witness.segment146 bound145

private theorem bound147 : twinPrefix 45737 ≤ (660163052088755:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes147 Witness.segment147 bound146

private theorem bound148 : twinPrefix 46099 ≤ (660163042069945:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes148 Witness.segment148 bound147

private theorem bound149 : twinPrefix 46457 ≤ (660163032207775:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes149 Witness.segment149 bound148

private theorem bound150 : twinPrefix 46771 ≤ (660163022490057:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes150 Witness.segment150 bound149

private theorem bound151 : twinPrefix 47149 ≤ (660163012918899:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes151 Witness.segment151 bound150

private theorem bound152 : twinPrefix 47513 ≤ (660163003496823:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes152 Witness.segment152 bound151

private theorem bound153 : twinPrefix 47819 ≤ (660162994200981:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes153 Witness.segment153 bound152

private theorem bound154 : twinPrefix 48193 ≤ (660162985036295:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes154 Witness.segment154 bound153

private theorem bound155 : twinPrefix 48539 ≤ (660162976013481:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes155 Witness.segment155 bound154

private theorem bound156 : twinPrefix 48869 ≤ (660162967113144:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes156 Witness.segment156 bound155

private theorem bound157 : twinPrefix 49201 ≤ (660162958333958:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes157 Witness.segment157 bound156

private theorem bound158 : twinPrefix 49537 ≤ (660162949670899:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes158 Witness.segment158 bound157

private theorem bound159 : twinPrefix 49877 ≤ (660162941124968:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes159 Witness.segment159 bound158

private theorem bound160 : twinPrefix 50207 ≤ (660162932690603:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes160 Witness.segment160 bound159

private theorem bound161 : twinPrefix 50551 ≤ (660162924369485:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes161 Witness.segment161 bound160

private theorem bound162 : twinPrefix 50957 ≤ (660162916173452:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes162 Witness.segment162 bound161

private theorem bound163 : twinPrefix 51329 ≤ (660162908097338:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes163 Witness.segment163 bound162

private theorem bound164 : twinPrefix 51607 ≤ (660162900122391:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes164 Witness.segment164 bound163

private theorem bound165 : twinPrefix 51941 ≤ (660162892243140:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes165 Witness.segment165 bound164

private theorem bound166 : twinPrefix 52291 ≤ (660162884468133:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes166 Witness.segment166 bound165

private theorem bound167 : twinPrefix 52691 ≤ (660162876804280:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes167 Witness.segment167 bound166

private theorem bound168 : twinPrefix 53017 ≤ (660162869243046:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes168 Witness.segment168 bound167

private theorem bound169 : twinPrefix 53359 ≤ (660162861776238:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes169 Witness.segment169 bound168

private theorem bound170 : twinPrefix 53717 ≤ (660162854409508:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes170 Witness.segment170 bound169

private theorem bound171 : twinPrefix 54059 ≤ (660162847135872:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes171 Witness.segment171 bound170

private theorem bound172 : twinPrefix 54421 ≤ (660162839963270:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes172 Witness.segment172 bound171

private theorem bound173 : twinPrefix 54751 ≤ (660162832872721:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes173 Witness.segment173 bound172

private theorem bound174 : twinPrefix 55117 ≤ (660162825875366:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes174 Witness.segment174 bound173

private theorem bound175 : twinPrefix 55511 ≤ (660162818971384:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes175 Witness.segment175 bound174

private theorem bound176 : twinPrefix 55823 ≤ (660162812158748:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes176 Witness.segment176 bound175

private theorem bound177 : twinPrefix 56167 ≤ (660162805419997:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes177 Witness.segment177 bound176

private theorem bound178 : twinPrefix 56503 ≤ (660162798767378:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes178 Witness.segment178 bound177

private theorem bound179 : twinPrefix 56821 ≤ (660162792189125:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes179 Witness.segment179 bound178

private theorem bound180 : twinPrefix 57139 ≤ (660162785682992:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes180 Witness.segment180 bound179

private theorem bound181 : twinPrefix 57487 ≤ (660162779247976:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes181 Witness.segment181 bound180

private theorem bound182 : twinPrefix 57809 ≤ (660162772895970:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes182 Witness.segment182 bound181

private theorem bound183 : twinPrefix 58169 ≤ (660162766616381:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes183 Witness.segment183 bound182

private theorem bound184 : twinPrefix 58481 ≤ (660162760407064:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes184 Witness.segment184 bound183

private theorem bound185 : twinPrefix 58909 ≤ (660162754276516:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes185 Witness.segment185 bound184

private theorem bound186 : twinPrefix 59207 ≤ (660162748219501:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes186 Witness.segment186 bound185

private theorem bound187 : twinPrefix 59513 ≤ (660162742225731:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes187 Witness.segment187 bound186

private theorem bound188 : twinPrefix 59887 ≤ (660162736298430:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes188 Witness.segment188 bound187

private theorem bound189 : twinPrefix 60259 ≤ (660162730448133:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes189 Witness.segment189 bound188

private theorem bound190 : twinPrefix 60649 ≤ (660162724671443:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes190 Witness.segment190 bound189

private theorem bound191 : twinPrefix 61001 ≤ (660162718960841:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes191 Witness.segment191 bound190

private theorem bound192 : twinPrefix 61409 ≤ (660162713323565:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes192 Witness.segment192 bound191

private theorem bound193 : twinPrefix 61717 ≤ (660162707751645:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes193 Witness.segment193 bound192

private theorem bound194 : twinPrefix 62099 ≤ (660162702243181:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes194 Witness.segment194 bound193

private theorem bound195 : twinPrefix 62483 ≤ (660162696798156:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes195 Witness.segment195 bound194

private theorem bound196 : twinPrefix 62861 ≤ (660162691418953:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes196 Witness.segment196 bound195

private theorem bound197 : twinPrefix 63247 ≤ (660162686103956:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes197 Witness.segment197 bound196

private theorem bound198 : twinPrefix 63559 ≤ (660162680849953:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes198 Witness.segment198 bound197

private theorem bound199 : twinPrefix 63839 ≤ (660162675643087:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes199 Witness.segment199 bound198

private theorem bound200 : twinPrefix 64237 ≤ (660162670493144:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes200 Witness.segment200 bound199

private theorem bound201 : twinPrefix 64661 ≤ (660162665409974:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes201 Witness.segment201 bound200

private theorem bound202 : twinPrefix 65033 ≤ (660162660387884:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes202 Witness.segment202 bound201

private theorem bound203 : twinPrefix 65381 ≤ (660162655419097:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes203 Witness.segment203 bound202

private theorem bound204 : twinPrefix 65699 ≤ (660162650502189:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes204 Witness.segment204 bound203

private theorem bound205 : twinPrefix 66041 ≤ (660162645631793:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes205 Witness.segment205 bound204

private theorem bound206 : twinPrefix 66457 ≤ (660162640818662:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes206 Witness.segment206 bound205

private theorem bound207 : twinPrefix 66809 ≤ (660162636060358:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes207 Witness.segment207 bound206

private theorem bound208 : twinPrefix 67153 ≤ (660162631352472:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes208 Witness.segment208 bound207

private theorem bound209 : twinPrefix 67481 ≤ (660162626690783:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes209 Witness.segment209 bound208

private theorem bound210 : twinPrefix 67801 ≤ (660162622073673:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes210 Witness.segment210 bound209

private theorem bound211 : twinPrefix 68161 ≤ (660162617502051:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes211 Witness.segment211 bound210

private theorem bound212 : twinPrefix 68567 ≤ (660162612984728:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes212 Witness.segment212 bound211

private theorem bound213 : twinPrefix 68917 ≤ (660162608516899:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes213 Witness.segment213 bound212

private theorem bound214 : twinPrefix 69317 ≤ (660162604096514:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes214 Witness.segment214 bound213

private theorem bound215 : twinPrefix 69739 ≤ (660162599724799:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes215 Witness.segment215 bound214

private theorem bound216 : twinPrefix 70111 ≤ (660162595404629:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes216 Witness.segment216 bound215

private theorem bound217 : twinPrefix 70429 ≤ (660162591124414:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes217 Witness.segment217 bound216

private theorem bound218 : twinPrefix 70793 ≤ (660162586886142:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes218 Witness.segment218 bound217

private theorem bound219 : twinPrefix 71129 ≤ (660162582690567:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes219 Witness.segment219 bound218

private theorem bound220 : twinPrefix 71419 ≤ (660162578533681:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes220 Witness.segment220 bound219

private theorem bound221 : twinPrefix 71807 ≤ (660162574413490:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes221 Witness.segment221 bound220

private theorem bound222 : twinPrefix 72101 ≤ (660162570333341:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes222 Witness.segment222 bound221

private theorem bound223 : twinPrefix 72481 ≤ (660162566290666:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes223 Witness.segment223 bound222

private theorem bound224 : twinPrefix 72869 ≤ (660162562290288:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes224 Witness.segment224 bound223

private theorem bound225 : twinPrefix 73189 ≤ (660162558326659:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes225 Witness.segment225 bound224

private theorem bound226 : twinPrefix 73589 ≤ (660162554407349:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes226 Witness.segment226 bound225

private theorem bound227 : twinPrefix 73951 ≤ (660162550524776:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes227 Witness.segment227 bound226

private theorem bound228 : twinPrefix 74297 ≤ (660162546681467:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes228 Witness.segment228 bound227

private theorem bound229 : twinPrefix 74653 ≤ (660162542872756:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes229 Witness.segment229 bound228

private theorem bound230 : twinPrefix 75011 ≤ (660162539099388:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes230 Witness.segment230 bound229

private theorem bound231 : twinPrefix 75367 ≤ (660162535363448:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes231 Witness.segment231 bound230

private theorem bound232 : twinPrefix 75703 ≤ (660162531661668:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes232 Witness.segment232 bound231

private theorem bound233 : twinPrefix 76081 ≤ (660162527993389:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes233 Witness.segment233 bound232

private theorem bound234 : twinPrefix 76471 ≤ (660162524362084:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes234 Witness.segment234 bound233

private theorem bound235 : twinPrefix 76831 ≤ (660162520766290:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes235 Witness.segment235 bound234

private theorem bound236 : twinPrefix 77237 ≤ (660162517205967:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes236 Witness.segment236 bound235

private theorem bound237 : twinPrefix 77543 ≤ (660162513678041:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes237 Witness.segment237 bound236

private theorem bound238 : twinPrefix 77839 ≤ (660162510176994:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes238 Witness.segment238 bound237

private theorem bound239 : twinPrefix 78229 ≤ (660162506708945:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes239 Witness.segment239 bound238

private theorem bound240 : twinPrefix 78607 ≤ (660162503274913:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes240 Witness.segment240 bound239

private theorem bound241 : twinPrefix 78989 ≤ (660162499873615:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes241 Witness.segment241 bound240

private theorem bound242 : twinPrefix 79367 ≤ (660162496506199:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes242 Witness.segment242 bound241

private theorem bound243 : twinPrefix 79699 ≤ (660162493168168:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes243 Witness.segment243 bound242

private theorem bound244 : twinPrefix 80077 ≤ (660162489859452:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes244 Witness.segment244 bound243

private theorem bound245 : twinPrefix 80447 ≤ (660162486579742:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes245 Witness.segment245 bound244

private theorem bound246 : twinPrefix 80779 ≤ (660162483330090:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes246 Witness.segment246 bound245

private theorem bound247 : twinPrefix 81083 ≤ (660162480105770:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes247 Witness.segment247 bound246

private theorem bound248 : twinPrefix 81463 ≤ (660162476907991:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes248 Witness.segment248 bound247

private theorem bound249 : twinPrefix 81839 ≤ (660162473739662:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes249 Witness.segment249 bound248

private theorem bound250 : twinPrefix 82171 ≤ (660162470597880:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes250 Witness.segment250 bound249

private theorem bound251 : twinPrefix 82507 ≤ (660162467481884:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes251 Witness.segment251 bound250

private theorem bound252 : twinPrefix 82883 ≤ (660162464392241:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes252 Witness.segment252 bound251

private theorem bound253 : twinPrefix 83267 ≤ (660162461332222:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes253 Witness.segment253 bound252

private theorem bound254 : twinPrefix 83621 ≤ (660162458298860:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes254 Witness.segment254 bound253

private theorem bound255 : twinPrefix 84053 ≤ (660162455293487:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes255 Witness.segment255 bound254

private theorem bound256 : twinPrefix 84401 ≤ (660162452315659:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes256 Witness.segment256 bound255

private theorem bound257 : twinPrefix 84737 ≤ (660162449361630:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes257 Witness.segment257 bound256

private theorem bound258 : twinPrefix 85121 ≤ (660162446434510:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes258 Witness.segment258 bound257

private theorem bound259 : twinPrefix 85513 ≤ (660162443532479:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes259 Witness.segment259 bound258

private theorem bound260 : twinPrefix 85847 ≤ (660162440655081:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes260 Witness.segment260 bound259

private theorem bound261 : twinPrefix 86257 ≤ (660162437804438:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes261 Witness.segment261 bound260

private theorem bound262 : twinPrefix 86573 ≤ (660162434974910:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes262 Witness.segment262 bound261

private theorem bound263 : twinPrefix 86993 ≤ (660162432170870:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes263 Witness.segment263 bound262

private theorem bound264 : twinPrefix 87359 ≤ (660162429391681:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes264 Witness.segment264 bound263

private theorem bound265 : twinPrefix 87679 ≤ (660162426634890:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes265 Witness.segment265 bound264

private theorem bound266 : twinPrefix 88007 ≤ (660162423897544:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes266 Witness.segment266 bound265

private theorem bound267 : twinPrefix 88513 ≤ (660162421187235:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes267 Witness.segment267 bound266

private theorem bound268 : twinPrefix 88873 ≤ (660162418503908:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes268 Witness.segment268 bound267

private theorem bound269 : twinPrefix 89227 ≤ (660162415840332:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes269 Witness.segment269 bound268

private theorem bound270 : twinPrefix 89567 ≤ (660162413197829:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes270 Witness.segment270 bound269

private theorem bound271 : twinPrefix 89917 ≤ (660162410575043:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes271 Witness.segment271 bound270

private theorem bound272 : twinPrefix 90217 ≤ (660162407971086:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes272 Witness.segment272 bound271

private theorem bound273 : twinPrefix 90617 ≤ (660162405386976:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes273 Witness.segment273 bound272

private theorem bound274 : twinPrefix 90997 ≤ (660162402825135:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes274 Witness.segment274 bound273

private theorem bound275 : twinPrefix 91369 ≤ (660162400284582:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes275 Witness.segment275 bound274

private theorem bound276 : twinPrefix 91757 ≤ (660162397763723:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes276 Witness.segment276 bound275

private theorem bound277 : twinPrefix 92143 ≤ (660162395264929:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes277 Witness.segment277 bound276

private theorem bound278 : twinPrefix 92431 ≤ (660162392785214:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes278 Witness.segment278 bound277

private theorem bound279 : twinPrefix 92767 ≤ (660162390322647:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes279 Witness.segment279 bound278

private theorem bound280 : twinPrefix 93113 ≤ (660162387876925:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes280 Witness.segment280 bound279

private theorem bound281 : twinPrefix 93481 ≤ (660162385449564:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes281 Witness.segment281 bound280

private theorem bound282 : twinPrefix 93893 ≤ (660162383041934:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes282 Witness.segment282 bound281

private theorem bound283 : twinPrefix 94253 ≤ (660162380653954:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes283 Witness.segment283 bound282

private theorem bound284 : twinPrefix 94573 ≤ (660162378284524:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes284 Witness.segment284 bound283

private theorem bound285 : twinPrefix 94951 ≤ (660162375932528:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes285 Witness.segment285 bound284

private theorem bound286 : twinPrefix 95273 ≤ (660162373598196:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes286 Witness.segment286 bound285

private theorem bound287 : twinPrefix 95621 ≤ (660162371279912:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes287 Witness.segment287 bound286

private theorem bound288 : twinPrefix 95971 ≤ (660162368978587:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes288 Witness.segment288 bound287

private theorem bound289 : twinPrefix 96353 ≤ (660162366694829:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes289 Witness.segment289 bound288

private theorem bound290 : twinPrefix 96757 ≤ (660162364429380:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes290 Witness.segment290 bound289

private theorem bound291 : twinPrefix 97127 ≤ (660162362180920:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes291 Witness.segment291 bound290

private theorem bound292 : twinPrefix 97523 ≤ (660162359951047:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes292 Witness.segment292 bound291

private theorem bound293 : twinPrefix 97883 ≤ (660162357738631:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes293 Witness.segment293 bound292

private theorem bound294 : twinPrefix 98323 ≤ (660162355544214:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes294 Witness.segment294 bound293

private theorem bound295 : twinPrefix 98689 ≤ (660162353366929:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes295 Witness.segment295 bound294

private theorem bound296 : twinPrefix 99013 ≤ (660162351205542:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes296 Witness.segment296 bound295

private theorem bound297 : twinPrefix 99377 ≤ (660162349058383:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes297 Witness.segment297 bound296

private theorem bound298 : twinPrefix 99733 ≤ (660162346927735:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes298 Witness.segment298 bound297

private theorem bound299 : twinPrefix 100151 ≤ (660162344812341:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes299 Witness.segment299 bound298

private theorem bound300 : twinPrefix 100511 ≤ (660162342713946:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes300 Witness.segment300 bound299

private theorem bound301 : twinPrefix 100927 ≤ (660162340630861:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes301 Witness.segment301 bound300

private theorem bound302 : twinPrefix 101273 ≤ (660162338564011:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes302 Witness.segment302 bound301

private theorem bound303 : twinPrefix 101599 ≤ (660162336510844:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes303 Witness.segment303 bound302

private theorem bound304 : twinPrefix 101957 ≤ (660162334471590:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes304 Witness.segment304 bound303

private theorem bound305 : twinPrefix 102251 ≤ (660162332445326:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes305 Witness.segment305 bound304

private theorem bound306 : twinPrefix 102611 ≤ (660162330432489:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes306 Witness.segment306 bound305

private theorem bound307 : twinPrefix 103067 ≤ (660162328435087:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes307 Witness.segment307 bound306

private theorem bound308 : twinPrefix 103483 ≤ (660162326454546:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes308 Witness.segment308 bound307

private theorem bound309 : twinPrefix 103903 ≤ (660162324489703:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes309 Witness.segment309 bound308

private theorem bound310 : twinPrefix 104231 ≤ (660162322538780:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes310 Witness.segment310 bound309

private theorem bound311 : twinPrefix 104597 ≤ (660162320601315:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes311 Witness.segment311 bound310

private theorem bound312 : twinPrefix 104933 ≤ (660162318676656:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes312 Witness.segment312 bound311

private theorem bound313 : twinPrefix 105341 ≤ (660162316766076:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes313 Witness.segment313 bound312

private theorem bound314 : twinPrefix 105683 ≤ (660162314868413:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes314 Witness.segment314 bound313

private theorem bound315 : twinPrefix 106121 ≤ (660162312985052:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes315 Witness.segment315 bound314

private theorem bound316 : twinPrefix 106427 ≤ (660162311115031:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes316 Witness.segment316 bound315

private theorem bound317 : twinPrefix 106781 ≤ (660162309256920:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes317 Witness.segment317 bound316

private theorem bound318 : twinPrefix 107123 ≤ (660162307410408:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes318 Witness.segment318 bound317

private theorem bound319 : twinPrefix 107621 ≤ (660162305578000:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes319 Witness.segment319 bound318

private theorem bound320 : twinPrefix 107999 ≤ (660162303760624:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes320 Witness.segment320 bound319

private theorem bound321 : twinPrefix 108343 ≤ (660162301954965:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes321 Witness.segment321 bound320

private theorem bound322 : twinPrefix 108751 ≤ (660162300161768:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes322 Witness.segment322 bound321

private theorem bound323 : twinPrefix 109063 ≤ (660162298380663:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes323 Witness.segment323 bound322

private theorem bound324 : twinPrefix 109423 ≤ (660162296610534:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes324 Witness.segment324 bound323

private theorem bound325 : twinPrefix 109807 ≤ (660162294851751:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes325 Witness.segment325 bound324

private theorem bound326 : twinPrefix 110221 ≤ (660162293104894:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes326 Witness.segment326 bound325

private theorem bound327 : twinPrefix 110581 ≤ (660162291372207:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes327 Witness.segment327 bound326

private theorem bound328 : twinPrefix 110933 ≤ (660162289650500:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes328 Witness.segment328 bound327

private theorem bound329 : twinPrefix 111323 ≤ (660162287939957:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes329 Witness.segment329 bound328

private theorem bound330 : twinPrefix 111731 ≤ (660162286241734:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes330 Witness.segment330 bound329

private theorem bound331 : twinPrefix 112087 ≤ (660162284554483:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes331 Witness.segment331 bound330

private theorem bound332 : twinPrefix 112397 ≤ (660162282877674:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes332 Witness.segment332 bound331

private theorem bound333 : twinPrefix 112877 ≤ (660162281212918:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes333 Witness.segment333 bound332

private theorem bound334 : twinPrefix 113153 ≤ (660162279559436:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes334 Witness.segment334 bound333

private theorem bound335 : twinPrefix 113539 ≤ (660162277914759:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes335 Witness.segment335 bound334

private theorem bound336 : twinPrefix 113963 ≤ (660162276282858:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes336 Witness.segment336 bound335

private theorem bound337 : twinPrefix 114319 ≤ (660162274661483:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes337 Witness.segment337 bound336

private theorem bound338 : twinPrefix 114743 ≤ (660162273051707:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes338 Witness.segment338 bound337

private theorem bound339 : twinPrefix 115123 ≤ (660162271452131:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes339 Witness.segment339 bound338

private theorem bound340 : twinPrefix 115513 ≤ (660162269863257:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes340 Witness.segment340 bound339

private theorem bound341 : twinPrefix 115831 ≤ (660162268284921:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes341 Witness.segment341 bound340

private theorem bound342 : twinPrefix 116177 ≤ (660162266714662:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes342 Witness.segment342 bound341

private theorem bound343 : twinPrefix 116549 ≤ (660162265154985:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes343 Witness.segment343 bound342

private theorem bound344 : twinPrefix 116969 ≤ (660162263606370:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes344 Witness.segment344 bound343

private theorem bound345 : twinPrefix 117331 ≤ (660162262067255:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes345 Witness.segment345 bound344

private theorem bound346 : twinPrefix 117721 ≤ (660162260538131:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes346 Witness.segment346 bound345

private theorem bound347 : twinPrefix 118043 ≤ (660162259017740:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes347 Witness.segment347 bound346

private theorem bound348 : twinPrefix 118453 ≤ (660162257507088:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes348 Witness.segment348 bound347

private theorem bound349 : twinPrefix 118843 ≤ (660162256006699:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes349 Witness.segment349 bound348

private theorem bound350 : twinPrefix 119227 ≤ (660162254515802:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes350 Witness.segment350 bound349

private theorem bound351 : twinPrefix 119653 ≤ (660162253035045:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes351 Witness.segment351 bound350

private theorem bound352 : twinPrefix 119971 ≤ (660162251563145:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes352 Witness.segment352 bound351

private theorem bound353 : twinPrefix 120349 ≤ (660162250099827:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes353 Witness.segment353 bound352

private theorem bound354 : twinPrefix 120737 ≤ (660162248646480:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes354 Witness.segment354 bound353

private theorem bound355 : twinPrefix 121021 ≤ (660162247200968:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes355 Witness.segment355 bound354

private theorem bound356 : twinPrefix 121403 ≤ (660162245763808:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes356 Witness.segment356 bound355

private theorem bound357 : twinPrefix 121763 ≤ (660162244334530:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes357 Witness.segment357 bound356

private theorem bound358 : twinPrefix 122147 ≤ (660162242914747:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes358 Witness.segment358 bound357

private theorem bound359 : twinPrefix 122497 ≤ (660162241502888:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes359 Witness.segment359 bound358

private theorem bound360 : twinPrefix 122869 ≤ (660162240099484:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes360 Witness.segment360 bound359

private theorem bound361 : twinPrefix 123289 ≤ (660162238704981:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes361 Witness.segment361 bound360

private theorem bound362 : twinPrefix 123631 ≤ (660162237319227:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes362 Witness.segment362 bound361

private theorem bound363 : twinPrefix 123989 ≤ (660162235941129:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes363 Witness.segment363 bound362

private theorem bound364 : twinPrefix 124351 ≤ (660162234571668:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes364 Witness.segment364 bound363

private theorem bound365 : twinPrefix 124759 ≤ (660162233210383:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes365 Witness.segment365 bound364

private theorem bound366 : twinPrefix 125131 ≤ (660162231857200:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes366 Witness.segment366 bound365

private theorem bound367 : twinPrefix 125509 ≤ (660162230512195:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes367 Witness.segment367 bound366

private theorem bound368 : twinPrefix 125897 ≤ (660162229175274:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes368 Witness.segment368 bound367

private theorem bound369 : twinPrefix 126233 ≤ (660162227846008:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes369 Witness.segment369 bound368

private theorem bound370 : twinPrefix 126631 ≤ (660162226524651:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes370 Witness.segment370 bound369

private theorem bound371 : twinPrefix 127079 ≤ (660162225211653:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes371 Witness.segment371 bound370

private theorem bound372 : twinPrefix 127481 ≤ (660162223907530:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes372 Witness.segment372 bound371

private theorem bound373 : twinPrefix 127781 ≤ (660162222610920:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes373 Witness.segment373 bound372

private theorem bound374 : twinPrefix 128203 ≤ (660162221321493:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes374 Witness.segment374 bound373

private theorem bound375 : twinPrefix 128519 ≤ (660162220039588:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes375 Witness.segment375 bound374

private theorem bound376 : twinPrefix 128923 ≤ (660162218764621:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes376 Witness.segment376 bound375

private theorem bound377 : twinPrefix 129263 ≤ (660162217496685:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes377 Witness.segment377 bound376

private theorem bound378 : twinPrefix 129589 ≤ (660162216235818:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes378 Witness.segment378 bound377

private theorem bound379 : twinPrefix 130027 ≤ (660162214982182:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes379 Witness.segment379 bound378

private theorem bound380 : twinPrefix 130379 ≤ (660162213736252:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes380 Witness.segment380 bound379

private theorem bound381 : twinPrefix 130699 ≤ (660162212496841:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes381 Witness.segment381 bound380

private theorem bound382 : twinPrefix 131171 ≤ (660162211265092:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes382 Witness.segment382 bound381

private theorem bound383 : twinPrefix 131561 ≤ (660162210041188:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes383 Witness.segment383 bound382

private theorem bound384 : twinPrefix 131933 ≤ (660162208824289:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes384 Witness.segment384 bound383

private theorem bound385 : twinPrefix 132331 ≤ (660162207614515:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes385 Witness.segment385 bound384

private theorem bound386 : twinPrefix 132689 ≤ (660162206411662:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes386 Witness.segment386 bound385

private theorem bound387 : twinPrefix 133051 ≤ (660162205214945:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes387 Witness.segment387 bound386

private theorem bound388 : twinPrefix 133391 ≤ (660162204024809:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes388 Witness.segment388 bound387

private theorem bound389 : twinPrefix 133811 ≤ (660162202841469:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes389 Witness.segment389 bound388

private theorem bound390 : twinPrefix 134213 ≤ (660162201665462:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes390 Witness.segment390 bound389

private theorem bound391 : twinPrefix 134593 ≤ (660162200495754:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes391 Witness.segment391 bound390

private theorem bound392 : twinPrefix 135017 ≤ (660162199333472:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes392 Witness.segment392 bound391

private theorem bound393 : twinPrefix 135389 ≤ (660162198177878:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes393 Witness.segment393 bound392

private theorem bound394 : twinPrefix 135697 ≤ (660162197027989:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes394 Witness.segment394 bound393

private theorem bound395 : twinPrefix 136099 ≤ (660162195884090:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes395 Witness.segment395 bound394

private theorem bound396 : twinPrefix 136421 ≤ (660162194746759:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes396 Witness.segment396 bound395

private theorem bound397 : twinPrefix 136751 ≤ (660162193614366:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes397 Witness.segment397 bound396

private theorem bound398 : twinPrefix 137147 ≤ (660162192488079:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes398 Witness.segment398 bound397

private theorem bound399 : twinPrefix 137491 ≤ (660162191367927:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes399 Witness.segment399 bound398

private theorem bound400 : twinPrefix 137927 ≤ (660162190254113:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes400 Witness.segment400 bound399

private theorem bound401 : twinPrefix 138289 ≤ (660162189146625:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes401 Witness.segment401 bound400

private theorem bound402 : twinPrefix 138629 ≤ (660162188044882:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes402 Witness.segment402 bound401

private theorem bound403 : twinPrefix 139079 ≤ (660162186949022:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes403 Witness.segment403 bound402

private theorem bound404 : twinPrefix 139439 ≤ (660162185860098:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes404 Witness.segment404 bound403

private theorem bound405 : twinPrefix 139831 ≤ (660162184776712:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes405 Witness.segment405 bound404

private theorem bound406 : twinPrefix 140221 ≤ (660162183699362:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes406 Witness.segment406 bound405

private theorem bound407 : twinPrefix 140587 ≤ (660162182627689:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes407 Witness.segment407 bound406

private theorem bound408 : twinPrefix 140893 ≤ (660162181561183:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes408 Witness.segment408 bound407

private theorem bound409 : twinPrefix 141283 ≤ (660162180500379:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes409 Witness.segment409 bound408

private theorem bound410 : twinPrefix 141671 ≤ (660162179445264:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes410 Witness.segment410 bound409

private theorem bound411 : twinPrefix 142019 ≤ (660162178395158:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes411 Witness.segment411 bound410

private theorem bound412 : twinPrefix 142421 ≤ (660162177350521:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes412 Witness.segment412 bound411

private theorem bound413 : twinPrefix 142811 ≤ (660162176311990:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes413 Witness.segment413 bound412

private theorem bound414 : twinPrefix 143261 ≤ (660162175279527:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes414 Witness.segment414 bound413

private theorem bound415 : twinPrefix 143629 ≤ (660162174253155:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes415 Witness.segment415 bound414

private theorem bound416 : twinPrefix 144037 ≤ (660162173232035:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes416 Witness.segment416 bound415

private theorem bound417 : twinPrefix 144451 ≤ (660162172217016:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes417 Witness.segment417 bound416

private theorem bound418 : twinPrefix 144839 ≤ (660162171207431:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes418 Witness.segment418 bound417

private theorem bound419 : twinPrefix 145259 ≤ (660162170203302:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes419 Witness.segment419 bound418

private theorem bound420 : twinPrefix 145603 ≤ (660162169204763:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes420 Witness.segment420 bound419

private theorem bound421 : twinPrefix 145987 ≤ (660162168210998:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes421 Witness.segment421 bound420

private theorem bound422 : twinPrefix 146347 ≤ (660162167222130:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes422 Witness.segment422 bound421

private theorem bound423 : twinPrefix 146749 ≤ (660162166238480:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes423 Witness.segment423 bound422

private theorem bound424 : twinPrefix 147139 ≤ (660162165260210:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes424 Witness.segment424 bound423

private theorem bound425 : twinPrefix 147487 ≤ (660162164286822:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes425 Witness.segment425 bound424

private theorem bound426 : twinPrefix 147853 ≤ (660162163318195:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes426 Witness.segment426 bound425

private theorem bound427 : twinPrefix 148303 ≤ (660162162355065:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes427 Witness.segment427 bound426

private theorem bound428 : twinPrefix 148693 ≤ (660162161397234:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes428 Witness.segment428 bound427

private theorem bound429 : twinPrefix 149053 ≤ (660162160444189:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes429 Witness.segment429 bound428

private theorem bound430 : twinPrefix 149377 ≤ (660162159495249:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes430 Witness.segment430 bound429

private theorem bound431 : twinPrefix 149731 ≤ (660162158550616:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes431 Witness.segment431 bound430

private theorem bound432 : twinPrefix 150091 ≤ (660162157610811:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes432 Witness.segment432 bound431

private theorem bound433 : twinPrefix 150473 ≤ (660162156675506:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes433 Witness.segment433 bound432

private theorem bound434 : twinPrefix 150889 ≤ (660162155745141:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes434 Witness.segment434 bound433

private theorem bound435 : twinPrefix 151243 ≤ (660162154819444:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes435 Witness.segment435 bound434

private theorem bound436 : twinPrefix 151579 ≤ (660162153898159:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes436 Witness.segment436 bound435

private theorem bound437 : twinPrefix 151903 ≤ (660162152980717:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes437 Witness.segment437 bound436

private theorem bound438 : twinPrefix 152297 ≤ (660162152067767:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes438 Witness.segment438 bound437

private theorem bound439 : twinPrefix 152681 ≤ (660162151159485:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes439 Witness.segment439 bound438

private theorem bound440 : twinPrefix 153067 ≤ (660162150255560:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes440 Witness.segment440 bound439

private theorem bound441 : twinPrefix 153449 ≤ (660162149356360:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes441 Witness.segment441 bound440

private theorem bound442 : twinPrefix 153887 ≤ (660162148461529:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes442 Witness.segment442 bound441

private theorem bound443 : twinPrefix 154243 ≤ (660162147571522:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes443 Witness.segment443 bound442

private theorem bound444 : twinPrefix 154621 ≤ (660162146685768:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes444 Witness.segment444 bound443

private theorem bound445 : twinPrefix 155009 ≤ (660162145804453:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes445 Witness.segment445 bound444

private theorem bound446 : twinPrefix 155387 ≤ (660162144927586:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes446 Witness.segment446 bound445

private theorem bound447 : twinPrefix 155723 ≤ (660162144054846:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes447 Witness.segment447 bound446

private theorem bound448 : twinPrefix 156139 ≤ (660162143185955:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes448 Witness.segment448 bound447

private theorem bound449 : twinPrefix 156619 ≤ (660162142322196:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes449 Witness.segment449 bound448

private theorem bound450 : twinPrefix 157007 ≤ (660162141462900:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes450 Witness.segment450 bound449

private theorem bound451 : twinPrefix 157291 ≤ (660162140607703:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes451 Witness.segment451 bound450

private theorem bound452 : twinPrefix 157721 ≤ (660162139756091:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes452 Witness.segment452 bound451

private theorem bound453 : twinPrefix 158129 ≤ (660162138908905:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes453 Witness.segment453 bound452

private theorem bound454 : twinPrefix 158537 ≤ (660162138066249:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes454 Witness.segment454 bound453

private theorem bound455 : twinPrefix 158927 ≤ (660162137227713:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes455 Witness.segment455 bound454

private theorem bound456 : twinPrefix 159349 ≤ (660162136393749:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes456 Witness.segment456 bound455

private theorem bound457 : twinPrefix 159701 ≤ (660162135563775:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes457 Witness.segment457 bound456

private theorem bound458 : twinPrefix 160073 ≤ (660162134737266:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes458 Witness.segment458 bound457

private theorem bound459 : twinPrefix 160481 ≤ (660162133914796:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes459 Witness.segment459 bound458

private theorem bound460 : twinPrefix 160813 ≤ (660162133096366:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes460 Witness.segment460 bound459

private theorem bound461 : twinPrefix 161221 ≤ (660162132281529:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes461 Witness.segment461 bound460

private theorem bound462 : twinPrefix 161599 ≤ (660162131470838:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes462 Witness.segment462 bound461

private theorem bound463 : twinPrefix 161977 ≤ (660162130663929:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes463 Witness.segment463 bound462

private theorem bound464 : twinPrefix 162457 ≤ (660162129861205:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes464 Witness.segment464 bound463

private theorem bound465 : twinPrefix 162787 ≤ (660162129062515:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes465 Witness.segment465 bound464

private theorem bound466 : twinPrefix 163169 ≤ (660162128267143:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes466 Witness.segment466 bound465

private theorem bound467 : twinPrefix 163567 ≤ (660162127475586:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes467 Witness.segment467 bound466

private theorem bound468 : twinPrefix 163973 ≤ (660162126687845:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes468 Witness.segment468 bound467

private theorem bound469 : twinPrefix 164299 ≤ (660162125903662:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes469 Witness.segment469 bound468

private theorem bound470 : twinPrefix 164683 ≤ (660162125122952:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes470 Witness.segment470 bound469

private theorem bound471 : twinPrefix 165173 ≤ (660162124346417:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes471 Witness.segment471 bound470

private theorem bound472 : twinPrefix 165551 ≤ (660162123574033:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes472 Witness.segment472 bound471

private theorem bound473 : twinPrefix 165941 ≤ (660162122804963:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes473 Witness.segment473 bound472

private theorem bound474 : twinPrefix 166363 ≤ (660162122039967:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes474 Witness.segment474 bound473

private theorem bound475 : twinPrefix 166781 ≤ (660162121278713:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes475 Witness.segment475 bound474

private theorem bound476 : twinPrefix 167087 ≤ (660162120520740:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes476 Witness.segment476 bound475

private theorem bound477 : twinPrefix 167443 ≤ (660162119765759:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes477 Witness.segment477 bound476

private theorem bound478 : twinPrefix 167887 ≤ (660162119014407:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes478 Witness.segment478 bound477

private theorem bound479 : twinPrefix 168323 ≤ (660162118266916:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes479 Witness.segment479 bound478

private theorem bound480 : twinPrefix 168743 ≤ (660162117523328:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes480 Witness.segment480 bound479

private theorem bound481 : twinPrefix 169177 ≤ (660162116783497:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes481 Witness.segment481 bound480

private theorem bound482 : twinPrefix 169567 ≤ (660162116047061:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes482 Witness.segment482 bound481

private theorem bound483 : twinPrefix 169919 ≤ (660162115313930:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes483 Witness.segment483 bound482

private theorem bound484 : twinPrefix 170267 ≤ (660162114583885:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes484 Witness.segment484 bound483

private theorem bound485 : twinPrefix 170641 ≤ (660162113856797:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes485 Witness.segment485 bound484

private theorem bound486 : twinPrefix 171023 ≤ (660162113132867:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes486 Witness.segment486 bound485

private theorem bound487 : twinPrefix 171449 ≤ (660162112412292:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes487 Witness.segment487 bound486

private theorem bound488 : twinPrefix 171799 ≤ (660162111695122:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes488 Witness.segment488 bound487

private theorem bound489 : twinPrefix 172181 ≤ (660162110980981:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes489 Witness.segment489 bound488

private theorem bound490 : twinPrefix 172553 ≤ (660162110269925:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes490 Witness.segment490 bound489

private theorem bound491 : twinPrefix 172877 ≤ (660162109561739:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes491 Witness.segment491 bound490

private theorem bound492 : twinPrefix 173293 ≤ (660162108856828:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes492 Witness.segment492 bound491

private theorem bound493 : twinPrefix 173729 ≤ (660162108155465:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes493 Witness.segment493 bound492

private theorem bound494 : twinPrefix 174077 ≤ (660162107457036:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes494 Witness.segment494 bound493

private theorem bound495 : twinPrefix 174469 ≤ (660162106761531:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes495 Witness.segment495 bound494

private theorem bound496 : twinPrefix 174877 ≤ (660162106069182:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes496 Witness.segment496 bound495

private theorem bound497 : twinPrefix 175349 ≤ (660162105380200:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes497 Witness.segment497 bound496

private theorem bound498 : twinPrefix 175759 ≤ (660162104694906:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes498 Witness.segment498 bound497

private theorem bound499 : twinPrefix 176089 ≤ (660162104012534:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes499 Witness.segment499 bound498

private theorem bound500 : twinPrefix 176419 ≤ (660162103332724:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes500 Witness.segment500 bound499

private theorem bound501 : twinPrefix 176777 ≤ (660162102655297:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes501 Witness.segment501 bound500

private theorem bound502 : twinPrefix 177167 ≤ (660162101980650:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes502 Witness.segment502 bound501

private theorem bound503 : twinPrefix 177601 ≤ (660162101309277:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes503 Witness.segment503 bound502

private theorem bound504 : twinPrefix 178037 ≤ (660162100641385:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes504 Witness.segment504 bound503

private theorem bound505 : twinPrefix 178417 ≤ (660162099976386:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes505 Witness.segment505 bound504

private theorem bound506 : twinPrefix 178793 ≤ (660162099314072:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes506 Witness.segment506 bound505

private theorem bound507 : twinPrefix 179107 ≤ (660162098654322:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes507 Witness.segment507 bound506

private theorem bound508 : twinPrefix 179471 ≤ (660162097997258:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes508 Witness.segment508 bound507

private theorem bound509 : twinPrefix 179813 ≤ (660162097342642:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes509 Witness.segment509 bound508

theorem prefix_bound_180000 : twinPrefix 180000 ≤ (660162096934751:ℝ)/1000000000000000 :=
  checkSegment_sound Witness.primes510 Witness.segment510 bound509

end TwinBrunSieve.Certificate70
