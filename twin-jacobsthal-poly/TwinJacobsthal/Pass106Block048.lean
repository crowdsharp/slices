import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment924263 : Bracket 924263 (13231898235,13231960516) → Bracket 925287 (13229437441,13229499795) := by
  have hm : (compositeMask 924263 1024 divisors)%2^1024 = 0xfefafffffffbbffffbfffffbbfbfffeefbeffffffbbfbefbfefafbfeffeffefbefefffffbffffffefbfffffffbffffeffffffbbefffffffbffafffebfffbffefbbffbefeffeefefbbffbffefffffafffebfffffbfffbffffffffffbefffffaeffffeefbffffffeffffffbeffafffebbffefffffafffffbffefffffefffebffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment925287 : Bracket 925287 (13229437441,13229499795) → Bracket 926311 (13227294121,13227356539) := by
  have hm : (compositeMask 925287 1024 divisors)%2^1024 = 0xbfffbffffbffffeffeffefffffeffffeefeffbfbffffebfffaffeffaffbffffffffffbeffbffffbfefeffffbffbefbfffbfbffbfeffffffffffbeffefeffffffffbeffffffffffbfbffbfffffbfffeffbefffbffbfffaffeffbfffebfffeffffffffefbbffaffeffffbffffefffffefffbfefeefffbbffffbfefffffffefffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment926311 : Bracket 926311 (13227294121,13227356539) → Bracket 927335 (13225210550,13225273032) := by
  have hm : (compositeMask 926311 1024 divisors)%2^1024 = 0xffefbbffbffeffffffeffffffbbffffffffeeffffefbffbffbfffffffffbfbefbffffffbffffffffbefbfffefbefefbffffffffbfffeeffffeffefffefefffffefffefbffffbfeffffefbfffffffefbffbfffebfebfffffbfefbffffffefbffefbbffffbbfffffeefffbffffefbfffffbffeffeffeffbffbffffbafffffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment927335 : Bracket 927335 (13225210550,13225273032) → Bracket 928359 (13223272215,13223334756) := by
  have hm : (compositeMask 927335 1024 divisors)%2^1024 = 0xfefffbeffffbeffffbfffaefffbffffefefffffffffffbffeebbffaffffffeffebfffefffeffefeffffffffffbffffffbefbffffffffffffffffffffffbeffbefbfbffbfffeffeffeffbeffffefffeffffbfffffefbeffffbbeffebfffffffffeffffbffbfffbfbbffbffffbeffffffffffffefeffffffefbfffffbffbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment928359 : Bracket 928359 (13223272215,13223334756) → Bracket 929383 (13221136984,13221199590) := by
  have hm : (compositeMask 928359 1024 divisors)%2^1024 = 0xbfffffffffffbfeffefeffbffbffffbfeffefffffffaffbfffffeffbfbffbffbfffbfffffeefbfbeebefffffbeffebefffffefffffffffffbefffbfeffffeffeffeffbffffffebbffefbefffebfffffffffffffffeeffffeffffbfebefbfffaffeffbffffffffaffeffffffffbfffffffffebefbbfffffaefffbfeffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment929383 : Bracket 929383 (13221136984,13221199590) → Bracket 930407 (13218947507,13219010180) := by
  have hm : (compositeMask 929383 1024 divisors)%2^1024 = 0xffffbfeffffffffffbffefffffbffaefbfbfffffffffbfffeffebeefefbfffbffffffffefbffbffbfebaffffffefffffffeffffffefbffeffbffbffffffffffbeffbffbfbfffefffffffbafffefffbffffffbebbffffbfffffbffffefffffefaffaefffbffffefbfbffbbfbffffeffffefbbffefffffeffffffeffebfffefbbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment930407 : Bracket 930407 (13218947507,13219010180) → Bracket 931431 (13217016417,13217079150) := by
  have hm : (compositeMask 930407 1024 divisors)%2^1024 = 0xffbbffffffefffffeffefffffffefbbefffbffffeffffffbbfffffbffefbffbffbeffbfffffaeffffffbfeffffefffffffffffffbfeffebffbbfffffffffeffffefffffbfffffeeffefbffeffbffffffffefbfefffbffbfffeffeffffbffffefffbfffbfffebfffffbfeffebfffeefffffffffbfefeffbffafffffffbffffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment931431 : Bracket 931431 (13217016417,13217079150) → Bracket 932455 (13214917633,13214980427) := by
  have hm : (compositeMask 931431 1024 divisors)%2^1024 = 0xfefbfeffebbfffffffffffffbbffbfbfffbffefffffffffffbfffffeefaffaefffbffbfffffbbfffeffebfffbffffbffffffeffeffffbfffeeffffbffeffffbeffbffbfbefbfffefbbffeffbffbfffffefffffbebfffffbeefeffaffffbfffeffffffffbfffeffffbfffffbffffbaffffffefbfbffbfffeffeffffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment932455 : Bracket 932455 (13214917633,13214980427) → Bracket 933479 (13212821370,13212884224) := by
  have hm : (compositeMask 932455 1024 divisors)%2^1024 = 0xfffefffffffbffbffeefbfbfffffffffbffffbfefbffbfbfffffbeeffffbffffbbfbfeffffffbfffbefffffffffffffffffffbefaffeffffffeffffafffefffbeffeefbffeefbffffffefefffefffffeffffefffebfffeeffffbffbfffffffffffffffebbffeffeefffffffffbffbbefeffeefbfbffbfffbfbfffbffeffaffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment933479 : Bracket 933479 (13212821370,13212884224) → Bracket 934503 (13210671256,13210734176) := by
  have hm : (compositeMask 933479 1024 divisors)%2^1024 = 0xeffafbffbefffffbffbfffffeefbeffffffffffefffffeffffbfefffbfffefbfefffbeffffffffeffffffefefffffefbbefffffffeffaffbebfefbfffffbfbffffefbefffbbeffefefffffffbfefffffffaefefffffbebffbfefbffffbffffefffffffeeffffffbefffffbefffffffbefbffffffffeffaffffffeffffffbfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment934503 : Bracket 934503 (13210671256,13210734176) → Bracket 935527 (13208467240,13208530228) := by
  have hm : (compositeMask 934503 1024 divisors)%2^1024 = 0xfffbeffffbffffffbffeeffffeffbffefbffbbfffefbffeffffffffeffffffffffbbffefffffffbffbbfbefffeffffaffffffffbefffbffffefeeffffffffebfffefffffaffffbfefeeffffeffaffbebefffffbfbfffbeffffeffefbffffefeffbffffbfebffffffbffffbbffffffeffffffbeefbfffeffefbffeefbffefbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment935527 : Bracket 935527 (13208467240,13208530228) → Bracket 936551 (13206463594,13206526647) := by
  have hm : (compositeMask 935527 1024 divisors)%2^1024 = 0xffeffefbfeffefbeffffbfffefffbfffffbefbfeffeffffbfffffffbfefeffffffebffffefbffffbeeffffefbfffaffffbfefffffefefbfffbffffffffffbfffffbffffefeffffffeffffffffffffffffeefffffffffbfffeeffefefbffffefffbeffbfffffffffebfefeffaffbfffffaffeffffbfffeffaefbffffffffffbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment936551 : Bracket 936551 (13206463594,13206526647) → Bracket 937575 (13204603281,13204666392) := by
  have hm : (compositeMask 936551 1024 divisors)%2^1024 = 0xeffffffffbfffffeffbffffbbffeefffffffbfbfffffffffefbffffefffbefffffffffffffffffffbfebfebffffeffffefffeffffeeffffefbffffffffffffeffffbfffafffffaeffffffffefffbffbbfffebeeffffbffffbfffffffffefffefffbfffefbbffffffebeffffbbffbfffefbefeffeffffffeffffeffeffbffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment937575 : Bracket 937575 (13204603281,13204666392) → Bracket 938599 (13202266725,13202329907) := by
  have hm : (compositeMask 937575 1024 divisors)%2^1024 = 0xfeffffbbeffffffbbfffffefffefffffffefbeffbffffffffffbeffffbfefeefbfffefffbfffbffefffefbefeffbffeffefffffefffffffffffffbffbfefeffbeffeffebaffffbeefbfffffefffffbffffbefffefefffebfefefbffffffefbfffeefbffbffbffbfffffeeffffffbffbfffbffaffeebffffebbefffbffffebffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment938599 : Bracket 938599 (13202266725,13202329907) → Bracket 939623 (13200383038,13200446279) := by
  have hm : (compositeMask 938599 1024 divisors)%2^1024 = 0xffaffeffffbffffffefffffffffefffffeffffbfffefeefeffffbffffefffbbffaffafffffffbfffefbefffffffffeffffbfffffeffbffaffeffbffffffffaffbfffebffffffbfffffffffefeeffffbebffbeffbefeffffbfffffffffaffbffbffeffeeffffeeffffffffffbffeffffffffbfffffffbbfffeffffffffffbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment939623 : Bracket 939623 (13200383038,13200446279) → Bracket 940647 (13198333167,13198396474) := by
  have hm : (compositeMask 939623 1024 divisors)%2^1024 = 0xffffffeffeffffffffbffffbaeffebefffffbfffefbfbfffffffffffbfffeefffffffbfbfebffffefeffffbbfffefeffeffbfbffbefffffbffbefffbffbffffffefffffffbfefffbeffffffffeffefffebbfbfffafffffffffefefffffbffffbfeffffbefefffefffffffaffffbaffffbfebfffffbefffffffbfffbffbfffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
