import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment830997 : Bracket 830997 (13439108662,13439165041) → Bracket 832021 (13436522966,13436579414) := by
  have hm : (compositeMask 830997 1024 divisors)%2^1024 = 0xffffbffffbfffbfffffffffffeebffbeefeffffbffbbfffefeffbffbfffeffeffefbffbfbfffeebfefffbbfffebefbbffbffaffffbffbbfffffbefbebfeffffffbfffffffffeffffbeebffffebfffffffebbefffffffefbffffefffbfffffffefffbfffeeffffffbfffffbafffffbffffffeffffbfffebbfffffbefbfbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment832021 : Bracket 832021 (13436522966,13436579414) → Bracket 833045 (13433811877,13433868396) := by
  have hm : (compositeMask 832021 1024 divisors)%2^1024 = 0xffeffbffefffffbffeefbefffbfefbfbefffffefbbfffeffffeeffffffffefffbfffbfbeffbfffefeefefbfefbebeffffffffbebbefefbfefbfbfffffffffffffffbffffbefbbeffffefbfffffbeffbffbffffbeebefffffbfbbfffeffefbffffffffeffffffffefbffffefffffffafbfeffefaffefbffffebfffbffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment833045 : Bracket 833045 (13433811877,13433868396) → Bracket 834069 (13431588005,13431644583) := by
  have hm : (compositeMask 833045 1024 divisors)%2^1024 = 0xffbffffffffbfefbfbffffefffffffbffefbbfffffeefbffefffefffbbfffeffffeffffbfffffbffbfeffffaebffffeffffeffbfffffefffeffffeefffffffbeffffeffffffeffffbffaffbefeeffffefffffffffeffefffbfefbffffffffeffbeffeffeffffbfffffffbfffeefbffafbffffffffffffefffebfffffffffeffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment834069 : Bracket 834069 (13431588005,13431644583) → Bracket 835093 (13429399414,13429456052) := by
  have hm : (compositeMask 834069 1024 divisors)%2^1024 = 0xfffffffffffffbefffbeffeffbfbffffebfebeffffffeffffeffffffffaffffffeffffaffeffbefeffefffffffffeffefbfffffffbfffeffaffefbffbbfbefffffaffffffffffbbffbfbeffbfffefffffffbeffffffffffffffffbfffffefffffffbffbffbbefeffaffffffffefffffbfffefffffffafbeebfffffbfffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment835093 : Bracket 835093 (13429399414,13429456052) → Bracket 836117 (13427085297,13427141999) := by
  have hm : (compositeMask 835093 1024 divisors)%2^1024 = 0xffbffffffffbfbfffbfffffffffffeefbfbefffefbffefbbfffeffefffffffffbffbeffbfbafbffffefffffffbffffbeffeefffffffbffeffaffffbfefffffebbffbfffffffbefffffbffffbffffeffffeffbebfefffbefffffbfbffbfeffffffffffbebeffffffffffbfffeefffffffeefbfffffffffffffffebfffbeffffaf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment836117 : Bracket 836117 (13427085297,13427141999) → Bracket 837141 (13424581785,13424638553) := by
  have hm : (compositeMask 836117 1024 divisors)%2^1024 = 0xbfffffefbffffffaebffbffbbfffffefffffffffffbffffbffbfffeeffffffffebeffafffffbeffefffbfffeffffffefeebfffefffefbebfffbefffbeffffffffbffaffffffffeebfffffffffffffefeefbffefbffffeffffffffeffffffbfefeffffbbffffbfeffffbfbfffffbfffffbbefffbfffbffafbffffebeeffefbffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment837141 : Bracket 837141 (13424581785,13424638553) → Bracket 838165 (13422402414,13422459244) := by
  have hm : (compositeMask 837141 1024 divisors)%2^1024 = 0xfeeffebeffffffffbebffffefbffffbafffeffffbfffffbffffffffbefafbffffffffbfffffffefbffefffeffffeffffbeffffffffefbfeffffffffffaefbfbffffffbffbfbfeffffbfffffffffffeffeffefbefffffffbeffbffbfffffeefffffffaefbfbffffffffffefbffeffbffbffefffffffffffffbffbfffffffefeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment838165 : Bracket 838165 (13422402414,13422459244) → Bracket 839189 (13420065941,13420122832) := by
  have hm : (compositeMask 838165 1024 divisors)%2^1024 = 0xffffffefffffffbffefffffffbfffbffffbffffeffffefffebffffefbffaffbfbbfbeeffefeffffffffefffefffffefbfffffeefaffefbfffffffffbfffefbffffbfefffffebfffeefeefefbffbfefefbffffffeffffffffbffbfbbffbeffefeffffbbebffbffbbffaffffffffffffffffffffffffebfffffffffbffefffffaf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment839189 : Bracket 839189 (13420065941,13420122832) → Bracket 840213 (13417668825,13417725783) := by
  have hm : (compositeMask 839189 1024 divisors)%2^1024 = 0xfffeffbebfffbffeffaffffffeffffffbfffbefefffffffbfffffbfffeffffbaffffffffeffbfbaffbfbeffffffffefbffffefeffbffffbbffffffffbfbffffffefffffefffebfffeffeefafbbffffffffbffbffbffffbffffefbfbfebffbeffeefefffefffffffeffefffebfffffbbffffbfffffffefeffffffffbefffbbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment840213 : Bracket 840213 (13417668825,13417725783) → Bracket 841237 (13415243227,13415300251) := by
  have hm : (compositeMask 840213 1024 divisors)%2^1024 = 0xfbfbbefbffeefffffffeffbffffffffffbefbfebfefbfffffffffebeffbffaffbffbfffffaffefbffbbffffffffffbbfffebfffaeffffffffffffbeefffbfefbffeefbffffbffffeffffbfffffffbfeffeffffbffeffbfffffbfffffffbffbefbfefbffbffffffffffffffffffffefbeffbffbffffbfeffefefffeffebfffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment841237 : Bracket 841237 (13415243227,13415300251) → Bracket 842261 (13412980291,13413037376) := by
  have hm : (compositeMask 841237 1024 divisors)%2^1024 = 0xffefffffffffefbffffbfefbebffbeffffffebffffebeefbfbfffbeffffeffffbfffbfbffffffffffebbefefffffeffbefffbfefffffffffffefeffffffffffbfefffbffffffefbffffffaffbffeffffffffeefffffefffbfefeffffffffffffffffffffaffbffffbfffbffefbffffeffffefffefbffffbfefefbeefffbfffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment842261 : Bracket 842261 (13412980291,13413037376) → Bracket 843285 (13410497547,13410554702) := by
  have hm : (compositeMask 842261 1024 divisors)%2^1024 = 0xffffffeefffffeffffaffffffebeffffffffefbbffeffbffbffbffbfffffbfffffffffffefbeefeffefbffbfffbffffffffbfbfeffefffffffffbeffeffbffffbbfbffbfffeffffffeffffffffffefffffffbbeffffbffbefffffffbffffbfebffbfefefbeefffffebfffffbaffbfbeffbffbfffebfebfffaffbfffebffbffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment843285 : Bracket 843285 (13410497547,13410554702) → Bracket 844309 (13408050167,13408107390) := by
  have hm : (compositeMask 843285 1024 divisors)%2^1024 = 0xffefeffbfffffefbbfffffffffebffbbffffbeeffebffbeefbfffefbfffefeffffbffffffeffeffffffffffffffffffffffbbeffefafffffffffefeffbffbffeeffebfffbeffffeffffffffefffffaffffffefbffefffefbfffebffffffbefffbffbfffffbeffbffeffeefefbffffffffffefffbafbfefffbfffbfffffbebfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment844309 : Bracket 844309 (13408050167,13408107390) → Bracket 845333 (13405606160,13405663455) := by
  have hm : (compositeMask 844309 1024 divisors)%2^1024 = 0xfffffefbfffbfbfffefffffefbffbfefbefffbbffbffffffefeffffbffbfffbffeffffffefffbeefffbbfffffffffefffffffbffeffbefbfffffbefffbefffffffffffffffefafbefffffefffefeffffffffffffffbfbbfbfebfefafffffffffffeeffffffbeebbfbfefbffefbeefbfbeebeffffffffffffeffffbffffffeffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment845333 : Bracket 845333 (13405606160,13405663455) → Bracket 846357 (13403545944,13403603297) := by
  have hm : (compositeMask 845333 1024 divisors)%2^1024 = 0xeffaffffbffffffffffffbffbffbffeeffefffffffbfbfffeffeffefffffefffffffffffbebffffefffffffffffebaffeffffbfefffbeffefffeffebfffbffefffefffffefffffffefbfffeeffffefbeffffffffbfffffaefffffffbfffffbfffffffbffffffffbfffffffffafffffffbffbeffbffffffffffbeffbfbeffbffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment846357 : Bracket 846357 (13403545944,13403603297) → Bracket 847381 (13400950551,13401007974) := by
  have hm : (compositeMask 846357 1024 divisors)%2^1024 = 0xfefbefffffbfffeffeffffffbafbfffffbfeffffbeffefefffffefbefbffbfeffffefbeffffbeeffffbfbefbffffeffefffbeeffefeefbffbffaeffffffffefaffffbfeffffbffffffffffbffffefaffbeffefffffffefffefbefffbfffffffffffffeffefffbfffffffefffffffbefbffffffeffffeffbefffbaefefbffffeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
