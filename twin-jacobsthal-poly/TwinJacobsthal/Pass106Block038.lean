import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment768053 : Bracket 768053 (13596465955,13596518304) → Bracket 769077 (13593635617,13593688034) := by
  have hm : (compositeMask 768053 1024 divisors)%2^1024 = 0xefffeffffbefffbffbbffffbbfffffeffeffbfbfffffffffeffeffeebfefffffffbffbefbffefbfffbfffffbfffffffffffffbfffeffaffafbfefffffeffffbfbffffefffffffffbffbffbfffeeffffefbffbfefeffeffeebffbefbbffefbbfffefffffffffbbfffeffffeffffbaebffffebefffffbefbffffbeffffffefffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment769077 : Bracket 769077 (13593635617,13593688034) → Bracket 770101 (13590986331,13591038810) := by
  have hm : (compositeMask 769077 1024 divisors)%2^1024 = 0xfffffffeffaefbebffbffffffaffbffeffaffffbfffbfbfffbfffffffbfffffffefffffffbfbfefefffffffbffbeefbffffffffbffeffaffffffffbfbffffefaffafffffefbafffffffffffffbfffefbbefffffefaffbfffffbffffffeffffbffffbfeffefefffeffebffbbffbfffffbffffffffeffbfbbfffffbeffffffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment770101 : Bracket 770101 (13590986331,13591038810) → Bracket 771125 (13588164736,13588217285) := by
  have hm : (compositeMask 770101 1024 divisors)%2^1024 = 0xfffeffffbffbefffffebfefbffbebfffeffeffbffffbffffebfffeffefffefefbbffffbafffffeffeffeffffbbeffffefffffffffffffffffefbeffbebffffffbffefbbfbefffefbffeefbfbfffbffffffffffbfebfeffffefffefffbffffffbeffffffffffaffffbfeffffefffffbefbffffbfffbfbaffbffffffffefbfebfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment771125 : Bracket 771125 (13588164736,13588217285) → Bracket 772149 (13585523533,13585576143) := by
  have hm : (compositeMask 771125 1024 divisors)%2^1024 = 0xbfbffbffffffefbfefeffeffffffffffbfffaefffffebfeffffeeffffeffffbfebfefffbfeffffffffffeffffffeffefbfffffbffffffffbefbffbfffffeffbefefbbffbffffbbffefffeffffffbfefefbbfffefeffefffffafbbfffffaffefffffffbfefffffffffffebeefbffeffffffffefbfefeffffffebfffbffffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment772149 : Bracket 772149 (13585523533,13585576143) → Bracket 773173 (13582956699,13583009374) := by
  have hm : (compositeMask 772149 1024 divisors)%2^1024 = 0xfffbefbffffffefffffeffaffffbeffffbfebafffffffbbfffffbffeffffffefeebbffffffffbfbefbbffffffffffffeffffbffeffffffffeffffbefbffffefaefeffffbffbffffffbfffebbffffffeffffefffffefffeffffbfbfebffffffffbfebfebffbfffeffbeffffefffeffffbeffffffffffafffffbfffffeffeffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment773173 : Bracket 773173 (13582956699,13583009374) → Bracket 774197 (13580183176,13580235918) := by
  have hm : (compositeMask 773173 1024 divisors)%2^1024 = 0xfffefeffeffefbfebbfbffbfffffbfebfffffbfffffbefffebfebfffffffebffbefffffeffeffffbfebbffeffefbfeffffbfffffaffbffffffffffbbeffffeffafffffafffffffffffafbbffffbfebefffffeefffffffeefbfffeffffefbffffffeffbffefbfffbfbffffefffffeffffbffbffefffffaffbfbffffebffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment774197 : Bracket 774197 (13580183176,13580235918) → Bracket 775221 (13577694216,13577747020) := by
  have hm : (compositeMask 774197 1024 divisors)%2^1024 = 0xffffffeeffffffbeefbfffffefffffefbbfbfffbefffbefffffffbfefffffffffbffffffaffbfffefffffffffbeeffffeffeffbfbafbffbefffefffffefffffffbffbffbfbbeffffbffeffffffefeefbeffffffbfeffffbffbffffbfffffbbfffffbffbfffffffffffeffffffffbeffffeefffffefbffffffffffbeefbeffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment775221 : Bracket 775221 (13577694216,13577747020) → Bracket 776245 (13575209058,13575261926) := by
  have hm : (compositeMask 775221 1024 divisors)%2^1024 = 0xffeffebfffeffffbaefffbfffbeffffaffffbffffeffffaffbfffeffffffbfffbfffffbffeffaefffbffffffeffffbfefffffffffbffbbffffbfeffffefffebfeffffbffffffeffefefffffbefbffeffaffffffeffffefffffbffeefbffffffeffffffbfefffffefffffeffffffbaffefbfffffffeffffffffefbfbfffeeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment776245 : Bracket 776245 (13575209058,13575261926) → Bracket 777269 (13572622836,13572675766) := by
  have hm : (compositeMask 776245 1024 divisors)%2^1024 = 0xffffbbeffffeffeffbfbbefeebfffbfbeffffffefbeffffffbffffffeffbfffebfefffbbefefffffbfffffefffffbffbfbfefeffbffeffffbeffeffffffffffbeeffffeffbfffffeffbfffffffbfffffbffffffbffffffefaefbffffffefefbfefffbffbbffeeffffeffffffeffefffffffefffffffbfefffffffbffffbfefef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment777269 : Bracket 777269 (13572622836,13572675766) → Bracket 778293 (13570040358,13570093353) := by
  have hm : (compositeMask 777269 1024 divisors)%2^1024 = 0xfffffffffffbeefffbfeffefffbfffffbfefffffffaffaffefbfebfffeffafffffbffefffffeffaffffffffffffffbfbfefffffefbfbaffffbffffefffffffbeffefeffffbefbfffffffffffbefbfeffffafffffaffffffefbffbffffbfefffffffffffffffbeffbffbffeebfebffffffafbfeffffeefffffffeeffffffffefe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment778293 : Bracket 778293 (13570040358,13570093353) → Bracket 779317 (13567322256,13567375322) := by
  have hm : (compositeMask 778293 1024 divisors)%2^1024 = 0xffffffffffffbfffeffbfbfefffffffefffefffbffffefbffffbfeffffeffefbfffffbfffeffbfbfefffbfffbffbfffefbffefbbfffffbebfffffbfffbffbfffffefffefefbbfffffefbfefeffaeffefffbbffffbfeffffffffeffffbffbfbeffeefefbfebbffffffffefffffffbffffefefbefbffffffaefffffefffbefbeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment779317 : Bracket 779317 (13567322256,13567375322) → Bracket 780341 (13564817056,13564870187) := by
  have hm : (compositeMask 779317 1024 divisors)%2^1024 = 0xffffbffffffffbffffffeeffffeffbffbfffebffbeffbffffffffbfbfffffffffffffeffebeefeffffffffeffaffbfffffffbffbffffffbffbfbeefffffffeffbffffffefbffffbbeffebfffbfffffbfbefffffffbaffffffffeefeffbebffbeffaffffbffbfefffbfffeffefffffffffffffffeffffffffeffffeebbeffebff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment780341 : Bracket 780341 (13564817056,13564870187) → Bracket 781365 (13562037860,13562091058) := by
  have hm : (compositeMask 780341 1024 divisors)%2^1024 = 0xfefbfffffbeffebeffffbffbfffffbbffeffefbffbffffffbfbfffffbfebfefbfffffbfffefbffbfbffffefffbbffbfffebfefefffffbffeffffffebfefefffebfefeffbefefbbfffffffffffffffeffebffbfefffbbfbbfffeffffbfffeffefffbbffffffefffffffbfffffbffffffeffefffffeffeffffeefefbbfbfffffbb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment781365 : Bracket 781365 (13562037860,13562091058) → Bracket 782389 (13559124054,13559177324) := by
  have hm : (compositeMask 781365 1024 divisors)%2^1024 = 0xbeffbfffffffbfeffffbffefffffffbbffbffffbffbfeffffafbfffffffebeefefbfefbffffbbffbffeeffffffffffafbaffbffeebeffbfffffffbffffefefbfffbefeffffffffafffebffffffbffffffefeffefffffffffefeffeffffffebffbffbeffefffffbfbffffffbfbbebfffeffaffffffeffffefbbffeffaffbfffeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment782389 : Bracket 782389 (13559124054,13559177324) → Bracket 783413 (13556768924,13556822254) := by
  have hm : (compositeMask 782389 1024 divisors)%2^1024 = 0xfbffffffbeffebffffefefbeffffffffbffeffaffbffffbffffffeebfffffffffafbefbfebffffffeffeffffffffbffffbbfbbffeffaffffbffffeffffeffbffffbffffffeffeffbfffffffffffbfbefffffffffffffbffbbfffebfffaffbfffefffffffbffffffeffffffffffbffffbfffeefefffeffeffffbffeffffffffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment783413 : Bracket 783413 (13556768924,13556822254) → Bracket 784437 (13554071396,13554124791) := by
  have hm : (compositeMask 783413 1024 divisors)%2^1024 = 0xfffbffafffffbfbefbfffafffffbefeebfffffbfffffffefbffeffbebffffffaffbfffefffffeffefefbeffbeffffefffffbffffffefffffffffffffefffffbffffffffffffefefffffffffeffffffbbebbebffbbffefbeeffebffbaffaffefffefffbefffffbefffbffffffaffeeffffeebfffffffffbffeffffffffffffefe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
