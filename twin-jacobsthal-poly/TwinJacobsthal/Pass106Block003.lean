import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment243187 : Bracket 243187 (16232945972,16232963881) → Bracket 243328 (16231611313,16231629231) := by
  have hm : (compositeMask 243187 141 divisors)%2^141 = 0x1fffeffbffffffffeeffffefbeffffbefbff := by decide +kernel
  apply segment_sound_trim (width:=141) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment243328 : Bracket 243328 (16231611313,16231629231) → Bracket 243329 (16231611313,16231629231) := by
  have hm : (compositeMask 243328 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment243329 : Bracket 243329 (16231611313,16231629231) → Bracket 244353 (16220565083,16220583073) := by
  have hm : (compositeMask 243329 1024 divisors)%2^1024 = 0xbffbeffffeffaefbffffffefefbbfffffaffffbffffeffffaffbeffefeffeffffbbffffffffffbfeffeffefbffefffeffffefffffbffefbffffeffffbfbefbffbfeffffeffbffbeffeffffffffffffffebaffffffebfffffbbffbfbfefffffebbefffffefffbefbeefffffffbfbeefefffffeebfeffffaffbfffffbfffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment244353 : Bracket 244353 (16220565083,16220583073) → Bracket 245377 (16209437652,16209455714) := by
  have hm : (compositeMask 244353 1024 divisors)%2^1024 = 0xfffffffffbfffeeffffbfbffbfefeefbfffffffffeffffffbeebffffeffffafffffbffffbbffbfffffffbeefbfffffefffffffffefffbbffffffffeefeffeeffebfffaefffffeffffffbefffffbefbffeffeffbfbffbbfffebffffffaefffbfffbefefbfffbefefbfffefffffbffeffeffbfbefbffffefbffbfbbeffebffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment245377 : Bracket 245377 (16209437652,16209455714) → Bracket 246401 (16198102478,16198120607) := by
  have hm : (compositeMask 245377 1024 divisors)%2^1024 = 0xffbffffbfeffefbffeffaffffffeffefbffffbbeffffbefefbfefbffefbfffbfffebfebffffefffffefffffefffffffefbffffefaefffbffffefffffffaffafffeffffbffaffffffefffffffefbffbffbefbeffffbbfbffffffaffbfffefffbfebeffffffebbfffffaffffffefbebeffefffffeebfffffffeffffafbbfffefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment246401 : Bracket 246401 (16198102478,16198120607) → Bracket 247425 (16187346935,16187365135) := by
  have hm : (compositeMask 246401 1024 divisors)%2^1024 = 0xeffefffebfeffefbffffbaffffffefefffffbffffbfefeffefbffffefeffbfffffffffeffffffffffbffbffeebffffffffbfffffbefffffbfbfffffbeefafbbefbfbfeffffffffffffbefffefafbfefbefeefffffffbfbfffeebfffefbffffeffffaefffffebbfbffffefeffeffffbffbbffaffefffffeefffffffbffffffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment247425 : Bracket 247425 (16187346935,16187365135) → Bracket 248449 (16175730135,16175748411) := by
  have hm : (compositeMask 247425 1024 divisors)%2^1024 = 0xbeffbfffffbeffeffffbffefbffffffbefeffbebfffffbfefffbffbffffffaffeffaffbeffffeeffffaffffbfeffefbfbefbfefeffefffffaebfffffffefffbbfffffeffeffeffbeffffefbfffefffebffbfffeffaffbffffbfeffefbffeebfffffffffafffeffffeebaffbffbfffffefbfffaffbfffefffffffffbffbffbeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment248449 : Bracket 248449 (16175730135,16175748411) → Bracket 249473 (16164558409,16164576762) := by
  have hm : (compositeMask 248449 1024 divisors)%2^1024 = 0xffbffeffaefbebffffefffbeffbfffffeffeffefbfffffbffffffeeffffeeffefbffbffbefffffffffbfebbffffbbefeffbffffbffffeffffefffffffbeffbffffffffffffffefbfebbfbfebeffbffbffbefefffefefbbfffffeeffefffbbffbeffffbfffffefffebffbeffeffeefbfbfeffffffbeefffffeffffffbeeffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment249473 : Bracket 249473 (16164558409,16164576762) → Bracket 250497 (16154989555,16155007975) := by
  have hm : (compositeMask 249473 1024 divisors)%2^1024 = 0xfefffffffffbfefeffbffefbfffffffffeffffbffffffffbefffffbffbfbefffffffffffffbffffffefffefbfffffbffeffffbfffefffefafbefbbffefbfffefffebbffffbbffffbffbffffffeffbfbaeffffefbfffbffeffffbfffbffeffeffbeffffbfffffefbffbffbfffffffffbffeefbffffbffffebeffeefffbaffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment250497 : Bracket 250497 (16154989555,16155007975) → Bracket 251521 (16143539401,16143557899) := by
  have hm : (compositeMask 250497 1024 divisors)%2^1024 = 0xbeffeffbfbeefbfffffbefaffefffffefbffffffbefbfffffbfffffefbbfffffaefffffebfebfffaefbffafbffbfefbfffffeffffbffbeffbfbafbfffefffffffbfefffbfebbffafffffffbffffffeffffbbffeffeefefffefbfbefbfefffffebfebffbeffefbfefbefefffffffbfffffbffffffffbfffffffffbfffffffffeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment251521 : Bracket 251521 (16143539401,16143557899) → Bracket 252545 (16133166065,16133184632) := by
  have hm : (compositeMask 251521 1024 divisors)%2^1024 = 0xefefffffeffffffeffffbefefbffbffbfefeffbfbfffffbfffeffffbbeffffeefbefffffeffffeffbffefffeffefeefbefbfbbffffffffefffffbfffffffffefeffeeffeffffbffafffffbebffffefffbeefbfbfffeefffbfebffffeffffaffffffefffffefffffffbefffffefffbfefffbfffaffaffffffffffbeffffbbefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment252545 : Bracket 252545 (16133166065,16133184632) → Bracket 253061 (16128316753,16128335354) := by
  have hm : (compositeMask 252545 516 divisors)%2^516 = 0xffeffffffffeffbffffbbfbffffeffeffffbebffbefbeefefffffffffebbefffffffffbffbefffffefbbffeeffffbfffffbfffffefffffefbbfffefbfffffbfff := by decide +kernel
  apply segment_sound_trim (width:=516) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment253061 : Bracket 253061 (16128316753,16128335354) → Bracket 253062 (16128316753,16128335354) := by
  have hm : (compositeMask 253061 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment253062 : Bracket 253062 (16128316753,16128335354) → Bracket 254086 (16117255647,16117274331) := by
  have hm : (compositeMask 253062 1024 divisors)%2^1024 = 0xdffdffff7df5ffdf7fffddf7dffff7fffd7ff7fffdff5f7ffffdfddfff7ffffffddfdff7ff5ff7f7dffdff7f7fff7ffdfffff5ffff7fdffd77ffff75f7ffffff7dfff7fdf7dfffffdf7f7ff7ff7ffffdfdf7ddf7ffffffdf7ff5f7ff7dfffff7ffdffffffff7fffffddfff7ffffffffffffffffd77ffff7fffff7dfffff7fffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment254086 : Bracket 254086 (16117255647,16117274331) → Bracket 255110 (16107385518,16107404271) := by
  have hm : (compositeMask 254086 1024 divisors)%2^1024 = 0xdff7ffdf7dffff77dffffddffdfff7dff7dfddffff7ff5fffdffdffdfdf77ff7fffff5dfffffdffdfdf77ffff7df7fd7fff7ffdffffffffddffdffffddfffffff7ffffffff7ffff7fffdffffffd7ffffff7ffdff7fffff7dffff7df7f7fffffffff7ffffffdfdff5fffff7f7ffffffff75ff7fffdffff7ffdf7ffffdffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment255110 : Bracket 255110 (16107385518,16107404271) → Bracket 256134 (16096299197,16096318024) := by
  have hm : (compositeMask 255110 1024 divisors)%2^1024 = 0x77f77fffff7ffdfffff7f7fff5ff5fffffff7ff75ff7ffdfffffdd7fdffffdff7f7fdfddf5ffffffffdffffffffddf7ffdff7ffff77ffffffdffdfdf77f77ffff77fffff5fffdffffdffffffdf7dfddffdfff75ff7ffdfffffdf7ffffffdffdff7ff7ffff7fff7ffffffffffffdf5dfdfffff7f7ff75ff5f7fffff7ff77df7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
