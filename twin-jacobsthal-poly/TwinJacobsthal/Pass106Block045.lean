import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment878163 : Bracket 878163 (13331077111,13331136472) → Bracket 879187 (13328710516,13328769944) := by
  have hm : (compositeMask 878163 1024 divisors)%2^1024 = 0xfbffafffffeffbffefbfefbfbffffffbffffffefefffefbffafffffffbbffeffbffffffffbffffbbeffefffbaffbfffffbfbefbffffffbefbfffeffffeffffbbffeefeffbffbfbffbffbbffffbefffeffeffffffbfffffbffffefffbfefffffefafffffeffbfffeffffffffffffbfefeefefffffffffeffffbffffbbefeffbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment879187 : Bracket 879187 (13328710516,13328769944) → Bracket 880211 (13326377361,13326436858) := by
  have hm : (compositeMask 879187 1024 divisors)%2^1024 = 0xffefffffffffffaffffbeffffbffbefffffaffbffeffeefbffefbffffefbffbfbffbffffebffffffffbfffeeffffeffffbbfffebffffffffffffefffffbfbafbfebfefbefbfbbffffbefbfefffffebffffffbffefbfefffffffbffffffffbfbffffffffbffbfeffffeffffbfebfefffffffeffeeffebfeffefeffeffffffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment880211 : Bracket 880211 (13326377361,13326436858) → Bracket 881235 (13323865803,13323925373) := by
  have hm : (compositeMask 880211 1024 divisors)%2^1024 = 0xbffeffeffbeffffaffeffeebffffeffffefffffbefffbffffffbffbfbeffbffbffffbfebfefffffffaeffffeffeffbfbffffffeefbffafbfffffffffefffffaefffbeeffefbfbefbfffffffffffffefffbfffaffefbfebfeffefbfffffeefffffffffffffeebffbfffffffffefbffbefbeffffffebfffefffffeffafffffeefe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment881235 : Bracket 881235 (13323865803,13323925373) → Bracket 882259 (13321720251,13321779881) := by
  have hm : (compositeMask 881235 1024 divisors)%2^1024 = 0xfaefafffffffffeffefefbbffbfffeffffffffeffffeffeefbffefffebfebffffffeeffffeffbffefffffbeffebfffffffffffbfffbffffbfffffffeffffffffefffbfffeeffffffbffbefffffbffffffefffbeffffffffffffebbeffffbffffffebafffffbffbffffbeefffbfffffbffbeffffbeffbefffffffffbbffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment882259 : Bracket 882259 (13321720251,13321779881) → Bracket 883283 (13319517235,13319576923) := by
  have hm : (compositeMask 882259 1024 divisors)%2^1024 = 0xefbfffffafbbebffbbffffbefffffeffffffffffbbebfffbefffbffbffbffffffffbfffffffeffefbfbfeffffeffbefffffebbffeffeffffffeffffffffffefbffffeffffbefefffebbffffffffefbffffefffbfffefbeffbeffffefffffbffbfffffeffbffffbfebfefbfffffffffebffbfefefffffffffffbfffffbfffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment883283 : Bracket 883283 (13319517235,13319576923) → Bracket 884307 (13317317045,13317376798) := by
  have hm : (compositeMask 883283 1024 divisors)%2^1024 = 0xfffbeffffafffefeffeeffffffbfffeffeefeffffffebfffefffffeffbfbffbffffffbfffefeffeffefbbefffffffbffbfffffffbffbefffffffffffffffefffffebbffefffffefbffbfffeebefffffefbffffeffefbfbfffffffebffffffbffbffffbffffffbeffeffffeffffbbeffebffbeffffffffbffeefeeffffeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment884307 : Bracket 884307 (13317317045,13317376798) → Bracket 885331 (13315210050,13315269863) := by
  have hm : (compositeMask 884307 1024 divisors)%2^1024 = 0xfffffefbffbfffffefbeffefbfefbffffffeffffbebffffffbeffffeefbefefffffbffffbfffefffffeffefbbfffefefffffffbffffeffffbfffffbfffffeefffbfeffebffffffffffeffffffbfffefbfffffbfffeffffffffbfffffaffefbffffffffbffffffffbbebefffffffbffbbffefbffffffffffebeffbffbffffbfeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment885331 : Bracket 885331 (13315210050,13315269863) → Bracket 886355 (13312835326,13312895207) := by
  have hm : (compositeMask 885331 1024 divisors)%2^1024 = 0xfbfebfffffbefffffeffefffffeebfffffffffeffbebbffeffffffffbffbffffbffffffbfffffeffeffafbefffefffbeefaffeeffefeeffffffbbebffbffffffefffebfefeffafffffbfffffffbbefbfbfffffffefffffffffffffeffeeffffbffffffffafffffbffbfbefbfefffbfffffbffffefbfffefbfbeffeffeffffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment886355 : Bracket 886355 (13312835326,13312895207) → Bracket 887379 (13310643772,13310703721) := by
  have hm : (compositeMask 886355 1024 divisors)%2^1024 = 0xbffffffffffbfeffeffffefffffafbffffffbffffffeffefffbeffffbfebffffffbffbfbfffffbfebfffffffffbfffefbefafbafffffffffffffbbfffefffffefefffffffffeffefefbfffbfffefeefbfffffffffffffffffeeffefefffffeffafffefeffffffffafbbfffebeffffbffffebeffbffffbafbfffffffefbffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment887379 : Bracket 887379 (13310643772,13310703721) → Bracket 887729 (13309713990,13309773968) := by
  have hm : (compositeMask 887379 350 divisors)%2^350 = 0x3ffbfefbfbffbfebfebeffbfbbffbfffeffffbfbafffffeffbffffffeffffeeffffeffbfbfffefffffaffeff := by decide +kernel
  apply segment_sound_trim (width:=350) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment887729 : Bracket 887729 (13309713990,13309773968) → Bracket 887730 (13309713990,13309773968) := by
  have hm : (compositeMask 887729 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment887730 : Bracket 887730 (13309713990,13309773968) → Bracket 888754 (13307526452,13307586494) := by
  have hm : (compositeMask 887730 1024 divisors)%2^1024 = 0xdfff7fff7ffffffd7dfffff5f7fff7dfdffffffffffffffff7fff7f7fffffffdf7ffdff7ff7dfdffddfff77ff7f7fff7ff5ffffffffddf7fffffdfffdfdf7fdffffffffdfdfffffdfffd77ffdff7fffff7dffdfff7fff5ffdffffffffdff7ff5fffffffffdf7fffd7fdfdffffffffdffff7fd7fdfdffffffffffffffdff7dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment888754 : Bracket 888754 (13307526452,13307586494) → Bracket 889778 (13305341672,13305401778) := by
  have hm : (compositeMask 888754 1024 divisors)%2^1024 = 0xff7ffffdffffdfffffdd7fdfff7fff7fffdfdffffffff7f7fdffffffffffffffdffff7ff7f7ffffff7ffdff7fffdffffdffff7ddffd7ff7fdfff77ffff7fdfdff7ffdff7fffffdffffffff7dfffffffdfffdffffffffdf7ff7fffdfdd7fdffffff77f7dfffdf5ffffffdffd7ffffffdfffd7ff7ffffffdffff7fdf7ff5f7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment889778 : Bracket 889778 (13305341672,13305401778) → Bracket 890802 (13303398885,13303459044) := by
  have hm : (compositeMask 889778 1024 divisors)%2^1024 = 0xf7f7ffffff7fffff7ffff7ddfffffdffdfff77ffffffffff7ff7fffffffdffdfdffdfffffff7fffffffdfdffff77f7fdffffffffff7dfffffffff7fff7ffdffddffffffffffff7dff7ffffffffff7fff5ffdffff7fd7ddfffffdffffdff7fffffdfffdfdf7fffffffdf7dfff7fff7ff5f7fdffd75ffffffffff7ffffffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment890802 : Bracket 890802 (13303398885,13303459044) → Bracket 891826 (13300891591,13300951825) := by
  have hm : (compositeMask 890802 1024 divisors)%2^1024 = 0xdf7f7fd7ffffffddfff7dffffffffdffffffd7fff5ffddfff7ff7fff7f7dff7dfdd7dffffffd7ff7fff5df7fffffffffdffdf7ff7fffd7fd7ffffff7ffff7dffdfffffdff7fffffdffdfffdffffffffffdf7ff7fdffff7ffffffd7fdfffffdf7ff5fffffff7fff5f7fffff7df7fff7f7dffffffff7df7ffdd7fffdff7ff7ff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment891826 : Bracket 891826 (13300891591,13300951825) → Bracket 892850 (13298655850,13298716150) := by
  have hm : (compositeMask 891826 1024 divisors)%2^1024 = 0x7f7fffff7fffffffd77ffdf7fdfff7fffff7fffffffffddf7ffdfffdffff7df7fffdffffdf7dfffdfdff7fffffff7fdfff7fffdf7ff7ffffffddfffffff7dfffffff7ffffffdffffddf7f77ff7fffdfffffff7ffff7fdf7ff7fffdffffdf75ffdfffff7f7ffffdfdfffff7dfdfffdfffffffff7dfffdfdf75ffffffdfdfffff5 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
