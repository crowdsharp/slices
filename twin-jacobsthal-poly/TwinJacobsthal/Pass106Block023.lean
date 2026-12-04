import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment536223 : Bracket 536223 (14346035030,14346072513) → Bracket 537247 (14341171231,14341208789) := by
  have hm : (compositeMask 536223 1024 divisors)%2^1024 = 0xfbfbffbfffffbeffbffbffbffeffbeffffffffeffefeeffffffbbfbeffeefaffbfffeffffbefffbbefbfbfffefffffaffbfbfeffffffffebfeffebafffffbefffbfebfffeffeffbeffffeffffbffbffbfffbffffffebffffffaffffbbfffeffeffefbfbaebfffefffefefffffbffffbbffffffeffeffffbefafbefffffeffbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment537247 : Bracket 537247 (14341171231,14341208789) → Bracket 538271 (14337598349,14337635961) := by
  have hm : (compositeMask 537247 1024 divisors)%2^1024 = 0xefeffafffffffffffaffffffffeebeeffffeebbfffffbffefbffffebffffffeffffbfeffffffffffffbffffefbffefffefbfffffbefbffffffeffffbefbfbbffffbeefffffffbefffffefbffbfffffbfffffeffeffeefffbffffeffffefffffffbffffffffffffffffffffbfebffffefbfffffeeffefffffeffffefbffbfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment538271 : Bracket 538271 (14337598349,14337635961) → Bracket 539295 (14333341137,14333378821) := by
  have hm : (compositeMask 538271 1024 divisors)%2^1024 = 0xbfffffafbfffffbbffeffeffffffffeefefbffbffbfffaefbfbbfffffffffefefffffffbefffeffffffffffeefeefbffffffffffbefffffffbffbefbfffaffbffbefeffeffefffebfebffbffffffffffebffffffbfffffbfbfeffefbfbfffffbeefafffffefbfefffbfffffffeffeffebffffffeffbfffffafffffbebbffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment539295 : Bracket 539295 (14333341137,14333378821) → Bracket 540319 (14329624209,14329661952) := by
  have hm : (compositeMask 539295 1024 divisors)%2^1024 = 0xffefbfffeffebfffeffffbfffbffefffefafbeffbfbfeffffaffffbffffeffffbffffbfffffffffffbffffffffffeffffffbffffebfffbfffefffbeebfffffffffbffefffffbfffefffbeffafffffeffbffeffbffafbbfbfffffffffffbfffffffffbfffffaebffffefffffffafffffffffffbffbffffffffeefefffebfebeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment540319 : Bracket 540319 (14329624209,14329661952) → Bracket 541343 (14325703170,14325740975) := by
  have hm : (compositeMask 540319 1024 divisors)%2^1024 = 0xefffffffbfbfffeffeeffffbffbefffbfffbfbffbffffffbffbfbbfffffffbfeffffffbffbffffeffffefbffbffffffbffffffffffffefbfffffbefeffeffffffefffbefffffafbbfffefffffffffbfefbebfebfffffffffffbfefaffeffeffbfffebfffafffffbebfffffffffbfbfffffbbfffffffffebefbbeffffaeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment541343 : Bracket 541343 (14325703170,14325740975) → Bracket 542367 (14321262088,14321299965) := by
  have hm : (compositeMask 541343 1024 divisors)%2^1024 = 0xffffffffffefffffefbffbfffebfefffbfffeffeffbfbefffefffbbfbfefeebeffffbfebfefeffbfffffeebffffefaeffffefffefffffeffffffbffbffffffefffffbefffbfffeffffbbefeefffffffefbfeffefbfffffbfbbfffffeffffbfffffbfebefffffaefbebeffeefffffefffbffffefefffffbfffffeffbffbebffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment542367 : Bracket 542367 (14321262088,14321299965) → Bracket 543391 (14316936669,14316974622) := by
  have hm : (compositeMask 542367 1024 divisors)%2^1024 = 0xfeeffffefbbfbffffffaefeffafbffffefbffbfbeefbffefffefffffebbfbeefeffffbfffbffffffffbfffffffbfebfffeffefbffffffeefefbfebfeffffeffffbffffffffbeffbfffffbefeffeffbffefffffeefbffffbeefffffffffffffffffffeeffefeffeffbeffebbffefffffbfbefffefbffefbfffffffffbffffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment543391 : Bracket 543391 (14316936669,14316974622) → Bracket 544415 (14313146567,14313184583) := by
  have hm : (compositeMask 543391 1024 divisors)%2^1024 = 0xffeeffffffbefffffffffffffffffffffebbffeffffffffefffffefffefbefffffffefbbefffbfebfffffffffffffffeffbfbafbbfffffeefffffffffbfffeffbffaefbeffebbffbffefffefffbaefffbbfffffffffffffbeefffbfefeffafffffbffffbeefbfbfffffffffaffefffffffbefbfffffffeffffffffeffffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment544415 : Bracket 544415 (14313146567,14313184583) → Bracket 545439 (14309574627,14309612698) := by
  have hm : (compositeMask 544415 1024 divisors)%2^1024 = 0xbfbfffffffffefffeffffffffffbffffffffefffffeffbfffefeffffbfefffbffffffbfffebfefffbfffffbafffffefbfffffbbeffffffffffefffebfffffbfefefffefbfbeebfffbfffffbfffffbefffbffbfeffebffffffeebbfffefffffffefffeffffeefffbffbffffffffffffbeffffffbbffbffeffbeffffefffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment545439 : Bracket 545439 (14309574627,14309612698) → Bracket 546463 (14305433789,14305471922) := by
  have hm : (compositeMask 545439 1024 divisors)%2^1024 = 0xbffffffffffffffffeffffbefbfbbfbfffefbffffffbeffffeffbffafbffffefffbfffefbffffebffbffffffbebbfffffeefffbefffeffebfffbfffffffffeffefefbbffbeffefbffffbfeffffefffeffffffffebfffbffeffafffefeffefffffffffffeffeefbffffbbfbfeffffeffffffebeffbefbfffffbffefbbfffffbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment546463 : Bracket 546463 (14305433789,14305471922) → Bracket 547487 (14301668170,14301706368) := by
  have hm : (compositeMask 546463 1024 divisors)%2^1024 = 0xeffeffffbffbffffffeffebfefffbbebbffffffffbffffbfeffffafffffbfbbfbeffffffffffffefffffffefbffbfffefbbeffffffbfffffbfffbffefffffffbfefbffeefbfffeffffffbffbffbeeffffbffffffffffffffbfffffffffefeffeffbfffefefbeffbfffeffeffebbffeffeefffbffffefffffefffbffffffeffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment547487 : Bracket 547487 (14301668170,14301706368) → Bracket 548511 (14297545109,14297583372) := by
  have hm : (compositeMask 547487 1024 divisors)%2^1024 = 0xfebffbffffffafbffbfffefbfefefbffffefeffeefffffefffbfffeffffffeffffeeffefbfbffbffbffffffffbfeffffefbfffeffbefffbfeffffeffffffffeeffffffffffbeffffffffffbfbffbfffeffffbbfffefeebffffffeffffbeffbefbffeffffbffffffbfffebfffeeffefeffbfbfffefbfefefffffbfbfffbffafbe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment548511 : Bracket 548511 (14297545109,14297583372) → Bracket 549535 (14293326822,14293365152) := by
  have hm : (compositeMask 548511 1024 divisors)%2^1024 = 0xbfffbebefffffbfffffffbeffeffbfffeffeffefffffffffffefeefbfffffffbffffebfeffffbfbfffeffbfffffaebffbfeffffbfffffbebfffeffffffffbffeefaffbffffffffefbbfffffeffffbefbbfffffbfbfefefbaeffffffffefeffeffbfbbffffffeffefffbeffbefffbffffffbefffffffeffeffeffbffeffbffaff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment549535 : Bracket 549535 (14293326822,14293365152) → Bracket 550559 (14289273462,14289311860) := by
  have hm : (compositeMask 549535 1024 divisors)%2^1024 = 0xfbffbfeffefbfffffbfffebffbfefaffefffffffffffeffbfffefffbffffffbffffbeeffeffffffbffffffafffffbfbbfbefffffeffaffbefffffffffbfebffbffffeffffaffffffebffffffbefbfffffeffffffefbffefffffefbfffbfffffffffffefffebfebbffefbefbfefefffeffffbebfffefffeffffaffffbfffaefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment550559 : Bracket 550559 (14289273462,14289311860) → Bracket 551583 (14285125119,14285163588) := by
  have hm : (compositeMask 550559 1024 divisors)%2^1024 = 0xbffbffbfbeeffffefffefffbefffffbfffeffffefffeffffefbfffefffefeffffbfefffbfffbffbffffffffaffeffeffbfffeffffffffefffbfffbefefbfffffbeeffffeffeffbffefbbffffbbfbfeffebffffffbeffffffffffafffebfeffffaffbffbfffffefbfffffbffbbffeffeffefffebbefffbeffbffafffffffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment551583 : Bracket 551583 (14285125119,14285163588) → Bracket 552607 (14281244296,14281282832) := by
  have hm : (compositeMask 551583 1024 divisors)%2^1024 = 0xffffbebffffffbfffffeeffeffffaffbfbbfffffffffffffffebbfffeffffffbffbfffffbfffbfffeffefeeffffafffffbfffffbffeffffffffffbfefffbeeffebffffffefbefffebfffeffbffffbfffeefeffffbeffbebfffffffffffbffbefffffffbbfbffffffbefffbfeffebefbbffffbbfffeffefafffffffffffffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
