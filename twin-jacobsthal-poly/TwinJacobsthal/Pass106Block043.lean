import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment847381 : Bracket 847381 (13400950551,13401007974) → Bracket 848405 (13398801199,13398858679) := by
  have hm : (compositeMask 847381 1024 divisors)%2^1024 = 0xfbffbbffffbbffffffffefffffefffffeeffffbfffffbffeffaffffffefffffefbffbfbbfffefffbffffffffbfffffffeffffeebffffebfffeffeefffbfffeffffbffbfffeffffffffeefffffebffffffffffeffebfffffbeffbefeffbeffffffffefffbeffeffeffffffefbefbffbffbfbefffefffffefffffffbffffffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment848405 : Bracket 848405 (13398801199,13398858679) → Bracket 849429 (13396244429,13396301978) := by
  have hm : (compositeMask 848405 1024 divisors)%2^1024 = 0xbfbffffffbfbffffffeebffffffffbfefffffffbfffeffeffffaefffbeffffbfffeffffbffbbfbfffbefffbffffeffebffffffbfffffeffbfffffbfffefefbaffefffefffbffffefafbbfffffffbbefaffbfffefffbfefffffefbfbfffeffbffffbbffeeffffbffbebffbffbfeffffefbfffffffffefffefbeffffbffefbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment849429 : Bracket 849429 (13396244429,13396301978) → Bracket 850453 (13393754470,13393812088) := by
  have hm : (compositeMask 849429 1024 divisors)%2^1024 = 0xfffbefbfefffbeefbffefffffaffefbffffffaffffffebfefefbbffeffffbbfffefeefffffffbfbeffeffffffeffeffffaffefbfefbeffeffefbfffefbfffffbffbfbeffffffffbffeffeffffbeefffffffffffffefbbffffbfebbeffffaffbfffffffffefffffffffffebefbeffbfffffffbeffbfffffffffefffbeffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment850453 : Bracket 850453 (13393754470,13393812088) → Bracket 851477 (13391551257,13391608937) := by
  have hm : (compositeMask 850453 1024 divisors)%2^1024 = 0xfbffffeffffffbbeffefefbeffffbbfbfffffbeffffbeeffffefbeffbffbfbffffefbeffffefbffbefffffbffeeffffefbffffffefbfefefffefefffffffbefffffbfbfeffffffffefbffbfffffeeffffffbfffbfffffeffffffeffffffbfffbffffbffbeffffffffefbfffeffffffffffbbffffffefefffffffffffefffffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment851477 : Bracket 851477 (13391551257,13391608937) → Bracket 852501 (13389350837,13389408576) := by
  have hm : (compositeMask 851477 1024 divisors)%2^1024 = 0xfffffffffbeffffeffbfffeffffbfffffbffffbfffffbffffeffebfffffbbefffbefffffbffafbffbffbfffafbbfffeffffefffffbfffffffffefbfffebfffffffffbffeefffffffffffffbfbfeffffbffffbbfbfefeffaeffffffffeffeffffbfbfffffffeffefbffbffbfbeffbffffbefffffeeffffeffeffffbffbfffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment852501 : Bracket 852501 (13389350837,13389408576) → Bracket 853525 (13387153340,13387211139) := by
  have hm : (compositeMask 852501 1024 divisors)%2^1024 = 0xfffffffeffeefffffffffbfebfffffbfffbffffffeffffbffffbffffffafbfffffffffefffffefbffffebffffffbfffffeffbffffbffbffbffffefefffebfffffbfefefffffffbefffefffffeffffeefeffbffefbbffeebfffeffbefffffefbefaffffffffffffffefffebfeffffeffffbeefffffefaffefbaffffffffefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment853525 : Bracket 853525 (13387153340,13387211139) → Bracket 853586 (13386996498,13387054300) := by
  have hm : (compositeMask 853525 61 divisors)%2^61 = 0x1fefbfffffbbffef := by decide +kernel
  apply segment_sound_trim (width:=61) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment853586 : Bracket 853586 (13386996498,13387054300) → Bracket 853587 (13386996498,13387054300) := by
  have hm : (compositeMask 853586 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment853587 : Bracket 853587 (13386996498,13387054300) → Bracket 854611 (13384582894,13384640764) := by
  have hm : (compositeMask 853587 1024 divisors)%2^1024 = 0xffefbeffffbffffffffbefffffffffffeffefafffeffefeebfeffffeeffffeffaffffbeeffffeeffffffffefbffffffffffbfffffffffeffeffbfbffbeffeffefbbefffffffbefafbfffbfffeffffbffbffffbfffbffffbfebffbfffbffffffefbffeefbefefbffffffeeffffefbfffbffeffbeffffaeffffffbfffffffffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment854611 : Bracket 854611 (13384582894,13384640764) → Bracket 855635 (13382454358,13382512288) := by
  have hm : (compositeMask 854611 1024 divisors)%2^1024 = 0xfffeffefbffffbffffffffffffefbfeffefffffffefbffffffeefeffffbbefffbbffeffffffefffbeefffbfffbebffffffbffbfbfffeefeeffffffffffeffeffefffffffbfeffefaffffffefffffffefbffffffefbefffffaebffffebfffbffbffffbfffffffffefbffffffefffffeffffbfffbffffffeffffffffeffffbfbbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment855635 : Bracket 855635 (13382454358,13382512288) → Bracket 856659 (13379953539,13380011537) := by
  have hm : (compositeMask 855635 1024 divisors)%2^1024 = 0xffbffbfefffffffffffffeefffbaffffbfeffeffffeefffbfeffffbffffbbeffffaffbffbfffefeffbfffffbfbffffebffffffbfbbfffffbfffffefbffbfffbefefbfffbeffeffffbfbffbbffefffffbfffffbfbeffffffffeffbffeeffffbffafffffefbefffffffbfffffffefbfffffffffebaefafbbffbffeffeeffffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment856659 : Bracket 856659 (13379953539,13380011537) → Bracket 857683 (13377518576,13377576641) := by
  have hm : (compositeMask 856659 1024 divisors)%2^1024 = 0xffebeffbfffffbfffffffffffafbafffeffeffffffbfffffffffeffefbffffeffefeefffffffffbffbfefbfbffbffbffffefbfbeffffbffffffbfffebfffffffefbfffffbffffffefefffebffbfffbefeffafffebfffbfffffbffffbeeffeffffbebbffffffffffbefbfeffffaffeffaffffffeffffffbffbbefeebbffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment857683 : Bracket 857683 (13377518576,13377576641) → Bracket 858707 (13375305118,13375363246) := by
  have hm : (compositeMask 857683 1024 divisors)%2^1024 = 0xfbfeffffbfffffffffefeffffffffbffbffeffffffffefffffefbfffeffeefbfffffbefffffffbfffffbfffffffffffffbeefbfbffbffbfefeffafbfefbfffffffffffefbffbffffefffbfebfffeffbffffffefffbffffffbffffbbffeebafffffbfffffefbfffffbefffeffeffefbffbffffffffffffffbebbffeffaeffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment858707 : Bracket 858707 (13375305118,13375363246) → Bracket 859731 (13372939103,13372997300) := by
  have hm : (compositeMask 858707 1024 divisors)%2^1024 = 0xfffffbffbfffaffaffbfffffbffeffbebfffffbfefafbfffffffffbffffbfffbfffeffefffbfefffffffbffbfbfebfffffffffbfffffbfffebbefeffbfffffeffbfffffbfbffffffffffffffbffbfffaffbfffffbebffbeffffffefbfbffffffbfbfeffeffefeffefffefbfffeffffbfbffbbffffffeffffbefbfbffffffffba := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment859731 : Bracket 859731 (13372939103,13372997300) → Bracket 860755 (13370607440,13370665702) := by
  have hm : (compositeMask 859731 1024 divisors)%2^1024 = 0xbefffffffffffbffbfffffefffefbfffefffbfefbffaffbfffffeffbffffbefbffffefffffffffbfffefbbffefbfebffbffbeffbfbfefbebffbefffffeffbfffefffffffffffffffffffffffeffffffbbeffffaffbefeefefffffbfffebffffefbfbfffffffefbefefbffffefffffffbfbbfbfffefffffaffeefffffffefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment860755 : Bracket 860755 (13370607440,13370665702) → Bracket 861779 (13368278867,13368337194) := by
  have hm : (compositeMask 860755 1024 divisors)%2^1024 = 0xffffbfffeefbffefffebfefffffffeffefffffffbbffeffbfffefeefeefbfffffffffefaffffffffffffebbfffffffffefffffffbfbefffffffbfffefbffffffffffffeffffbffffefefffffeefffffefeffbffbffffbeeffffefbfefbeffefbffbffffffebffbfffaffafbbeffffeeffffffbfffefffffefbbfffebfeffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
