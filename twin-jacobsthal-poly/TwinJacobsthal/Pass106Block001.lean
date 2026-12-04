import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment215169 : Bracket 215169 (16556756421,16556772411) → Bracket 216193 (16544478465,16544494520) := by
  have hm : (compositeMask 215169 1024 divisors)%2^1024 = 0xfffbefffefefffefbfbefbbffbffffbfefffffefffbfffffffffafffffbefffbffbeffeffbefffffffbefbfbfefbfffffeeffffffbbffefffefffbffffffeebefffffbeffffffffefffffffbffeffbfffffffbfefffbbefffbffbfebffbbfffffeffffbeefefffffbebffffeffefeffeffffbeffeffeffbfffffffffefbfbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment216193 : Bracket 216193 (16544478465,16544494520) → Bracket 216320 (16543254478,16543270539) := by
  have hm : (compositeMask 216193 127 divisors)%2^127 = 0x2ffffffeffffffbbfffffefffefbffff := by decide +kernel
  apply segment_sound_trim (width:=127) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment216320 : Bracket 216320 (16543254478,16543270539) → Bracket 216321 (16543254478,16543270539) := by
  have hm : (compositeMask 216320 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment216321 : Bracket 216321 (16543254478,16543270539) → Bracket 217345 (16530747971,16530764098) := by
  have hm : (compositeMask 216321 1024 divisors)%2^1024 = 0xfaefffbeebffffffffbfffeffeffefbbffbebffffffefbeffffffffeefbffffffeffeffefffffefbfffffaffbfffefbffffbffffffafbfebffffeffffbfbfeffeffffffbffbbebfffeefbfbffbffbfffbfffffbfffefeebefffffeffbffffffefafffebffffffbffefffeffefffffffbffffbfeffffeeffffbebfffffbfffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment217345 : Bracket 217345 (16530747971,16530764098) → Bracket 218369 (16519215876,16519232064) := by
  have hm : (compositeMask 217345 1024 divisors)%2^1024 = 0xfbefffffffffffffffffbfbffffffefffefbffefffffbffffbffffefbefbffefbbffffbaefefffffbfffffeffffbffffebfefffffffeefffffebeffffffffffbfeffffefbffffffeffeffbfffffbfbefbfeffffefbbefffbeffffbfffffbfffffffffaeffebfffffffffaffffbfeffffffbeffffbfefeffaffeffbfffebaffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment218369 : Bracket 218369 (16519215876,16519232064) → Bracket 219393 (16505634602,16505650873) := by
  have hm : (compositeMask 218369 1024 divisors)%2^1024 = 0xeffefbfefefffffffffebfefeffeeffffffbffffffbefffffffbfffeffffffbfefffbfffbefbfbffbffbeffeffbffafffefeebfffafbfffbeffffbffffffffbffefffefefbbefffbfeffefffbffffeffeffefffbafbffffffeeffffefbfeffebbffbffbfbffbffffffaffffbbefeefffffffbfffebefbfefffbafffeffefeffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment219393 : Bracket 219393 (16505634602,16505650873) → Bracket 220417 (16491978790,16491995136) := by
  have hm : (compositeMask 219393 1024 divisors)%2^1024 = 0xfbfbbfbfffeefeefbfffefbffffbeffbffbffffffffbfffffeffffffeffefefbffbbeffffbffffffffffffffbeffffffffebeeffffffbafbffbeffaefbffefbffffefeffbffffbbfbfefbffeffaffbffffbaefeffffbbefffbfffefbaffffffebfffeffbefbfbffbfefffffffbffeefbefffbffbfffffbbffbffeefffffebfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment220417 : Bracket 220417 (16491978790,16491995136) → Bracket 221441 (16480039091,16480055509) := by
  have hm : (compositeMask 220417 1024 divisors)%2^1024 = 0xffffffebfebeffffffffffffffffbfefbfbffffeffffeffbffbefbfbfefaefffffebffbfffffffffffffefefbbefaffbffbfffffefffffffffffeffffffffbebffbffbaefeffaeffebfffefffffffbbffeefbffbffeffbfffffeffeffbffbefefbbfffffffffffefffffeffbefffbeffbefefffebfffffffffafffffbfffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment221441 : Bracket 221441 (16480039091,16480055509) → Bracket 222465 (16467123935,16467140421) := by
  have hm : (compositeMask 221441 1024 divisors)%2^1024 = 0xefffffeffffbfffbffeffbffbeffebfefefbefbfffeeffffefffffbfffffffffffaefffffffaffaffeffbffeebfffffffefbfbfffaffefbffbbfbfebffffffeebfefffffffeffffbfffefffffeffffbbffefbfefffffeffffffbfefefbaefbffffffefbffaefffffffaffffbfffbefffbfffeffaffffffeffefeffefbfefefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment222465 : Bracket 222465 (16467123935,16467140421) → Bracket 223489 (16454428367,16454444927) := by
  have hm : (compositeMask 222465 1024 divisors)%2^1024 = 0xfeffefbffffebfefbffffbffffefffbefffffafbffbeffbffbfbeefffbefbaffeffafbbfffffffffffffbfffeeffffffbbffbfffffaffaffeffffbfebfffbffaffbffefbeffbffbefffffffbefffbefffebfffbfffffbebbfbeffffffffffbfffefbffffffbffffbffbbfffffbeffefffbffffffeeffffefbfffbffbefffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment223489 : Bracket 223489 (16454428367,16454444927) → Bracket 224513 (16442827375,16442844000) := by
  have hm : (compositeMask 223489 1024 divisors)%2^1024 = 0xffeffbfffefbeffefbffefbffffefffffffffbbfbfffffbfefefbbfbfffffbeffbffbeffeffefeeffffefbfffeeffffafffeffefffffffaffeffbefefbfffbffbffffffefbfffffbfffebfffbffffffffffffefaefafbfffffffffefffffaefbffffffffbffefffebffbffffffeeffefffffffeffeffffffebbffefffffbffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment224513 : Bracket 224513 (16442827375,16442844000) → Bracket 224972 (16437414316,16437430972) := by
  have hm : (compositeMask 224513 459 divisors)%2^459 = 0x6ffffbbfffefeffaffefbfeffefbfffffffbfffefffeffffffbffbfffbefeffefbffbfffbefeffffffffeeffefbfbffbffbfefbffffffffbffe := by decide +kernel
  apply segment_sound_trim (width:=459) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment224972 : Bracket 224972 (16437414316,16437430972) → Bracket 224973 (16437414316,16437430972) := by
  have hm : (compositeMask 224972 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment224973 : Bracket 224973 (16437414316,16437430972) → Bracket 225997 (16424880689,16424897418) := by
  have hm : (compositeMask 224973 1024 divisors)%2^1024 = 0xfefbefffeffefaffbffbffffffeffffbffbffffbfefeffeffffffebfebfffafffeffefffffefefbffbfffffffefeffbebfeffffaffefffffffffebbffefbbefffbfffeeffffffbbffffffffffbfebfffeebaffffffffbfbfebfffffbefffefffbaeffffffffffffbaefefbfefffbfeffffeffaffbefffffefffbffffffefffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment225997 : Bracket 225997 (16424880689,16424897418) → Bracket 227021 (16413716901,16413733695) := by
  have hm : (compositeMask 225997 1024 divisors)%2^1024 = 0xffbffffbfffffffffffbefffffefbafffffffbffffffbffffbaefffbfefbefefffeffeffffffffffefbffffefbefefbefbfeffefefffffffbfffeebfffbffffbfffffbbffffbfebfffefbfffeffefffebffbfeffffefffffefbfffffbfffbfffffeffbffefffebfefbffeffffffefeefbffffbbffbfffffbffffffffbffefbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment227021 : Bracket 227021 (16413716901,16413733695) → Bracket 228045 (16402032735,16402049597) := by
  have hm : (compositeMask 227021 1024 divisors)%2^1024 = 0xfffffbfeffffeeffeffffffbbffffffffffffeffffeeffffefffffbffffffefefffffffffffbffeffbffbfbefffffbfbfebffffebfffafbeeffeffebefffffeebffbfffeefefffebbfbefffffbffbffbfbefbfefbfbffffffffffffffbbfffefffbfefbfffebffbffbfffaffeffbfbefbfffbfffebfffeefeffffffeffffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
