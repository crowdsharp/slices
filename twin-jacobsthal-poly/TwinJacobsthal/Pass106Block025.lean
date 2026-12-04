import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment567789 : Bracket 567789 (14223736242,14223775742) → Bracket 568813 (14219932125,14219971690) := by
  have hm : (compositeMask 567789 1024 divisors)%2^1024 = 0xfbffffbbfffffffbffffffbffeffbfbffbfeffefffbfffbfbfefffffffeffffffefeffffbffffffeffeffbfffeffebeffffffffffbbffffbbffefffffffffffbffeffbefffffffeefbfffffbefeebfefbfbfebfffefffffeffefbffffeffffefffefbfbffffefbffbfffeffebbefffffffffbfffaefbfbefffeffeffffbfffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment568813 : Bracket 568813 (14219932125,14219971690) → Bracket 569837 (14215886446,14215926081) := by
  have hm : (compositeMask 568813 1024 divisors)%2^1024 = 0xfbffbeeffefffffebffbffbfffaffeebffffffbffbfbbffffffffbefefbbfffebefffffffffeffffffbfeffffbfffefffbfffbfbafffffffffffefffffffffffaffffffffffffebbffafbefffffeefeefeffffffebfffeeffffefbffffffaefbffeefbfffffeffbfbbfbbfbfffbfffffffffefefbbffbffefffffefffffbfbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment569837 : Bracket 569837 (14215886446,14215926081) → Bracket 570861 (14211500298,14211540007) := by
  have hm : (compositeMask 569837 1024 divisors)%2^1024 = 0xbebfebffbefffffffffefffffffffbeefffbffffefffbefbbfbfefbefffffeffefffbfffefffefbfbfebfffaffafbbffffbafffffffffebefbbffaffbefffbffffffeffffffffffffffffffeffffeffeeffffffbfefeffefffffbfbfffeebfffbfbafbffffebaffefffeffeffffbfffffeffffbffbfffffbeefbfffefeffbfbb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment570861 : Bracket 570861 (14211500298,14211540007) → Bracket 571885 (14207670604,14207710371) := by
  have hm : (compositeMask 570861 1024 divisors)%2^1024 = 0xfeebbefefbefffffffbfebfefbeffffbfbfeffffeefeffbffffbefffefffffefffffffaffefbbffffffffeffbffffffffffffefbfffeffffefffffeffafffeffefffffffbfbfeffffbfffffbffbefffffffafbffbfebffffffffbeffbffefffffbffbefffffeffffeffefbffbfffeffbfffffbebfeffeffffbfffefffbefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment571885 : Bracket 571885 (14207670604,14207710371) → Bracket 572909 (14203600698,14203640540) := by
  have hm : (compositeMask 571885 1024 divisors)%2^1024 = 0xfbffffebffbfffffbfefbefefbeffbffeffffffefffffffffbbfbffbbfffffaebffbeeffffeffaffbefefbfffeffffffebffffefbffbfbfeffeffefffbaffffbffbffffffefffffeefaffbfbffffeffeffffbffbeffffffbfffffbafffefffffefffffffbffefbfffefbbebfefffbbfffffffffffeefffffffbefffffffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment572909 : Bracket 572909 (14203600698,14203640540) → Bracket 573933 (14199885791,14199925698) := by
  have hm : (compositeMask 572909 1024 divisors)%2^1024 = 0xeffffffebffbbffbfbffbbfffeffefeffffbbfffffaeffffaffffbffffffbffbeffffffbfeffffffffffffffffaffefffffffbbffaffeefbebefffefbffeffffffeffffffbbfbffffffaffeffeffffbfeffefffbfefbfffffffffffeffffbfffaffffbfffffbfebefffffffffffffbfffbfffffbffefffffefbffffebefbfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment573933 : Bracket 573933 (14199885791,14199925698) → Bracket 574957 (14196326567,14196366536) := by
  have hm : (compositeMask 573933 1024 divisors)%2^1024 = 0xfeffbeffffefbfffffffffffbfffffffffeeffebfefffffffffffefefbbffbfbbffbffffbfefffbffbbebffffeffffffffffffbbffefffffbefeeffefffffffffbeefbffffffeffffefbbffffffffffffebfefefbbfffeffffffffffbfffeffffaffefbafffffffbfffeffbfffeffffeffbfffebffffffbfffffeefbffeffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment574957 : Bracket 574957 (14196326567,14196366536) → Bracket 575981 (14192429375,14192469411) := by
  have hm : (compositeMask 574957 1024 divisors)%2^1024 = 0xffffbafffeffffaffffbfeffffffbbefeffefffefffffffbffefffffefbfffffbefbffbeeffefeffffbbfffffbffbfffebfebefffefbffffffffeffbffeffbefffffffeffaffefffefffffffaffbfffffffffefffbfffffffffeefafbffbffbeffbfffffeeffffefffefafbbfffffffbfefffbfeffffefbfffefffffffffebbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment575981 : Bracket 575981 (14192429375,14192469411) → Bracket 576655 (14189770001,14189810084) := by
  have hm : (compositeMask 575981 674 divisors)%2^674 = 0x3ebfeffffeefffffffeefffffebffbeefbffefffeffffeefefffffbfbbefffffffbffaffffffffefffffbefffbefbffffffffffffffbaefbfbfefffbffbeffbffffbffbfffeffefffffffffefeffaffbeffefffbf := by decide +kernel
  apply segment_sound_trim (width:=674) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment576655 : Bracket 576655 (14189770001,14189810084) → Bracket 576656 (14189770001,14189810084) := by
  have hm : (compositeMask 576655 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment576656 : Bracket 576656 (14189770001,14189810084) → Bracket 577680 (14185886017,14185926169) := by
  have hm : (compositeMask 576656 1024 divisors)%2^1024 = 0xfff7ffffff5ff7ffdffdffdfffdfff7ff7fdf5f7ddfffffff7ff7f7ddffffff7ffffff5ff7fffff7ff5fffd77ffff7ffffff7f7ff7fdfffffff7fffffdfffdfdfffd77fffff7ff7ffdfffdffd77ffff7fdfffffd7ffffffdff7fffdf7ffffffffff7fdf5ffffffffffffffffffffff77fffdffdfdf77f77dffff5ffdf7df7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment577680 : Bracket 577680 (14185886017,14185926169) → Bracket 578704 (14182059289,14182099508) := by
  have hm : (compositeMask 577680 1024 divisors)%2^1024 = 0xdfdd7ffffff7ff7fffffdffdf7dff7dfdff7fffffddfffffdf7dfdf7dff7ffdffdfffff7ff7d7ffffff7f7fdffffff7fdf5ff5fffffff7fff7ffffffffddf7ff7f7fff7ffffffff7ffdfffffdfffdfff7fff7dffdfdfffffffffd7ffffdffff5f7ff7fdfddffff7df7fffdffff7ffdff7f7fffdfffffdf7ff7fffdffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment578704 : Bracket 578704 (14182059289,14182099508) → Bracket 579728 (14178240355,14178280639) := by
  have hm : (compositeMask 578704 1024 divisors)%2^1024 = 0xfdfdf7dffffffdffffdff5dfdfffd7fffff77ff5f7ffffd7ddfddfff75fffffdfffff7fffdf7fffd7ffffff7fffffdfffff7ffff7fffff75dfff77f7ff7fffffffff5ffff7ffffffffffdfff7df7fffff77fffffdfffffff7df7ff7ffffff7ff5ffffffff7dffffffffdffffddfff77ff7d7fff7ffdff5ffffffffdffdff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment579728 : Bracket 579728 (14178240355,14178280639) → Bracket 580752 (14174722186,14174762529) := by
  have hm : (compositeMask 579728 1024 divisors)%2^1024 = 0xf7ffdfffdf7fffd77ffdff7fffff7d77ffff7ffffffdfffdfddffffdfffdffffff7fdf7ffffffffffffdfdffffffd7dffddfff77f7ffffff5ff7fffffff7ffffff7ff7dffdfff77ffdf7ffffffdfffffffffdffd7ffffffffffd7ffffffdffff7fdf7dffd7fffffffff7ffdff5dfdffff7ffffdffffdfffffff7dff7dffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment580752 : Bracket 580752 (14174722186,14174762529) → Bracket 581776 (14170625871,14170666292) := by
  have hm : (compositeMask 580752 1024 divisors)%2^1024 = 0xdf7ffdff7ff5ffffffd7ff77ffff7dffff7ffffdffff5fffffdfffdf5fffff7dfffffff7fffdfff7ff77ffdffff77ffdfffdfdfffd7fdfdff7ff7f7fdfffffff5fffff5ff7fffffddfff7dd7ffffdf7dffffffffd7fdffff5fffff7dffdfffffffdfffdffdfffffff7ff7f7dffdff5ffff7ff7fff7dfffffdf7ffdf7fffff75f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment581776 : Bracket 581776 (14170625871,14170666292) → Bracket 582800 (14166975972,14167016454) := by
  have hm : (compositeMask 581776 1024 divisors)%2^1024 = 0xfdffdfdf75fffffdf77d7ffffff5ffdffffffdf7ffff7ffffdfff7fffff7ff7fdfffffff5ff7ffffffdffdf7fffdf7f7fdffff7ffff7ffffffffffff5ffff7fffffffffff77ffff75ffdf7ffffdfdf7ddffff5ffff7ffffffff7fff7ffffffdf7ffdd7ffffff5ffffffdf7dffffdffdffff7fffddf7dfff7ffffdffdffdfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
