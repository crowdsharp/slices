import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment299117 : Bracket 299117 (15706711206,15706732923) → Bracket 300141 (15698745166,15698766946) := by
  have hm : (compositeMask 299117 1024 divisors)%2^1024 = 0xeffffbfeffffefffefffffffbffffbeffbffeffbefeffffbfefefffffefbffbfeffffeefffbffffffffbffffffefbffffefbffbfbffbfebfffaffbfffefffffffbefffbfffffffebffffffbffbefeffefffffaebfffffbffffffafffefeeffffbfbafffffeeffefbfffffbeffffefffffbfffffefffefbffbfbfffffbfefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment300141 : Bracket 300141 (15698745166,15698766946) → Bracket 301165 (15689557706,15689579564) := by
  have hm : (compositeMask 300141 1024 divisors)%2^1024 = 0xfbeffefffbbffffffffffbefffefbffbffbffefffeffffeefbefefffffaffffffffeeffefeffefbffffffaffeffbffbfbfffeefefbbeffebffffffbfbfefbeffebfffbfbffffffeefaffeffefffffffffffbffaebfeffffbfffffbfbbffefffefffffffbffffbbffbfbafffebffffefffffffbfbeefeffffffebbfffffbffaff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment301165 : Bracket 301165 (15689557706,15689579564) → Bracket 302189 (15681341856,15681363778) := by
  have hm : (compositeMask 301165 1024 divisors)%2^1024 = 0xfffebbfffffbffffbffbfffffffffffffeffffffffffeffaebffbffffffefbfefbffefbeeffffeffbfffffaffbfffeffffeefffffffbebbffffffffbfbffffefeeffefefbfffbfbfffeffbfbafffffffffffbffffffefeebfffbfbbffbfffefbffefbffffeffffaffefffebffbfffbffffffffbffffbaeffffbfbffffffaefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment302189 : Bracket 302189 (15681341856,15681363778) → Bracket 303213 (15672952293,15672974286) := by
  have hm : (compositeMask 302189 1024 divisors)%2^1024 = 0xffffffbffffffefbfbbffffbffffefafffeffffeeffffeffbebbfbfefbefaffbfffefffbeffefbffbfffefffefbfbeebffffffeffbffbffbfbffbfffffbffbffffffeffffbfffbfffeffffeffeefbebefbbffbffffffffefbfffffbfffffbfffbffeffefbffbffffffffffffffffeffeffffaffbfbeffeffffffffbefefffffa := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment303213 : Bracket 303213 (15672952293,15672974286) → Bracket 304237 (15663872352,15663894419) := by
  have hm : (compositeMask 303213 1024 divisors)%2^1024 = 0xfffbefbfffefffffefbfebfffffbffffffbfbfeffebbffeffbeffefeeffefffbfffffbffffefbffeffbfffeffffbffbffffbffbfefffbffffefffbfffeffffbbffeffbffafbbffffffebbfffffaeffffefbeffbfffebbfbfefffffffeebfffeefbfffffffbfeffeffffeffafbbeffffeefffbfefbfbefbbffbffefffffffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment304237 : Bracket 304237 (15663872352,15663894419) → Bracket 305261 (15654931178,15654953317) := by
  have hm : (compositeMask 304237 1024 divisors)%2^1024 = 0xffffbefbffbfefffffffffffffffbbffbffbebfefefffffefffffbffeefaeffffffffebfffeffefbeeffffffbaefffbbffbfffebfffbfffefbfffefeffbfbefbffbfefbffefffffbfffffbffbfbffbffffeffeffffffffebeffeefffbefbfeffefeeffffaffffbeeffefbfffebfffeffbefeffffbffffffafffffbffffbeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment305261 : Bracket 305261 (15654931178,15654953317) → Bracket 306285 (15646536342,15646558549) := by
  have hm : (compositeMask 305261 1024 divisors)%2^1024 = 0xfffffbbefbfbffffffefffebffffebfefeffbeffefffffffbfbfffffffefeffefbffbffbffffffbfffffbffefbfeffffffffffefbeefeffbfffeffffbffffbffbfebfefafffffafffffffffffffbfffffbeffeffbfbeeffeffffbffbfffeffefffffefefbafbffffefeffffbbebbefffffefefbfebffbfefffffffefffefffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment306285 : Bracket 306285 (15646536342,15646558549) → Bracket 307309 (15637563246,15637585524) := by
  have hm : (compositeMask 306285 1024 divisors)%2^1024 = 0xfeffefbeefbebeffbfffffffffeffebfffafbfffbfffefeffffbfebffbffbfffffffebffbfeffffbffffffffeebefffffbefffbeffbefbffeefbfffebeffeffffffeffffbffeffbffbffffbaffeffffffefeffbffffffffffffebfefffbffffefeeffefbfbffbffbeffbeffffefbfebffbfffeffeffbfbfebfffaffffffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment307309 : Bracket 307309 (15637563246,15637585524) → Bracket 307885 (15633496708,15633519019) := by
  have hm : (compositeMask 307309 576 divisors)%2^576 = 0xffebffbfffbffbfbeffffffffffffffbfffffefffffbfffebbfffeffffbffbebbfffeffffefbeffffffffbefefbffbffffffeffbffffbffffffbffeffafffefffbefffffafffffff := by decide +kernel
  apply segment_sound_trim (width:=576) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment307885 : Bracket 307885 (15633496708,15633519019) → Bracket 307886 (15633496708,15633519019) := by
  have hm : (compositeMask 307885 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment307886 : Bracket 307886 (15633496708,15633519019) → Bracket 308910 (15626097466,15626119837) := by
  have hm : (compositeMask 307886 1024 divisors)%2^1024 = 0xffdffdfffffff7d7ffffdfff77f7ffffff7ff7ffffffffdff7ff7ffff7fffdfffff5ffff7fffff7fdfff77fffdfff7fdf5ff5f7fd7ffffdffffdff7ffdffdffffffdfffffdffffff7ddf7d7dff5ffffffdfff7ffffffdf7ffffffffffffff77f77f7ff7fdf7f7ff7ffffffdff7ffdff7ffdffffffff7ffffffdffffdfffdffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment308910 : Bracket 308910 (15626097466,15626119837) → Bracket 309934 (15617513817,15617536258) := by
  have hm : (compositeMask 308910 1024 divisors)%2^1024 = 0xd7ffffffdfffff7ffff75ffffffdffdfff7fff5ff7fffffff7dffff7dfffffff7ddfffffff7f7dfffffdfffdf7dffdffff5fffd7fffdff7ff5ff7f77ffff77ffffffdffdffffddfdffffffffff75ffff77ff7d7fdfdff7fffdfffffff7ffff7dff7ffff7dff7ff5fffdfddffffdfffff7dffdf5dfdff7ffffffffdffdf75dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment309934 : Bracket 309934 (15617513817,15617536258) → Bracket 310958 (15609567899,15609590411) := by
  have hm : (compositeMask 309934 1024 divisors)%2^1024 = 0xff7fffddffffff7ff7dfffdf7ffffffd7ddffff7ff7f7fdfffffdf7f75f7fdfff77ffffffdffffdfffdffffffffdfff7ddfdf7dffffffffddf7ff7f7fffddffdfdf7fdffffff7fffdfffd77fffff7ffff7ffffdfdff7ffffffdf7d7dffffffffdf7ff7fffffffff5ff7dffffddf7fffffff7dfffdf5fffffff7ff7fffffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment310958 : Bracket 310958 (15609567899,15609590411) → Bracket 311982 (15602352776,15602375348) := by
  have hm : (compositeMask 310958 1024 divisors)%2^1024 = 0x7fffdf7dfffffffffffff7fff7ff5fffffffffdf7ffddffdffffffffff5df7fffff5fffffdd77fffdf7ffffffffff7dffffffff5f77dffd77ffffffffffffff7ffff7dffffffdffdfff7ffffdffdffdf7ff7dffffddf5ffdffffffffff7fffffffdf7f7df77ffff7fff7ffdffdffdffffffffffffff7f7df7ff7ff7fdffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment311982 : Bracket 311982 (15602352776,15602375348) → Bracket 313006 (15593667436,15593690078) := by
  have hm : (compositeMask 311982 1024 divisors)%2^1024 = 0xdfff7fdfddfffffd77d7ffffffdffdfffffdf7fff5fffffffffdffffdf7fff7ffdf7fdffff7d7ffffd77ffffffdffffdd7fff7ff7d7fffdff5fffffdff7f7fffffffff7fffdfffffdfff7df77ffdffdffff77dffdffff5fffff7d7ff7fff5ff7f77ff7d7dd7ffffffff7fffffffff7ffdf7ff7dff5fffffddffd7dfffdffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment313006 : Bracket 313006 (15593667436,15593690078) → Bracket 314030 (15585016337,15585039055) := by
  have hm : (compositeMask 313006 1024 divisors)%2^1024 = 0xff7fffdf75df5ff7f7ff7fff5ff7ff7ff7f7ddffffff77ffff7ffffffffffdf7ffdfffff5ffdf77dffdffffdff7f7ffffd7fffdf7fdf7f7dffddf7f77dffffff7fdfffffff7dfffffffffffffff7fdffdf7f7ffffdfdff5ff7ffdf77f7fff7dffff7f7ffffdfddffffffffffdff5dfff75ffff7ffffdf7ffffffffff7dfffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
