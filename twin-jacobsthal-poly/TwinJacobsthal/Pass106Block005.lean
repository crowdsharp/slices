import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment271376 : Bracket 271376 (15948110923,15948130784) → Bracket 272400 (15938143911,15938163844) := by
  have hm : (compositeMask 271376 1024 divisors)%2^1024 = 0x7fff5ffdff7d77dfddffdffff7ff7fffd77dfdffff77fffff5ff5f77f7ffffffdff7ffffffffdffffffff7dfff7fdffff5f7ffffdffd7ffffff7ff7f7fff7dffff7ff7dfddfdffdffff77ffff7fff5fffdfffffdf7ffff7fdffffffffdf7ff5ffff7fff7dfffffd7fffddfffffffdfffd7fdf7ff7f7ff7ffffdffffdfffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment272400 : Bracket 272400 (15938143911,15938163844) → Bracket 273424 (15929269235,15929289238) := by
  have hm : (compositeMask 272400 1024 divisors)%2^1024 = 0xffffffffffffff7f7fdffffff7fd7ffffdf5ff5fffdffffdfffffffffdf7dfffffdfdffff77ffdf7fffff7fdf7d7ff77ffdffffffd7fdf5ff7ff7fffffdf7fdf7f7fff7f7fff7fffffffffffdd7ffffffdf7fd7ffffdffff5fffffdff7fffff7f7ffffffdffff7ffffdfff77ffdff5dffffff7ffffffdfffffddffffff7df77f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment273424 : Bracket 273424 (15929269235,15929289238) → Bracket 273710 (15927173211,15927193227) := by
  have hm : (compositeMask 273424 286 divisors)%2^286 = 0x1ffdffffffffffdff5ffdffddffdfffffffdffff7fffff7ddfff7ffffffdfffdfffffdff := by decide +kernel
  apply segment_sound_trim (width:=286) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment273710 : Bracket 273710 (15927173211,15927193227) → Bracket 273711 (15927173211,15927193227) := by
  have hm : (compositeMask 273710 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment273711 : Bracket 273711 (15927173211,15927193227) → Bracket 274735 (15918230729,15918250814) := by
  have hm : (compositeMask 273711 1024 divisors)%2^1024 = 0xffeffebffbbffeffefbfffffffeffffbfffefeeffffffffffffbffbffffffbfffefffbaffbfffeffffeffffffffffbbfbfffbfffffffbfffefbeffefffefbffeffbffaffeffbefefffefefffebbffeffbffbffbfbffffffbffeffeffbfffefeefffffebffbfefbffaffffbfffffbffffffefbfffefbfefffbfffffffeffefeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment274735 : Bracket 274735 (15918230729,15918250814) → Bracket 275759 (15908055029,15908075184) := by
  have hm : (compositeMask 274735 1024 divisors)%2^1024 = 0xffffbffbfefeffefffffbfbffbeffbfffefffffefaffafbfffffbeffeffbfffeffebffffffafbafffffeeffffefbbfffefffbfffefffebffbfefffffffbeffefffffeffffefbfffefffefafbefffebfffffffffeefffffefbefeffefffffeffbffffbffbbefeffefffffbffffbfffeefbfbeefbebffbefffffeefbfffffeffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment275759 : Bracket 275759 (15908055029,15908075184) → Bracket 276783 (15898268905,15898289130) := by
  have hm : (compositeMask 275759 1024 divisors)%2^1024 = 0xaffeefffffeffffbffeffffffffaffffffffbfbefffffefbafbfffffbbfffffeffbffeeffeffffefbffbeefffffffffbffbfffaffeffeefbffeeffffffbfffbffffbeefeffbffffbfffeefbfbffffefffbfffffbffffefeefffffffaebbfffefeefeffefbffbefffffaffbebbefffbfffbffffffffffbfefffbffffffeffbeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment276783 : Bracket 276783 (15898268905,15898289130) → Bracket 277807 (15889212603,15889232896) := by
  have hm : (compositeMask 276783 1024 divisors)%2^1024 = 0xfffbafffffffbeefbffffffffeffeefffffefbffeebfffffffebbfffebfeffffafffeffffbffefbfefffffffffffffafbfefffffffffbfefffffffefffffbfbbfffefbffaffefffefefbbffffffefbfbefbfffffffffffffebfefffbfeffefffffffbffeeffffffbfffbfbbffffbfebfefbfffefffbffffefefbeebbffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment277807 : Bracket 277807 (15889212603,15889232896) → Bracket 278831 (15879853599,15879873966) := by
  have hm : (compositeMask 277807 1024 divisors)%2^1024 = 0xefefbafbfffffffefffbfebfffffbfffbffafffeffffeffeffeefbebfffeffbfffebbfbefffffffffebbebfeffffefffffbfffffbffffbefffffeffbeffffbfbfffffffffeffbfbfffffbbefeffafffefffbffffffaeffffeefefffffefffefeffeffbffbffbfffefbfffffffbfffffffffefffefbebefffffeffeffffbfffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment278831 : Bracket 278831 (15879853599,15879873966) → Bracket 279855 (15871328809,15871349239) := by
  have hm : (compositeMask 278831 1024 divisors)%2^1024 = 0xfefffffefbffffffffeffefbfeffffefffffaffffbfeffffeffbfbbfffefbefffbfefbefffbaffbfffeffefffffffaffffffefeffeffbfbeffbffffffffffbfffbfbffbeffffffffffbfffffffffffbfefefffefefbffffffefbeefaffbffffffffbfffffeffffbefffefbffffbfffffffefffffffbebeffeffaffeffffbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment279855 : Bracket 279855 (15871328809,15871349239) → Bracket 280879 (15862047879,15862068377) := by
  have hm : (compositeMask 279855 1024 divisors)%2^1024 = 0xfeffefffefbffffbefffffffffebfefefffffbffbefeebfffbfbfffffffeffefffbeefbebefffffbffafbbfffffbefeffefffffeffefffffffffebffffffffbffffeffebfefbfffefbffffbfffffbbefffbeeffefeffeeffffffffffeffbfbfffeebffffffbfbfffffbeffffbbfbfefffbfeffffbfbffffefbffffffeffffefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment280879 : Bracket 280879 (15862047879,15862068377) → Bracket 281903 (15851791941,15851812516) := by
  have hm : (compositeMask 280879 1024 divisors)%2^1024 = 0xffbeffffeffbfbfebbfffffeefbefefbfefbffeffbfffebfffffffefffbeffaefbffeebffbffffffafffefbebfefeeffffbffffffffffffffffffebeefffffffffbfffefbbffeffefbbffffbeffefbffffebeffbeffffefffebffffefefbffffefffbffffffffbffbeffbffffbfeffffffbfffeffeefbfbfefbefbfbbffbffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment281903 : Bracket 281903 (15851791941,15851812516) → Bracket 282927 (15842589397,15842610036) := by
  have hm : (compositeMask 281903 1024 divisors)%2^1024 = 0xffbaeffffbfbffbfffeefffbeffffbffbfffffbafffffffffffffbeefbefeebeffbffffffffffbfffeffbffbefeeffffffffffffffffbefbffffbffffeffefffbafffebefbffffffbffffffffaefeffefbffffffbffaffbfbffffffffffffeffbffefffefffffebbebfffeffefbfffffffefeffbfbbfffeffeffefffbeebffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment282927 : Bracket 282927 (15842589397,15842610036) → Bracket 283951 (15834431024,15834451729) := by
  have hm : (compositeMask 282927 1024 divisors)%2^1024 = 0xbffbffffffbffffffffbffafffffbefffbbefefbffffebefffffbffffbfffffbfeffffbffffffebefffffafbfffeefaffffbffbffffefeffbffafffffefffeffffffffefefbffffffbfffffffffffffffefffbffbfefffffffffffffeefffbfebfffeeffffefbffbbeffebbffeffffffefffffeffffafbfefffbbffeffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment283951 : Bracket 283951 (15834431024,15834451729) → Bracket 284658 (15827637780,15827658541) := by
  have hm : (compositeMask 283951 707 divisors)%2^707 = 0x3effffbfefffffffaefffbffbfeffeffefbffaffffbefbfeffffeffffbeffbeffffeffbfbffbfffbffffffeffffbfffffafbfffefbaeffffffbfeffffbffafbbfffebffbeffffbfefffffebeffbfffeffffefffffeffffbbf := by decide +kernel
  apply segment_sound_trim (width:=707) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment284658 : Bracket 284658 (15827637780,15827658541) → Bracket 284659 (15827637780,15827658541) := by
  have hm : (compositeMask 284658 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
