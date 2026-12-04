import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment753203 : Bracket 753203 (13636099282,13636150689) → Bracket 754227 (13633241246,13633292718) := by
  have hm : (compositeMask 753203 1024 divisors)%2^1024 = 0xefbeefffffebfffffbbffffbfebfebfefbffbfbeffbffefbfefffffeffffeeffffeffefbbefffffffffffffffffeffefeffffbfefeefbffffbffffefefbfffaffefffebfebfffeffefffeffebefffffaefffbffffeffffeffffffebfffffffebffffebfefbffbfffffeffbefffbffbffbffffeffffffffffffbffffffbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment754227 : Bracket 754227 (13633241246,13633292718) → Bracket 755251 (13630459687,13630511229) := by
  have hm : (compositeMask 754227 1024 divisors)%2^1024 = 0xffefbffffbfefffffffafffffeefbffffffeffffefbbefffbfffffbfffffbfffaffafbaffffffebeffbffeeffefffbfffbfffffffbfffefffffffbfeffffeffefffefbebeffffffffffffeffeffefffffffbffefbbfffffbfffeffffbfffffbeffffeffefffffefbbfffeffffafbefffffefbbfffffffbbfbeeffeffffbfbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment755251 : Bracket 755251 (13630459687,13630511229) → Bracket 756275 (13627862724,13627914327) := by
  have hm : (compositeMask 755251 1024 divisors)%2^1024 = 0xeffffaeffffeffffffefeffeffeffffbfefeeffffffbbffffffffffbfeffffeffeffffffffbfbfefffffffffffffeeffffeffbebfffffffffffbbfffebfffeefefffffbfffebfeffffffbfffeffffffffeffbffffbbfffffafbfeffefffffffbfffffeffbfffffbfbbfffffbffafbefffefffbeffffbbffbebffffffffbeffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment756275 : Bracket 756275 (13627862724,13627914327) → Bracket 757299 (13625521884,13625573543) := by
  have hm : (compositeMask 756275 1024 divisors)%2^1024 = 0xbeffffeffeffeebfffffffffbffffbfefffbefffffffffebfffffffffeefffffeffffefffffffffffeefbffffffffeefffffffefbffbfffbffeffbffffffeffffffbfffffffeffefeffbefffbeffbeffffbfbffbffffefbfbffffefefffffbfbeffffffffffffffeeffffeffbffafffefffffffbfffffffffefeeffffffbbfbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment757299 : Bracket 757299 (13625521884,13625573543) → Bracket 758323 (13622825080,13622876805) := by
  have hm : (compositeMask 757299 1024 divisors)%2^1024 = 0xfffffeffffefbafffffefbeefffffebffbfeffffeffffbbfffffeffafffeffeffffbffbffbfffffefbbfffffffffefefbfeffffbefffffeffffffffffffbfefeefffbffffffeffafffffefffebfefbfffffffbfeffffbfffffefffffeebfffffbfeffffffbbeffffefbfffffbfffffbbffbfbefffefbfffeffffeffeefeffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment758323 : Bracket 758323 (13622825080,13622876805) → Bracket 758836 (13621352562,13621404316) := by
  have hm : (compositeMask 758323 513 divisors)%2^513 = 0x1fefefffffffbefffefffbfebfebfffaefeffefffefffffffffbbffbfffeffffefbffbfefffffffafffebfefffffffffbbfbfeffffeffffbfeffffefbfffafffe := by decide +kernel
  apply segment_sound_trim (width:=513) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment758836 : Bracket 758836 (13621352562,13621404316) → Bracket 758837 (13621352562,13621404316) := by
  have hm : (compositeMask 758836 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment758837 : Bracket 758837 (13621352562,13621404316) → Bracket 759861 (13618482740,13618534562) := by
  have hm : (compositeMask 758837 1024 divisors)%2^1024 = 0xffffffeffefffffaffffffffbeffffbffbfbfefeefbfffefffbeffeefbfbeffffbfefeffaffaefbfffffbffffbffbfffffbbefffffebffffffeeffffefbffbffffffefffeffefefbfffffbfffffffefbffffffeffebefbfffeffffbfffeffbffeffffffffefbfefeffbfffefffbfffafbefffeffefffffffbefbffffbfffbffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment759861 : Bracket 759861 (13618482740,13618534562) → Bracket 760885 (13615760571,13615812460) := by
  have hm : (compositeMask 759861 1024 divisors)%2^1024 = 0xfffbfffffbaffffffefbfffffbffeffbffffffefbffffffeffffffffefeffefffebffbffffffbffbefeeffefbffbfbffbfeffeffffeefbffeffbffbffffffffefbfffffbffffeffffeefefffefbeffffeefaffffbfffffbbffefbfefbeffeffefffbfefffbfffbffffbffffffffbfffffffeffebefbfffefbffbfffeffefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment760885 : Bracket 760885 (13615760571,13615812460) → Bracket 761909 (13612720763,13612772722) := by
  have hm : (compositeMask 760885 1024 divisors)%2^1024 = 0xffeffffbfefaffffffefffffebffffffaeffffffffffbfffebffffefeffaffffffffeffbffbfbefbfffffbeffffbfebfefffffffefbefbffbfffaefeffeffbfbeefeefffbefbbfffffffffffefbffffffaffafffffbffefbbffffbafffefefffffeffbeffffffbfffeffffbffffffbffefbeefffffffeffbffbefbffeffeefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment761909 : Bracket 761909 (13612720763,13612772722) → Bracket 762933 (13610221370,13610273389) := by
  have hm : (compositeMask 761909 1024 divisors)%2^1024 = 0xfffaeffebefffefbfffffbfffffaffeffffbffbfffeffffbefffefffffffffffffbfbefbfffffffffffbfffbefbfbeffbfbfefffffffbfbffbffffffffffffffffebeefeffbebbffffffffeffbfffffffffeffffeeffebefbfffbfffffbfffffffffffffffeffffefffffffffefeeffefbffeffbefeffbefffbfffffbffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment762933 : Bracket 762933 (13610221370,13610273389) → Bracket 763957 (13607369336,13607421424) := by
  have hm : (compositeMask 762933 1024 divisors)%2^1024 = 0xfffbeffbefefbeefffbbffffbfffbffffbffbfefffbfffbffeebffbfffffffffbfffffeffbffefffffbebeffeefffbbefffbfeffffffbfeffffeffeffbffeffbfffefbefefbffbfeffeffffeffbfffffffbbfffffffbbefffffefffbffffeffffbfffffafffeffffbffbfffeffffefbfffffbbfbbffeffeffefffefbfbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment763957 : Bracket 763957 (13607369336,13607421424) → Bracket 764981 (13604806333,13604858478) := by
  have hm : (compositeMask 763957 1024 divisors)%2^1024 = 0xefafffffbffffffffffbbebbffffffefeffaffffffeffffefbffffffffffffffbaffffffefbfffffeffffffebbffbfffebbfffffbffbffbfffeffffefffffffbffbffbfffbfffffffbfffeffeffffffebffbeefffffeffffeffeffafffefffffeffffeffffbffffefbffbffffbffffefefffffbebfeffffeefbfbbfffffffbfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment764981 : Bracket 764981 (13604806333,13604858478) → Bracket 766005 (13601785178,13601837398) := by
  have hm : (compositeMask 764981 1024 divisors)%2^1024 = 0xfffbfbffbfffeeffffbfffefbfbeefefffffafbbffffbbfffffffffefefbbffefffffbffffbfffffffefffbfeffffffbbeffffffbeefffffffffbeffeffffbeffbffffbefffffaffffffeffffefbbfffffefffffeffbefbffefbbfffffefbfeffebfffafbbfffeffeffffbfbafbffffefbefbfffffffbffbaffbfffffbfbeeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment766005 : Bracket 766005 (13601785178,13601837398) → Bracket 767029 (13598981675,13599033962) := by
  have hm : (compositeMask 766005 1024 divisors)%2^1024 = 0xffeffffbfffffffbfefffbafffffffbeffbffeefbeffffffffffeebbffefffffefbeffffbfffeffffffffbfbffffffbffaffffffeffffffbfffffbeffaffbffffbfefffbfefbffeefffbfffefffffbefbffeefeefffffeffefeffefffffeeffefffbfefafbffbfffffbfefefbffffffffbfffaffefbffbffbfffeffbfffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment767029 : Bracket 767029 (13598981675,13599033962) → Bracket 768053 (13596465955,13596518304) := by
  have hm : (compositeMask 767029 1024 divisors)%2^1024 = 0xefeffefffefffffffffffffefbfffffffffeffffffeffebbefffbffbbffefffffffbfeffebfebfffefffffbfffffeefffffffbffeffbefffbeffbffffffffaffaffbefeeffffeffffbffffffbffffbfffffbfffefffffaffffbfffaefefffefbfbffffffffbfffffffffbffffffffbefefbfffbffffbfefeeffffbffffbffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
