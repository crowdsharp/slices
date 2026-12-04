import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment940647 : Bracket 940647 (13198333167,13198396474) → Bracket 941671 (13195977426,13196040805) := by
  have hm : (compositeMask 940647 1024 divisors)%2^1024 = 0xbeffbffbfffffbfbfefbffffbffbbffffbfffefbbeffebfffeefbfbbfbffbffffefffffefffffefefffffbefffbfefffffffeeffebffffffbffafbffffeffefefbffffefeebfffefbffffffffffffbffeeffebfffbffbfffffbfbfffeffbfbfefffbfefeffffbfffffbffbbffbffeebffffeffffefbefbfffeffefffffbffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment941671 : Bracket 941671 (13195977426,13196040805) → Bracket 942695 (13193932683,13193996121) := by
  have hm : (compositeMask 941671 1024 divisors)%2^1024 = 0xefffffffafbfffbffffffefffbfefbfbffffffbffefbffbffffffefffffffbfebbfffffffbffffffeeffffffbfffffbaffbfffffffbffbfefffffefbfffeffeffffaeffffefffffffbffbfeffeffffbffbebbefffbbffeffbfbfefffffefffbbfffefefffffeffffbffffeffffffbffffeffffeffffbefbbffefffffbfffeffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment942695 : Bracket 942695 (13193932683,13193996121) → Bracket 943719 (13191834492,13191897996) := by
  have hm : (compositeMask 942695 1024 divisors)%2^1024 = 0xffffefbfffffffffefffbfffffffebffbfffeefffffebffffffeffefffffbeffffffffffbfbffbefffefffbeefbffefffffbffeebffbffbbfffffbfffeffefbffefffeffffffbbffeffefffffffbeffafbfffbffeffeffffbbeffffeeffffffffeffffffbfffaffbefffbfebbeffffefffefffffefefffefffbffffefeffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment943719 : Bracket 943719 (13191834492,13191897996) → Bracket 944743 (13189599295,13189662871) := by
  have hm : (compositeMask 943719 1024 divisors)%2^1024 = 0xffebffbeffbffaffbfffefefffffffbffbfffeffefffebfefeffbefafffffbeffffbefffbffffebffbfffefbaffffbfffffffffbffffbffbfffffffebbfffefbfffffffffeffeffffbffaefbffefffffffffffbefffffffeffbffbffeffffffffefffeffffeffffbbefffffffefffffbebbfffeffffafffebbfbefbeffbffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment944743 : Bracket 944743 (13189599295,13189662871) → Bracket 945767 (13187869182,13187932811) := by
  have hm : (compositeMask 944743 1024 divisors)%2^1024 = 0xffffffefafffffffbfffffbafffffefffebffffffbffaffbffffffeffffffbfffffffffafbfefbfffffefffffbffbebffbfefeffbfbfefffffffffbbfffffffffffffbefffebffffffeffffffefefffffffffefffbffffffefffffbeffffffffffeffffbeffbfffffbffffffebbefffbfffbfffffbffbfffeffffffbbfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment945767 : Bracket 945767 (13187869182,13187932811) → Bracket 946791 (13185806647,13185870335) := by
  have hm : (compositeMask 945767 1024 divisors)%2^1024 = 0xfefffbfffbffbfbeffbffffbfffbffaebffffffffffffeffffffefbfffffbffffffffaeffffaffffbfefbffffffffbefffbefffffaffffffffeeffffefffeffffbfffffbfffffefffefffbfffbffefffffffbfeffebfffaffaffffffffffbeffbfffeffffefffffbffbebbfbffffefeffeebffffffeffffffefbebfeffeffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment946791 : Bracket 946791 (13185806647,13185870335) → Bracket 947815 (13183830246,13183893992) := by
  have hm : (compositeMask 946791 1024 divisors)%2^1024 = 0xffeffffeffbffffbeebffbfefeefffffffffffefeefbffefbfffefffffeffffbffffefffffffbfbfffeffffffffbfffefefbaeffffbebbfbffbeffbffeffffffeffffffffefffffeffffffffefbffeffeffffffffbfbfeffffffffeffffffffffffbefffffffbbeffffbfbffbeffeffeffffbfffffbbffafbffffffeeffffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment947815 : Bracket 947815 (13183830246,13183893992) → Bracket 948839 (13181967348,13182031158) := by
  have hm : (compositeMask 947815 1024 divisors)%2^1024 = 0xfffffffffebffffffeffffbffffffbfbeffffffffeffeffffffffffffffffbffbfffffbeefffbfffbffffffeffffbffbfbeeffeffffeebfefffbffffffbfffefffbfffffbefbfffeffbeffffffffffffffefffbbfffebfefbfffffffffebffffefbfbbfbffbfeffeffffefffffeefffffffeffbeffffbffffbffbbeffffbffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment948839 : Bracket 948839 (13181967348,13182031158) → Bracket 949863 (13179912438,13179976304) := by
  have hm : (compositeMask 948839 1024 divisors)%2^1024 = 0xffbbffffffffefffffbffbeffeffffffbfffffffefeefffbefffebeffaffbffaffffbefffeffffffffffefbbffffffffbeffffaffaffeefffbfffeefbfffffffffffffffffeeffffffffffbfbfebffffffafffffffffeffefbeffffbfbfeffffffffffffffefefbbffaffffbffbfffafffffeefffbffffefbffeffbfffffbefe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment949863 : Bracket 949863 (13179912438,13179976304) → Bracket 950887 (13177610483,13177674423) := by
  have hm : (compositeMask 949863 1024 divisors)%2^1024 = 0xfeffaffffffebfffefbbfffefefffffffbfefbffefbfffefbbfbfefffffefefbfffbeffffffffffbffbfffffeefeffefbbffeefbffaffefffffefffffbfbffffffefbfefffbbfffffffffffbffbfffeffefaefbffeffffffebfffbffbffffffffeffefffeffefffffffaffbefffbffbfefefbefbbeffebeffffffeffebffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment950887 : Bracket 950887 (13177610483,13177674423) → Bracket 951911 (13175643717,13175707721) := by
  have hm : (compositeMask 950887 1024 divisors)%2^1024 = 0xffffbeffffffefefffffbfffffeffeefbfffffffbffffffffffffbfbffffffeffafbbffeffffffffbebfefffbbfffffffffffffbeffeffbffffbffbfefffbeffffbfffbefbfffebfefffffffefffebbfffefffffffffbffffffbfffffffbfeffffefffffafbfebfeffffafbeffffbeeffffbfbfffffffefbefffbefbffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment951911 : Bracket 951911 (13175643717,13175707721) → Bracket 952935 (13173513455,13173577523) := by
  have hm : (compositeMask 951911 1024 divisors)%2^1024 = 0xbefbffffffffefbbffefffefffbeffafffffbfffeffffbffafffffffbfffeefbffaffbfbffffffefffffbffeffbffeffefbffffffbeffffefbfffffffffeffbeffffffbfffafffefffbffffffffbfffbeffebfffffbeffffbfeffefefffefffbeffeffbffbefbefffbfefffbfffbffffbffffffbfbbffffffefefffebffffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment952935 : Bracket 952935 (13173513455,13173577523) → Bracket 953959 (13171634441,13171698567) := by
  have hm : (compositeMask 952935 1024 divisors)%2^1024 = 0xffffbffbefbffffffffbfbffbfeffffefffffffffebfffbfffffefffefffffefeffffbfeffffeefeffffbffffffbfffffefffefeeffffbffeebbffeffbffffffefbefffffffeffffffffffffefbfbffbfffffbfffffbffbfffefbfffbffffffeffefefffffbfffeffffeffffbffbbfffffbffafffeffffffbfffaffeffbffefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment953959 : Bracket 953959 (13171634441,13171698567) → Bracket 954983 (13169536978,13169601163) := by
  have hm : (compositeMask 953959 1024 divisors)%2^1024 = 0xebaffffffffffbefbefffffffffebffbaeffffafffffffffffffffefbffefffefefbfffbffffbefffffbfbfffeeffffeffffffefffffffefffffbfbffbefffffbfbfeffffbfffffbfffeffebfeffffffffffeeffeffffeffbfbeebbfffffbfbffbefffffbffeffbfffefaffffffefbffffffefffffefffffffeefbffeefbfbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment954983 : Bracket 954983 (13169536978,13169601163) → Bracket 956007 (13167387024,13167451276) := by
  have hm : (compositeMask 954983 1024 divisors)%2^1024 = 0xeffaeffffeefbeffebfffeffffbfefeeffffffbffbffffefbefffbffbbfbfffffffffafffebffbbffffffffbfbffffffffbefbffffffffffffffbffffffeffbfffebbfbffbfffafbfffffffffeffefffeffffffbbffefbafffffffbeefbfffeffffefbeffffbfefffffffbefeffefffffeffaffffffebfeffebffffffffffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment956007 : Bracket 956007 (13167387024,13167451276) → Bracket 957031 (13165817785,13165882089) := by
  have hm : (compositeMask 956007 1024 divisors)%2^1024 = 0xfffffffefbeffffffffaffbffbffffbefffffbffffbffbeffefffffffbffbffffffeffbfffffeffbffeffbfffffffffffffbfffbffffffeffffbfffffffffffbfbfeffffffbfffffffffffbffffffafbeefbffffbbffbffffffefefffffbfbbfbfffffbefffffffffffffbffffffeefffffefbefffffeffffffbefffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
