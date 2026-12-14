import LegendreOppermannDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace LegendreOppermannDag.OppermannPrefixShard2

private theorem interval_501 (n : ℕ) (hlo : 501 ≤ n)
    (hhi : n ≤ 508) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨250993, by decide, by decide, by norm_num⟩, ⟨251003, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨252001, by decide, by decide, by norm_num⟩, ⟨252013, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨253003, by decide, by decide, by norm_num⟩, ⟨253013, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨254003, by decide, by decide, by norm_num⟩, ⟨254021, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨255023, by decide, by decide, by norm_num⟩, ⟨255043, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨256033, by decide, by decide, by norm_num⟩, ⟨256049, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨257017, by decide, by decide, by norm_num⟩, ⟨257053, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨258061, by decide, by decide, by norm_num⟩, ⟨258067, by decide, by decide, by norm_num⟩⟩

private theorem interval_509 (n : ℕ) (hlo : 509 ≤ n)
    (hhi : n ≤ 516) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨259033, by decide, by decide, by norm_num⟩, ⟨259099, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨260089, by decide, by decide, by norm_num⟩, ⟨260111, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨261101, by decide, by decide, by norm_num⟩, ⟨261127, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨262139, by decide, by decide, by norm_num⟩, ⟨262147, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨263167, by decide, by decide, by norm_num⟩, ⟨263171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨264179, by decide, by decide, by norm_num⟩, ⟨264211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨265207, by decide, by decide, by norm_num⟩, ⟨265231, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨266239, by decide, by decide, by norm_num⟩, ⟨266261, by decide, by decide, by norm_num⟩⟩

private theorem interval_517 (n : ℕ) (hlo : 517 ≤ n)
    (hhi : n ≤ 524) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨267277, by decide, by decide, by norm_num⟩, ⟨267299, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨268297, by decide, by decide, by norm_num⟩, ⟨268343, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨269351, by decide, by decide, by norm_num⟩, ⟨269377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨270379, by decide, by decide, by norm_num⟩, ⟨270407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨271429, by decide, by decide, by norm_num⟩, ⟨271451, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨272477, by decide, by decide, by norm_num⟩, ⟨272507, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨273527, by decide, by decide, by norm_num⟩, ⟨273551, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨274529, by decide, by decide, by norm_num⟩, ⟨274579, by decide, by decide, by norm_num⟩⟩

private theorem interval_525 (n : ℕ) (hlo : 525 ≤ n)
    (hhi : n ≤ 532) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨275623, by decide, by decide, by norm_num⟩, ⟨275641, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨276673, by decide, by decide, by norm_num⟩, ⟨276707, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨277703, by decide, by decide, by norm_num⟩, ⟨277741, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨278767, by decide, by decide, by norm_num⟩, ⟨278801, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨279823, by decide, by decide, by norm_num⟩, ⟨279847, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨280897, by decide, by decide, by norm_num⟩, ⟨280909, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨281959, by decide, by decide, by norm_num⟩, ⟨281971, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨283009, by decide, by decide, by norm_num⟩, ⟨283027, by decide, by decide, by norm_num⟩⟩

private theorem interval_533 (n : ℕ) (hlo : 533 ≤ n)
    (hhi : n ≤ 540) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨284083, by decide, by decide, by norm_num⟩, ⟨284093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨285151, by decide, by decide, by norm_num⟩, ⟨285161, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨286199, by decide, by decide, by norm_num⟩, ⟨286243, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨287291, by decide, by decide, by norm_num⟩, ⟨287297, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨288361, by decide, by decide, by norm_num⟩, ⟨288383, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨289439, by decide, by decide, by norm_num⟩, ⟨289453, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨290509, by decide, by decide, by norm_num⟩, ⟨290527, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨291569, by decide, by decide, by norm_num⟩, ⟨291619, by decide, by decide, by norm_num⟩⟩

private theorem interval_541 (n : ℕ) (hlo : 541 ≤ n)
    (hhi : n ≤ 548) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨292679, by decide, by decide, by norm_num⟩, ⟨292693, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨293749, by decide, by decide, by norm_num⟩, ⟨293767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨294829, by decide, by decide, by norm_num⟩, ⟨294859, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨295909, by decide, by decide, by norm_num⟩, ⟨295937, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨297023, by decide, by decide, by norm_num⟩, ⟨297049, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨298099, by decide, by decide, by norm_num⟩, ⟨298153, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨299197, by decide, by decide, by norm_num⟩, ⟨299213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨300301, by decide, by decide, by norm_num⟩, ⟨300317, by decide, by decide, by norm_num⟩⟩

private theorem interval_549 (n : ℕ) (hlo : 549 ≤ n)
    (hhi : n ≤ 556) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨301381, by decide, by decide, by norm_num⟩, ⟨301403, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨302483, by decide, by decide, by norm_num⟩, ⟨302507, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨303593, by decide, by decide, by norm_num⟩, ⟨303613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨304687, by decide, by decide, by norm_num⟩, ⟨304709, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨305803, by decide, by decide, by norm_num⟩, ⟨305821, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨306913, by decide, by decide, by norm_num⟩, ⟨306919, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨308017, by decide, by decide, by norm_num⟩, ⟨308027, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨309131, by decide, by decide, by norm_num⟩, ⟨309137, by decide, by decide, by norm_num⟩⟩

private theorem interval_557 (n : ℕ) (hlo : 557 ≤ n)
    (hhi : n ≤ 564) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨310243, by decide, by decide, by norm_num⟩, ⟨310273, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨311359, by decide, by decide, by norm_num⟩, ⟨311371, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨312469, by decide, by decide, by norm_num⟩, ⟨312509, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨313597, by decide, by decide, by norm_num⟩, ⟨313603, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨314719, by decide, by decide, by norm_num⟩, ⟨314723, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨315829, by decide, by decide, by norm_num⟩, ⟨315851, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨316961, by decide, by decide, by norm_num⟩, ⟨316991, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨318077, by decide, by decide, by norm_num⟩, ⟨318103, by decide, by decide, by norm_num⟩⟩

private theorem interval_565 (n : ℕ) (hlo : 565 ≤ n)
    (hhi : n ≤ 572) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨319223, by decide, by decide, by norm_num⟩, ⟨319237, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨320339, by decide, by decide, by norm_num⟩, ⟨320377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨321469, by decide, by decide, by norm_num⟩, ⟨321509, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨322613, by decide, by decide, by norm_num⟩, ⟨322627, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨323759, by decide, by decide, by norm_num⟩, ⟨323767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨324893, by decide, by decide, by norm_num⟩, ⟨324901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨326023, by decide, by decide, by norm_num⟩, ⟨326057, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨327179, by decide, by decide, by norm_num⟩, ⟨327193, by decide, by decide, by norm_num⟩⟩

private theorem interval_573 (n : ℕ) (hlo : 573 ≤ n)
    (hhi : n ≤ 580) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨328327, by decide, by decide, by norm_num⟩, ⟨328331, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨329473, by decide, by decide, by norm_num⟩, ⟨329489, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨330623, by decide, by decide, by norm_num⟩, ⟨330641, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨331769, by decide, by decide, by norm_num⟩, ⟨331777, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨332921, by decide, by decide, by norm_num⟩, ⟨332933, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨334069, by decide, by decide, by norm_num⟩, ⟨334093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨335221, by decide, by decide, by norm_num⟩, ⟨335249, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨336397, by decide, by decide, by norm_num⟩, ⟨336403, by decide, by decide, by norm_num⟩⟩

private theorem interval_581 (n : ℕ) (hlo : 581 ≤ n)
    (hhi : n ≤ 588) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨337543, by decide, by decide, by norm_num⟩, ⟨337583, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨338717, by decide, by decide, by norm_num⟩, ⟨338731, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨339887, by decide, by decide, by norm_num⟩, ⟨339907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨341041, by decide, by decide, by norm_num⟩, ⟨341057, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨342211, by decide, by decide, by norm_num⟩, ⟨342233, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨343393, by decide, by decide, by norm_num⟩, ⟨343411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨344567, by decide, by decide, by norm_num⟩, ⟨344587, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨345739, by decide, by decide, by norm_num⟩, ⟨345749, by decide, by decide, by norm_num⟩⟩

private theorem interval_589 (n : ℕ) (hlo : 589 ≤ n)
    (hhi : n ≤ 596) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨346903, by decide, by decide, by norm_num⟩, ⟨346933, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨348097, by decide, by decide, by norm_num⟩, ⟨348149, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨349241, by decide, by decide, by norm_num⟩, ⟨349291, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨350459, by decide, by decide, by norm_num⟩, ⟨350503, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨351643, by decide, by decide, by norm_num⟩, ⟨351653, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨352831, by decide, by decide, by norm_num⟩, ⟨352837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨354023, by decide, by decide, by norm_num⟩, ⟨354031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨355211, by decide, by decide, by norm_num⟩, ⟨355261, by decide, by decide, by norm_num⟩⟩

private theorem interval_597 (n : ℕ) (hlo : 597 ≤ n)
    (hhi : n ≤ 604) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨356399, by decide, by decide, by norm_num⟩, ⟨356441, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨357593, by decide, by decide, by norm_num⟩, ⟨357611, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨358793, by decide, by decide, by norm_num⟩, ⟨358811, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨359987, by decide, by decide, by norm_num⟩, ⟨360007, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨361183, by decide, by decide, by norm_num⟩, ⟨361211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨362393, by decide, by decide, by norm_num⟩, ⟨362407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨363589, by decide, by decide, by norm_num⟩, ⟨363611, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨364801, by decide, by decide, by norm_num⟩, ⟨364829, by decide, by decide, by norm_num⟩⟩

private theorem interval_605 (n : ℕ) (hlo : 605 ≤ n)
    (hhi : n ≤ 612) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨366019, by decide, by decide, by norm_num⟩, ⟨366029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨367231, by decide, by decide, by norm_num⟩, ⟨367243, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨368447, by decide, by decide, by norm_num⟩, ⟨368453, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨369661, by decide, by decide, by norm_num⟩, ⟨369673, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨370879, by decide, by decide, by norm_num⟩, ⟨370883, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨372067, by decide, by decide, by norm_num⟩, ⟨372107, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨373301, by decide, by decide, by norm_num⟩, ⟨373327, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨374537, by decide, by decide, by norm_num⟩, ⟨374557, by decide, by decide, by norm_num⟩⟩

private theorem interval_613 (n : ℕ) (hlo : 613 ≤ n)
    (hhi : n ≤ 620) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨375761, by decide, by decide, by norm_num⟩, ⟨375773, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨376969, by decide, by decide, by norm_num⟩, ⟨377011, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨378223, by decide, by decide, by norm_num⟩, ⟨378229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨379451, by decide, by decide, by norm_num⟩, ⟨379459, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨380657, by decide, by decide, by norm_num⟩, ⟨380707, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨381917, by decide, by decide, by norm_num⟩, ⟨381937, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨383153, by decide, by decide, by norm_num⟩, ⟨383171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨384383, by decide, by decide, by norm_num⟩, ⟨384403, by decide, by decide, by norm_num⟩⟩

private theorem interval_621 (n : ℕ) (hlo : 621 ≤ n)
    (hhi : n ≤ 628) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨385639, by decide, by decide, by norm_num⟩, ⟨385657, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨386851, by decide, by decide, by norm_num⟩, ⟨386887, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨388117, by decide, by decide, by norm_num⟩, ⟨388133, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨389369, by decide, by decide, by norm_num⟩, ⟨389381, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨390581, by decide, by decide, by norm_num⟩, ⟨390647, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨391873, by decide, by decide, by norm_num⟩, ⟨391879, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨393121, by decide, by decide, by norm_num⟩, ⟨393137, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨394369, by decide, by decide, by norm_num⟩, ⟨394393, by decide, by decide, by norm_num⟩⟩

private theorem interval_629 (n : ℕ) (hlo : 629 ≤ n)
    (hhi : n ≤ 636) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨395627, by decide, by decide, by norm_num⟩, ⟨395657, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨396887, by decide, by decide, by norm_num⟩, ⟨396919, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨398149, by decide, by decide, by norm_num⟩, ⟨398171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨399409, by decide, by decide, by norm_num⟩, ⟨399433, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨400681, by decide, by decide, by norm_num⟩, ⟨400703, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨401953, by decide, by decide, by norm_num⟩, ⟨401957, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨403219, by decide, by decide, by norm_num⟩, ⟨403241, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨404489, by decide, by decide, by norm_num⟩, ⟨404497, by decide, by decide, by norm_num⟩⟩

private theorem interval_637 (n : ℕ) (hlo : 637 ≤ n)
    (hhi : n ≤ 644) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨405767, by decide, by decide, by norm_num⟩, ⟨405781, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨407023, by decide, by decide, by norm_num⟩, ⟨407047, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨408311, by decide, by decide, by norm_num⟩, ⟨408337, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨409597, by decide, by decide, by norm_num⟩, ⟨409609, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨410857, by decide, by decide, by norm_num⟩, ⟨410899, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨412157, by decide, by decide, by norm_num⟩, ⟨412171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨413443, by decide, by decide, by norm_num⟩, ⟨413461, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨414731, by decide, by decide, by norm_num⟩, ⟨414737, by decide, by decide, by norm_num⟩⟩

private theorem interval_645 (n : ℕ) (hlo : 645 ≤ n)
    (hhi : n ≤ 652) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨416023, by decide, by decide, by norm_num⟩, ⟨416071, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨417311, by decide, by decide, by norm_num⟩, ⟨417317, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨418603, by decide, by decide, by norm_num⟩, ⟨418631, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨419893, by decide, by decide, by norm_num⟩, ⟨419921, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨421189, by decide, by decide, by norm_num⟩, ⟨421207, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨422479, by decide, by decide, by norm_num⟩, ⟨422537, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨423791, by decide, by decide, by norm_num⟩, ⟨423803, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨425101, by decide, by decide, by norm_num⟩, ⟨425107, by decide, by decide, by norm_num⟩⟩

private theorem interval_653 (n : ℕ) (hlo : 653 ≤ n)
    (hhi : n ≤ 660) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨426407, by decide, by decide, by norm_num⟩, ⟨426421, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨427711, by decide, by decide, by norm_num⟩, ⟨427717, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨429017, by decide, by decide, by norm_num⟩, ⟨429043, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨430333, by decide, by decide, by norm_num⟩, ⟨430343, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨431621, by decide, by decide, by norm_num⟩, ⟨431657, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨432961, by decide, by decide, by norm_num⟩, ⟨432979, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨434267, by decide, by decide, by norm_num⟩, ⟨434293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨435593, by decide, by decide, by norm_num⟩, ⟨435619, by decide, by decide, by norm_num⟩⟩

private theorem interval_661 (n : ℕ) (hlo : 661 ≤ n)
    (hhi : n ≤ 668) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨436913, by decide, by decide, by norm_num⟩, ⟨436957, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨438241, by decide, by decide, by norm_num⟩, ⟨438253, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨439567, by decide, by decide, by norm_num⟩, ⟨439573, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨440893, by decide, by decide, by norm_num⟩, ⟨440903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨442217, by decide, by decide, by norm_num⟩, ⟨442229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨443551, by decide, by decide, by norm_num⟩, ⟨443561, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨444887, by decide, by decide, by norm_num⟩, ⟨444893, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨446221, by decide, by decide, by norm_num⟩, ⟨446227, by decide, by decide, by norm_num⟩⟩

private theorem interval_669 (n : ℕ) (hlo : 669 ≤ n)
    (hhi : n ≤ 676) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨447541, by decide, by decide, by norm_num⟩, ⟨447569, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨448883, by decide, by decide, by norm_num⟩, ⟨448907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨450239, by decide, by decide, by norm_num⟩, ⟨450257, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨451579, by decide, by decide, by norm_num⟩, ⟨451601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨452923, by decide, by decide, by norm_num⟩, ⟨452953, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨454253, by decide, by decide, by norm_num⟩, ⟨454277, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨455603, by decide, by decide, by norm_num⟩, ⟨455627, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨456959, by decide, by decide, by norm_num⟩, ⟨456979, by decide, by decide, by norm_num⟩⟩

private theorem interval_677 (n : ℕ) (hlo : 677 ≤ n)
    (hhi : n ≤ 684) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨458327, by decide, by decide, by norm_num⟩, ⟨458333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨459677, by decide, by decide, by norm_num⟩, ⟨459691, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨461017, by decide, by decide, by norm_num⟩, ⟨461051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨462377, by decide, by decide, by norm_num⟩, ⟨462401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨463753, by decide, by decide, by norm_num⟩, ⟨463763, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨465119, by decide, by decide, by norm_num⟩, ⟨465133, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨466483, by decide, by decide, by norm_num⟩, ⟨466517, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨467833, by decide, by decide, by norm_num⟩, ⟨467867, by decide, by decide, by norm_num⟩⟩

private theorem interval_685 (n : ℕ) (hlo : 685 ≤ n)
    (hhi : n ≤ 692) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨469219, by decide, by decide, by norm_num⟩, ⟨469229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨470593, by decide, by decide, by norm_num⟩, ⟨470597, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨471959, by decide, by decide, by norm_num⟩, ⟨471997, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨473327, by decide, by decide, by norm_num⟩, ⟨473351, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨474709, by decide, by decide, by norm_num⟩, ⟨474737, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨476089, by decide, by decide, by norm_num⟩, ⟨476101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨477469, by decide, by decide, by norm_num⟩, ⟨477497, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨478861, by decide, by decide, by norm_num⟩, ⟨478871, by decide, by decide, by norm_num⟩⟩

private theorem interval_693 (n : ℕ) (hlo : 693 ≤ n)
    (hhi : n ≤ 700) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨480209, by decide, by decide, by norm_num⟩, ⟨480287, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨481633, by decide, by decide, by norm_num⟩, ⟨481639, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨483017, by decide, by decide, by norm_num⟩, ⟨483031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨484411, by decide, by decide, by norm_num⟩, ⟨484417, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨485777, by decide, by decide, by norm_num⟩, ⟨485819, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨487187, by decide, by decide, by norm_num⟩, ⟨487211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨488573, by decide, by decide, by norm_num⟩, ⟨488603, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨489989, by decide, by decide, by norm_num⟩, ⟨490001, by decide, by decide, by norm_num⟩⟩

private theorem interval_701 (n : ℕ) (hlo : 701 ≤ n)
    (hhi : n ≤ 708) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨491377, by decide, by decide, by norm_num⟩, ⟨491417, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨492799, by decide, by decide, by norm_num⟩, ⟨492839, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨494191, by decide, by decide, by norm_num⟩, ⟨494213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨495613, by decide, by decide, by norm_num⟩, ⟨495617, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨497017, by decide, by decide, by norm_num⟩, ⟨497041, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨498409, by decide, by decide, by norm_num⟩, ⟨498439, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨499819, by decide, by decide, by norm_num⟩, ⟨499853, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨501257, by decide, by decide, by norm_num⟩, ⟨501271, by decide, by decide, by norm_num⟩⟩

private theorem interval_709 (n : ℕ) (hlo : 709 ≤ n)
    (hhi : n ≤ 716) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨502669, by decide, by decide, by norm_num⟩, ⟨502687, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨504073, by decide, by decide, by norm_num⟩, ⟨504103, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨505513, by decide, by decide, by norm_num⟩, ⟨505523, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨506941, by decide, by decide, by norm_num⟩, ⟨506963, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨508367, by decide, by decide, by norm_num⟩, ⟨508373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨509783, by decide, by decide, by norm_num⟩, ⟨509797, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨511223, by decide, by decide, by norm_num⟩, ⟨511237, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨512641, by decide, by decide, by norm_num⟩, ⟨512657, by decide, by decide, by norm_num⟩⟩

private theorem interval_717 (n : ℕ) (hlo : 717 ≤ n)
    (hhi : n ≤ 724) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨514081, by decide, by decide, by norm_num⟩, ⟨514093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨515519, by decide, by decide, by norm_num⟩, ⟨515539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨516959, by decide, by decide, by norm_num⟩, ⟨516973, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨518389, by decide, by decide, by norm_num⟩, ⟨518411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨519817, by decide, by decide, by norm_num⟩, ⟨519863, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨521281, by decide, by decide, by norm_num⟩, ⟨521299, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨522719, by decide, by decide, by norm_num⟩, ⟨522737, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨524171, by decide, by decide, by norm_num⟩, ⟨524189, by decide, by decide, by norm_num⟩⟩

private theorem interval_725 (n : ℕ) (hlo : 725 ≤ n)
    (hhi : n ≤ 732) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨525607, by decide, by decide, by norm_num⟩, ⟨525641, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨527071, by decide, by decide, by norm_num⟩, ⟨527081, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨528527, by decide, by decide, by norm_num⟩, ⟨528559, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨529981, by decide, by decide, by norm_num⟩, ⟨529987, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨531383, by decide, by decide, by norm_num⟩, ⟨531457, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨532867, by decide, by decide, by norm_num⟩, ⟨532907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨534341, by decide, by decide, by norm_num⟩, ⟨534367, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨535811, by decide, by decide, by norm_num⟩, ⟨535849, by decide, by decide, by norm_num⟩⟩

private theorem interval_733 (n : ℕ) (hlo : 733 ≤ n)
    (hhi : n ≤ 740) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨537287, by decide, by decide, by norm_num⟩, ⟨537307, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨538751, by decide, by decide, by norm_num⟩, ⟨538763, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨540217, by decide, by decide, by norm_num⟩, ⟨540233, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨541693, by decide, by decide, by norm_num⟩, ⟨541699, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨543163, by decide, by decide, by norm_num⟩, ⟨543187, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨544631, by decide, by decide, by norm_num⟩, ⟨544651, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨546109, by decide, by decide, by norm_num⟩, ⟨546137, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨547583, by decide, by decide, by norm_num⟩, ⟨547601, by decide, by decide, by norm_num⟩⟩

private theorem interval_741 (n : ℕ) (hlo : 741 ≤ n)
    (hhi : n ≤ 748) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨549071, by decide, by decide, by norm_num⟩, ⟨549089, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨550553, by decide, by decide, by norm_num⟩, ⟨550577, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨552047, by decide, by decide, by norm_num⟩, ⟨552053, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨553529, by decide, by decide, by norm_num⟩, ⟨553543, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨554977, by decide, by decide, by norm_num⟩, ⟨555029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨556513, by decide, by decide, by norm_num⟩, ⟨556519, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨558007, by decide, by decide, by norm_num⟩, ⟨558017, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨559483, by decide, by decide, by norm_num⟩, ⟨559511, by decide, by decide, by norm_num⟩⟩

private theorem interval_749 (n : ℕ) (hlo : 749 ≤ n)
    (hhi : n ≤ 756) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨560977, by decide, by decide, by norm_num⟩, ⟨561019, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨562493, by decide, by decide, by norm_num⟩, ⟨562501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨563999, by decide, by decide, by norm_num⟩, ⟨564013, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨565489, by decide, by decide, by norm_num⟩, ⟨565507, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨566999, by decide, by decide, by norm_num⟩, ⟨567011, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨568493, by decide, by decide, by norm_num⟩, ⟨568523, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨570013, by decide, by decide, by norm_num⟩, ⟨570029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨571531, by decide, by decide, by norm_num⟩, ⟨571541, by decide, by decide, by norm_num⟩⟩

private theorem interval_757 (n : ℕ) (hlo : 757 ≤ n)
    (hhi : n ≤ 764) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨573047, by decide, by decide, by norm_num⟩, ⟨573101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨574547, by decide, by decide, by norm_num⟩, ⟨574597, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨576049, by decide, by decide, by norm_num⟩, ⟨576089, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨577589, by decide, by decide, by norm_num⟩, ⟨577601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨579119, by decide, by decide, by norm_num⟩, ⟨579133, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨580639, by decide, by decide, by norm_num⟩, ⟨580663, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨582167, by decide, by decide, by norm_num⟩, ⟨582173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨583673, by decide, by decide, by norm_num⟩, ⟨583697, by decide, by decide, by norm_num⟩⟩

private theorem interval_765 (n : ℕ) (hlo : 765 ≤ n)
    (hhi : n ≤ 772) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨585217, by decide, by decide, by norm_num⟩, ⟨585251, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨586741, by decide, by decide, by norm_num⟩, ⟨586769, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨588277, by decide, by decide, by norm_num⟩, ⟨588293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨589811, by decide, by decide, by norm_num⟩, ⟨589829, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨591341, by decide, by decide, by norm_num⟩, ⟨591377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨592897, by decide, by decide, by norm_num⟩, ⟨592903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨594427, by decide, by decide, by norm_num⟩, ⟨594449, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨595981, by decide, by decide, by norm_num⟩, ⟨596009, by decide, by decide, by norm_num⟩⟩

private theorem interval_773 (n : ℕ) (hlo : 773 ≤ n)
    (hhi : n ≤ 780) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨597523, by decide, by decide, by norm_num⟩, ⟨597539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨599069, by decide, by decide, by norm_num⟩, ⟨599087, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨600623, by decide, by decide, by norm_num⟩, ⟨600631, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨602153, by decide, by decide, by norm_num⟩, ⟨602179, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨603719, by decide, by decide, by norm_num⟩, ⟨603731, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨605261, by decide, by decide, by norm_num⟩, ⟨605309, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨606839, by decide, by decide, by norm_num⟩, ⟨606847, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨608393, by decide, by decide, by norm_num⟩, ⟨608401, by decide, by decide, by norm_num⟩⟩

private theorem interval_781 (n : ℕ) (hlo : 781 ≤ n)
    (hhi : n ≤ 788) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨609929, by decide, by decide, by norm_num⟩, ⟨609979, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨611497, by decide, by decide, by norm_num⟩, ⟨611531, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨613061, by decide, by decide, by norm_num⟩, ⟨613097, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨614639, by decide, by decide, by norm_num⟩, ⟨614657, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨616223, by decide, by decide, by norm_num⟩, ⟨616229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨617791, by decide, by decide, by norm_num⟩, ⟨617801, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨619363, by decide, by decide, by norm_num⟩, ⟨619373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨620933, by decide, by decide, by norm_num⟩, ⟨620947, by decide, by decide, by norm_num⟩⟩

private theorem interval_789 (n : ℕ) (hlo : 789 ≤ n)
    (hhi : n ≤ 796) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨622519, by decide, by decide, by norm_num⟩, ⟨622529, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨624097, by decide, by decide, by norm_num⟩, ⟨624119, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨625663, by decide, by decide, by norm_num⟩, ⟨625697, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨627257, by decide, by decide, by norm_num⟩, ⟨627269, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨628841, by decide, by decide, by norm_num⟩, ⟨628861, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨630433, by decide, by decide, by norm_num⟩, ⟨630451, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨631993, by decide, by decide, by norm_num⟩, ⟨632029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨633613, by decide, by decide, by norm_num⟩, ⟨633623, by decide, by decide, by norm_num⟩⟩

private theorem interval_797 (n : ℕ) (hlo : 797 ≤ n)
    (hhi : n ≤ 804) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨635207, by decide, by decide, by norm_num⟩, ⟨635249, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨636781, by decide, by decide, by norm_num⟩, ⟨636809, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨638371, by decide, by decide, by norm_num⟩, ⟨638423, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨639997, by decide, by decide, by norm_num⟩, ⟨640007, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨641581, by decide, by decide, by norm_num⟩, ⟨641623, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨643199, by decide, by decide, by norm_num⟩, ⟨643213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨644801, by decide, by decide, by norm_num⟩, ⟨644837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨646411, by decide, by decide, by norm_num⟩, ⟨646421, by decide, by decide, by norm_num⟩⟩

private theorem interval_805 (n : ℕ) (hlo : 805 ≤ n)
    (hhi : n ≤ 812) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨648019, by decide, by decide, by norm_num⟩, ⟨648029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨649633, by decide, by decide, by norm_num⟩, ⟨649639, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨651247, by decide, by decide, by norm_num⟩, ⟨651251, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨652853, by decide, by decide, by norm_num⟩, ⟨652871, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨654439, by decide, by decide, by norm_num⟩, ⟨654491, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨656077, by decide, by decide, by norm_num⟩, ⟨656113, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨657719, by decide, by decide, by norm_num⟩, ⟨657743, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨659333, by decide, by decide, by norm_num⟩, ⟨659353, by decide, by decide, by norm_num⟩⟩

private theorem interval_813 (n : ℕ) (hlo : 813 ≤ n)
    (hhi : n ≤ 820) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨660949, by decide, by decide, by norm_num⟩, ⟨660973, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨662591, by decide, by decide, by norm_num⟩, ⟨662617, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨664211, by decide, by decide, by norm_num⟩, ⟨664243, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨665843, by decide, by decide, by norm_num⟩, ⟨665857, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨667487, by decide, by decide, by norm_num⟩, ⟨667501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨669121, by decide, by decide, by norm_num⟩, ⟨669127, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨670739, by decide, by decide, by norm_num⟩, ⟨670763, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨672379, by decide, by decide, by norm_num⟩, ⟨672439, by decide, by decide, by norm_num⟩⟩

private theorem interval_821 (n : ℕ) (hlo : 821 ≤ n)
    (hhi : n ≤ 828) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨674017, by decide, by decide, by norm_num⟩, ⟨674057, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨675643, by decide, by decide, by norm_num⟩, ⟨675713, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨677323, by decide, by decide, by norm_num⟩, ⟨677333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨678971, by decide, by decide, by norm_num⟩, ⟨678989, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨680623, by decide, by decide, by norm_num⟩, ⟨680633, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨682259, by decide, by decide, by norm_num⟩, ⟨682277, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨683923, by decide, by decide, by norm_num⟩, ⟨683933, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨685547, by decide, by decide, by norm_num⟩, ⟨685591, by decide, by decide, by norm_num⟩⟩

private theorem interval_829 (n : ℕ) (hlo : 829 ≤ n)
    (hhi : n ≤ 836) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨687233, by decide, by decide, by norm_num⟩, ⟨687277, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨688889, by decide, by decide, by norm_num⟩, ⟨688907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨690553, by decide, by decide, by norm_num⟩, ⟨690583, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨692221, by decide, by decide, by norm_num⟩, ⟨692239, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨693881, by decide, by decide, by norm_num⟩, ⟨693943, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨695509, by decide, by decide, by norm_num⟩, ⟨695561, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨697217, by decide, by decide, by norm_num⟩, ⟨697259, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨698891, by decide, by decide, by norm_num⟩, ⟨698899, by decide, by decide, by norm_num⟩⟩

private theorem interval_837 (n : ℕ) (hlo : 837 ≤ n)
    (hhi : n ≤ 844) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨700561, by decide, by decide, by norm_num⟩, ⟨700571, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨702239, by decide, by decide, by norm_num⟩, ⟨702257, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨703907, by decide, by decide, by norm_num⟩, ⟨703943, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨705559, by decide, by decide, by norm_num⟩, ⟨705613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨707279, by decide, by decide, by norm_num⟩, ⟨707293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨708959, by decide, by decide, by norm_num⟩, ⟨708979, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨710641, by decide, by decide, by norm_num⟩, ⟨710663, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨712331, by decide, by decide, by norm_num⟩, ⟨712339, by decide, by decide, by norm_num⟩⟩

private theorem interval_845 (n : ℕ) (hlo : 845 ≤ n)
    (hhi : n ≤ 852) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨713987, by decide, by decide, by norm_num⟩, ⟨714029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨715699, by decide, by decide, by norm_num⟩, ⟨715727, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨717397, by decide, by decide, by norm_num⟩, ⟨717413, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨719101, by decide, by decide, by norm_num⟩, ⟨719119, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨720793, by decide, by decide, by norm_num⟩, ⟨720829, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨722489, by decide, by decide, by norm_num⟩, ⟨722509, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨724187, by decide, by decide, by norm_num⟩, ⟨724211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨725897, by decide, by decide, by norm_num⟩, ⟨725909, by decide, by decide, by norm_num⟩⟩

private theorem interval_853 (n : ℕ) (hlo : 853 ≤ n)
    (hhi : n ≤ 860) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨727589, by decide, by decide, by norm_num⟩, ⟨727613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨729301, by decide, by decide, by norm_num⟩, ⟨729329, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨730999, by decide, by decide, by norm_num⟩, ⟨731033, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨732731, by decide, by decide, by norm_num⟩, ⟨732749, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨734443, by decide, by decide, by norm_num⟩, ⟨734471, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨736159, by decide, by decide, by norm_num⟩, ⟨736181, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨737873, by decide, by decide, by norm_num⟩, ⟨737887, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨739579, by decide, by decide, by norm_num⟩, ⟨739601, by decide, by decide, by norm_num⟩⟩

private theorem interval_861 (n : ℕ) (hlo : 861 ≤ n)
    (hhi : n ≤ 868) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨741283, by decide, by decide, by norm_num⟩, ⟨741337, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨743027, by decide, by decide, by norm_num⟩, ⟨743047, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨744767, by decide, by decide, by norm_num⟩, ⟨744791, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨746483, by decide, by decide, by norm_num⟩, ⟨746497, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨748219, by decide, by decide, by norm_num⟩, ⟨748249, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨749941, by decide, by decide, by norm_num⟩, ⟨749971, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨751669, by decide, by decide, by norm_num⟩, ⟨751691, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨753421, by decide, by decide, by norm_num⟩, ⟨753427, by decide, by decide, by norm_num⟩⟩

private theorem interval_869 (n : ℕ) (hlo : 869 ≤ n)
    (hhi : n ≤ 876) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨755147, by decide, by decide, by norm_num⟩, ⟨755171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨756887, by decide, by decide, by norm_num⟩, ⟨756919, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨758633, by decide, by decide, by norm_num⟩, ⟨758671, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨760373, by decide, by decide, by norm_num⟩, ⟨760411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨762121, by decide, by decide, by norm_num⟩, ⟨762187, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨763859, by decide, by decide, by norm_num⟩, ⟨763879, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨765623, by decide, by decide, by norm_num⟩, ⟨765649, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨767359, by decide, by decide, by norm_num⟩, ⟨767381, by decide, by decide, by norm_num⟩⟩

private theorem interval_877 (n : ℕ) (hlo : 877 ≤ n)
    (hhi : n ≤ 884) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨769123, by decide, by decide, by norm_num⟩, ⟨769147, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨770881, by decide, by decide, by norm_num⟩, ⟨770897, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨772631, by decide, by decide, by norm_num⟩, ⟨772649, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨774377, by decide, by decide, by norm_num⟩, ⟨774427, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨776159, by decide, by decide, by norm_num⟩, ⟨776173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨777919, by decide, by decide, by norm_num⟩, ⟨777977, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨779663, by decide, by decide, by norm_num⟩, ⟨779693, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨781453, by decide, by decide, by norm_num⟩, ⟨781481, by decide, by decide, by norm_num⟩⟩

private theorem interval_885 (n : ℕ) (hlo : 885 ≤ n)
    (hhi : n ≤ 892) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨783197, by decide, by decide, by norm_num⟩, ⟨783227, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨784981, by decide, by decide, by norm_num⟩, ⟨785003, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨786763, by decide, by decide, by norm_num⟩, ⟨786803, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨788537, by decide, by decide, by norm_num⟩, ⟨788549, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨790291, by decide, by decide, by norm_num⟩, ⟨790327, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨792073, by decide, by decide, by norm_num⟩, ⟨792101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨793867, by decide, by decide, by norm_num⟩, ⟨793889, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨795661, by decide, by decide, by norm_num⟩, ⟨795667, by decide, by decide, by norm_num⟩⟩

private theorem interval_893 (n : ℕ) (hlo : 893 ≤ n)
    (hhi : n ≤ 900) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨797429, by decide, by decide, by norm_num⟩, ⟨797473, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨799223, by decide, by decide, by norm_num⟩, ⟨799259, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨801019, by decide, by decide, by norm_num⟩, ⟨801037, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨802811, by decide, by decide, by norm_num⟩, ⟨802829, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨804607, by decide, by decide, by norm_num⟩, ⟨804611, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨806389, by decide, by decide, by norm_num⟩, ⟨806447, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨808187, by decide, by decide, by norm_num⟩, ⟨808211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨809993, by decide, by decide, by norm_num⟩, ⟨810013, by decide, by decide, by norm_num⟩⟩

private theorem interval_901 (n : ℕ) (hlo : 901 ≤ n)
    (hhi : n ≤ 908) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨811799, by decide, by decide, by norm_num⟩, ⟨811819, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨813601, by decide, by decide, by norm_num⟩, ⟨813613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨815401, by decide, by decide, by norm_num⟩, ⟨815411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨817211, by decide, by decide, by norm_num⟩, ⟨817237, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨819017, by decide, by decide, by norm_num⟩, ⟨819029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨820793, by decide, by decide, by norm_num⟩, ⟨820837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨822631, by decide, by decide, by norm_num⟩, ⟨822667, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨824459, by decide, by decide, by norm_num⟩, ⟨824477, by decide, by decide, by norm_num⟩⟩

private theorem interval_909 (n : ℕ) (hlo : 909 ≤ n)
    (hhi : n ≤ 916) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨826271, by decide, by decide, by norm_num⟩, ⟨826283, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨828071, by decide, by decide, by norm_num⟩, ⟨828101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨829883, by decide, by decide, by norm_num⟩, ⟨829949, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨831739, by decide, by decide, by norm_num⟩, ⟨831751, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨833563, by decide, by decide, by norm_num⟩, ⟨833593, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨835391, by decide, by decide, by norm_num⟩, ⟨835399, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨837203, by decide, by decide, by norm_num⟩, ⟨837257, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨839051, by decide, by decide, by norm_num⟩, ⟨839071, by decide, by decide, by norm_num⟩⟩

private theorem interval_917 (n : ℕ) (hlo : 917 ≤ n)
    (hhi : n ≤ 924) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨840863, by decide, by decide, by norm_num⟩, ⟨840907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨842701, by decide, by decide, by norm_num⟩, ⟨842729, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨844553, by decide, by decide, by norm_num⟩, ⟨844601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨846397, by decide, by decide, by norm_num⟩, ⟨846401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨848227, by decide, by decide, by norm_num⟩, ⟨848251, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨850081, by decide, by decide, by norm_num⟩, ⟨850093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨851899, by decide, by decide, by norm_num⟩, ⟨851953, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨853763, by decide, by decide, by norm_num⟩, ⟨853793, by decide, by decide, by norm_num⟩⟩

private theorem interval_925 (n : ℕ) (hlo : 925 ≤ n)
    (hhi : n ≤ 932) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨855619, by decide, by decide, by norm_num⟩, ⟨855641, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨857471, by decide, by decide, by norm_num⟩, ⟨857513, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨859321, by decide, by decide, by norm_num⟩, ⟨859361, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨861167, by decide, by decide, by norm_num⟩, ⟨861191, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨863017, by decide, by decide, by norm_num⟩, ⟨863047, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨864887, by decide, by decide, by norm_num⟩, ⟨864901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨866759, by decide, by decide, by norm_num⟩, ⟨866777, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨868613, by decide, by decide, by norm_num⟩, ⟨868639, by decide, by decide, by norm_num⟩⟩

private theorem interval_933 (n : ℕ) (hlo : 933 ≤ n)
    (hhi : n ≤ 940) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨870479, by decide, by decide, by norm_num⟩, ⟨870491, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨872353, by decide, by decide, by norm_num⟩, ⟨872369, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨874217, by decide, by decide, by norm_num⟩, ⟨874229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨876079, by decide, by decide, by norm_num⟩, ⟨876097, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨877949, by decide, by decide, by norm_num⟩, ⟨877997, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨879839, by decide, by decide, by norm_num⟩, ⟨879859, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨881711, by decide, by decide, by norm_num⟩, ⟨881729, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨883579, by decide, by decide, by norm_num⟩, ⟨883613, by decide, by decide, by norm_num⟩⟩

private theorem interval_941 (n : ℕ) (hlo : 941 ≤ n)
    (hhi : n ≤ 948) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨885473, by decide, by decide, by norm_num⟩, ⟨885487, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨887333, by decide, by decide, by norm_num⟩, ⟨887377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨889247, by decide, by decide, by norm_num⟩, ⟨889261, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨891133, by decide, by decide, by norm_num⟩, ⟨891151, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨893023, by decide, by decide, by norm_num⟩, ⟨893029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨894893, by decide, by decide, by norm_num⟩, ⟨894917, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨896803, by decide, by decide, by norm_num⟩, ⟨896837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨898691, by decide, by decide, by norm_num⟩, ⟨898717, by decide, by decide, by norm_num⟩⟩

private theorem interval_949 (n : ℕ) (hlo : 949 ≤ n)
    (hhi : n ≤ 956) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨900593, by decide, by decide, by norm_num⟩, ⟨900607, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨902483, by decide, by decide, by norm_num⟩, ⟨902501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨904399, by decide, by decide, by norm_num⟩, ⟨904441, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨906293, by decide, by decide, by norm_num⟩, ⟨906313, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨908197, by decide, by decide, by norm_num⟩, ⟨908213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨910109, by decide, by decide, by norm_num⟩, ⟨910121, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨912007, by decide, by decide, by norm_num⟩, ⟨912031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨913933, by decide, by decide, by norm_num⟩, ⟨913943, by decide, by decide, by norm_num⟩⟩

private theorem interval_957 (n : ℕ) (hlo : 957 ≤ n)
    (hhi : n ≤ 964) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨915839, by decide, by decide, by norm_num⟩, ⟨915851, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨917759, by decide, by decide, by norm_num⟩, ⟨917767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨919679, by decide, by decide, by norm_num⟩, ⟨919691, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨921589, by decide, by decide, by norm_num⟩, ⟨921601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨923513, by decide, by decide, by norm_num⟩, ⟨923539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨925423, by decide, by decide, by norm_num⟩, ⟨925447, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨927361, by decide, by decide, by norm_num⟩, ⟨927373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨929293, by decide, by decide, by norm_num⟩, ⟨929303, by decide, by decide, by norm_num⟩⟩

private theorem interval_965 (n : ℕ) (hlo : 965 ≤ n)
    (hhi : n ≤ 972) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨931213, by decide, by decide, by norm_num⟩, ⟨931237, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨933151, by decide, by decide, by norm_num⟩, ⟨933157, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨935071, by decide, by decide, by norm_num⟩, ⟨935093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨937009, by decide, by decide, by norm_num⟩, ⟨937031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨938953, by decide, by decide, by norm_num⟩, ⟨938963, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨940889, by decide, by decide, by norm_num⟩, ⟨940903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨942827, by decide, by decide, by norm_num⟩, ⟨942847, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨944777, by decide, by decide, by norm_num⟩, ⟨944803, by decide, by decide, by norm_num⟩⟩

private theorem interval_973 (n : ℕ) (hlo : 973 ≤ n)
    (hhi : n ≤ 980) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨946727, by decide, by decide, by norm_num⟩, ⟨946733, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨948671, by decide, by decide, by norm_num⟩, ⟨948707, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨950617, by decide, by decide, by norm_num⟩, ⟨950633, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨952573, by decide, by decide, by norm_num⟩, ⟨952583, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨954517, by decide, by decide, by norm_num⟩, ⟨954539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨956477, by decide, by decide, by norm_num⟩, ⟨956503, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨958439, by decide, by decide, by norm_num⟩, ⟨958459, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨960389, by decide, by decide, by norm_num⟩, ⟨960419, by decide, by decide, by norm_num⟩⟩

private theorem interval_981 (n : ℕ) (hlo : 981 ≤ n)
    (hhi : n ≤ 988) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨962341, by decide, by decide, by norm_num⟩, ⟨962363, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨964309, by decide, by decide, by norm_num⟩, ⟨964333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨966271, by decide, by decide, by norm_num⟩, ⟨966293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨968251, by decide, by decide, by norm_num⟩, ⟨968263, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨970219, by decide, by decide, by norm_num⟩, ⟨970231, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨972163, by decide, by decide, by norm_num⟩, ⟨972197, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨974167, by decide, by decide, by norm_num⟩, ⟨974177, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨976127, by decide, by decide, by norm_num⟩, ⟨976147, by decide, by decide, by norm_num⟩⟩

private theorem interval_989 (n : ℕ) (hlo : 989 ≤ n)
    (hhi : n ≤ 996) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨978113, by decide, by decide, by norm_num⟩, ⟨978149, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨980081, by decide, by decide, by norm_num⟩, ⟨980107, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨982067, by decide, by decide, by norm_num⟩, ⟨982087, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨984059, by decide, by decide, by norm_num⟩, ⟨984083, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨986047, by decide, by decide, by norm_num⟩, ⟨986053, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨988033, by decide, by decide, by norm_num⟩, ⟨988051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨990023, by decide, by decide, by norm_num⟩, ⟨990037, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨992011, by decide, by decide, by norm_num⟩, ⟨992021, by decide, by decide, by norm_num⟩⟩

private theorem interval_997 (n : ℕ) (hlo : 997 ≤ n)
    (hhi : n ≤ 1000) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨993997, by decide, by decide, by norm_num⟩, ⟨994013, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨996001, by decide, by decide, by norm_num⟩, ⟨996011, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨997991, by decide, by decide, by norm_num⟩, ⟨998009, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨999983, by decide, by decide, by norm_num⟩, ⟨1000003, by decide, by decide, by norm_num⟩⟩

theorem oppermann_prefix_shard2_ok : Specs.OppermannPrefixShard2Spec := by
  intro n hlo hhi
  by_cases h : n ≤ 756
  · by_cases h : n ≤ 628
    · by_cases h : n ≤ 564
      · by_cases h : n ≤ 532
        · by_cases h : n ≤ 516
          · by_cases h : n ≤ 508
            · exact interval_501 n (by omega) (by omega)
            · exact interval_509 n (by omega) (by omega)
          · by_cases h : n ≤ 524
            · exact interval_517 n (by omega) (by omega)
            · exact interval_525 n (by omega) (by omega)
        · by_cases h : n ≤ 548
          · by_cases h : n ≤ 540
            · exact interval_533 n (by omega) (by omega)
            · exact interval_541 n (by omega) (by omega)
          · by_cases h : n ≤ 556
            · exact interval_549 n (by omega) (by omega)
            · exact interval_557 n (by omega) (by omega)
      · by_cases h : n ≤ 596
        · by_cases h : n ≤ 580
          · by_cases h : n ≤ 572
            · exact interval_565 n (by omega) (by omega)
            · exact interval_573 n (by omega) (by omega)
          · by_cases h : n ≤ 588
            · exact interval_581 n (by omega) (by omega)
            · exact interval_589 n (by omega) (by omega)
        · by_cases h : n ≤ 612
          · by_cases h : n ≤ 604
            · exact interval_597 n (by omega) (by omega)
            · exact interval_605 n (by omega) (by omega)
          · by_cases h : n ≤ 620
            · exact interval_613 n (by omega) (by omega)
            · exact interval_621 n (by omega) (by omega)
    · by_cases h : n ≤ 692
      · by_cases h : n ≤ 660
        · by_cases h : n ≤ 644
          · by_cases h : n ≤ 636
            · exact interval_629 n (by omega) (by omega)
            · exact interval_637 n (by omega) (by omega)
          · by_cases h : n ≤ 652
            · exact interval_645 n (by omega) (by omega)
            · exact interval_653 n (by omega) (by omega)
        · by_cases h : n ≤ 676
          · by_cases h : n ≤ 668
            · exact interval_661 n (by omega) (by omega)
            · exact interval_669 n (by omega) (by omega)
          · by_cases h : n ≤ 684
            · exact interval_677 n (by omega) (by omega)
            · exact interval_685 n (by omega) (by omega)
      · by_cases h : n ≤ 724
        · by_cases h : n ≤ 708
          · by_cases h : n ≤ 700
            · exact interval_693 n (by omega) (by omega)
            · exact interval_701 n (by omega) (by omega)
          · by_cases h : n ≤ 716
            · exact interval_709 n (by omega) (by omega)
            · exact interval_717 n (by omega) (by omega)
        · by_cases h : n ≤ 740
          · by_cases h : n ≤ 732
            · exact interval_725 n (by omega) (by omega)
            · exact interval_733 n (by omega) (by omega)
          · by_cases h : n ≤ 748
            · exact interval_741 n (by omega) (by omega)
            · exact interval_749 n (by omega) (by omega)
  · by_cases h : n ≤ 884
    · by_cases h : n ≤ 820
      · by_cases h : n ≤ 788
        · by_cases h : n ≤ 772
          · by_cases h : n ≤ 764
            · exact interval_757 n (by omega) (by omega)
            · exact interval_765 n (by omega) (by omega)
          · by_cases h : n ≤ 780
            · exact interval_773 n (by omega) (by omega)
            · exact interval_781 n (by omega) (by omega)
        · by_cases h : n ≤ 804
          · by_cases h : n ≤ 796
            · exact interval_789 n (by omega) (by omega)
            · exact interval_797 n (by omega) (by omega)
          · by_cases h : n ≤ 812
            · exact interval_805 n (by omega) (by omega)
            · exact interval_813 n (by omega) (by omega)
      · by_cases h : n ≤ 852
        · by_cases h : n ≤ 836
          · by_cases h : n ≤ 828
            · exact interval_821 n (by omega) (by omega)
            · exact interval_829 n (by omega) (by omega)
          · by_cases h : n ≤ 844
            · exact interval_837 n (by omega) (by omega)
            · exact interval_845 n (by omega) (by omega)
        · by_cases h : n ≤ 868
          · by_cases h : n ≤ 860
            · exact interval_853 n (by omega) (by omega)
            · exact interval_861 n (by omega) (by omega)
          · by_cases h : n ≤ 876
            · exact interval_869 n (by omega) (by omega)
            · exact interval_877 n (by omega) (by omega)
    · by_cases h : n ≤ 948
      · by_cases h : n ≤ 916
        · by_cases h : n ≤ 900
          · by_cases h : n ≤ 892
            · exact interval_885 n (by omega) (by omega)
            · exact interval_893 n (by omega) (by omega)
          · by_cases h : n ≤ 908
            · exact interval_901 n (by omega) (by omega)
            · exact interval_909 n (by omega) (by omega)
        · by_cases h : n ≤ 932
          · by_cases h : n ≤ 924
            · exact interval_917 n (by omega) (by omega)
            · exact interval_925 n (by omega) (by omega)
          · by_cases h : n ≤ 940
            · exact interval_933 n (by omega) (by omega)
            · exact interval_941 n (by omega) (by omega)
      · by_cases h : n ≤ 980
        · by_cases h : n ≤ 964
          · by_cases h : n ≤ 956
            · exact interval_949 n (by omega) (by omega)
            · exact interval_957 n (by omega) (by omega)
          · by_cases h : n ≤ 972
            · exact interval_965 n (by omega) (by omega)
            · exact interval_973 n (by omega) (by omega)
        · by_cases h : n ≤ 996
          · by_cases h : n ≤ 988
            · exact interval_981 n (by omega) (by omega)
            · exact interval_989 n (by omega) (by omega)
          · exact interval_997 n (by omega) (by omega)

end LegendreOppermannDag.OppermannPrefixShard2
