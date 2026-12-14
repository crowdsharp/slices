import LegendreOppermannDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace LegendreOppermannDag.OppermannPrefixShard1

private theorem interval_2 (n : ℕ) (hlo : 2 ≤ n)
    (hhi : n ≤ 9) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨3, by decide, by decide, by norm_num⟩, ⟨5, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7, by decide, by decide, by norm_num⟩, ⟨11, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨13, by decide, by decide, by norm_num⟩, ⟨17, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨23, by decide, by decide, by norm_num⟩, ⟨29, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨31, by decide, by decide, by norm_num⟩, ⟨37, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨47, by decide, by decide, by norm_num⟩, ⟨53, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨61, by decide, by decide, by norm_num⟩, ⟨67, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨79, by decide, by decide, by norm_num⟩, ⟨83, by decide, by decide, by norm_num⟩⟩

private theorem interval_10 (n : ℕ) (hlo : 10 ≤ n)
    (hhi : n ≤ 17) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨97, by decide, by decide, by norm_num⟩, ⟨101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨113, by decide, by decide, by norm_num⟩, ⟨127, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨139, by decide, by decide, by norm_num⟩, ⟨149, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨167, by decide, by decide, by norm_num⟩, ⟨173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨193, by decide, by decide, by norm_num⟩, ⟨197, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨223, by decide, by decide, by norm_num⟩, ⟨227, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨251, by decide, by decide, by norm_num⟩, ⟨257, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨283, by decide, by decide, by norm_num⟩, ⟨293, by decide, by decide, by norm_num⟩⟩

private theorem interval_18 (n : ℕ) (hlo : 18 ≤ n)
    (hhi : n ≤ 25) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨317, by decide, by decide, by norm_num⟩, ⟨331, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨359, by decide, by decide, by norm_num⟩, ⟨367, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨397, by decide, by decide, by norm_num⟩, ⟨401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨439, by decide, by decide, by norm_num⟩, ⟨443, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨479, by decide, by decide, by norm_num⟩, ⟨487, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨523, by decide, by decide, by norm_num⟩, ⟨541, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨571, by decide, by decide, by norm_num⟩, ⟨577, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨619, by decide, by decide, by norm_num⟩, ⟨631, by decide, by decide, by norm_num⟩⟩

private theorem interval_26 (n : ℕ) (hlo : 26 ≤ n)
    (hhi : n ≤ 33) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨673, by decide, by decide, by norm_num⟩, ⟨677, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨727, by decide, by decide, by norm_num⟩, ⟨733, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨773, by decide, by decide, by norm_num⟩, ⟨787, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨839, by decide, by decide, by norm_num⟩, ⟨853, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨887, by decide, by decide, by norm_num⟩, ⟨907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨953, by decide, by decide, by norm_num⟩, ⟨967, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1021, by decide, by decide, by norm_num⟩, ⟨1031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1087, by decide, by decide, by norm_num⟩, ⟨1091, by decide, by decide, by norm_num⟩⟩

private theorem interval_34 (n : ℕ) (hlo : 34 ≤ n)
    (hhi : n ≤ 41) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨1153, by decide, by decide, by norm_num⟩, ⟨1163, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1223, by decide, by decide, by norm_num⟩, ⟨1229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1291, by decide, by decide, by norm_num⟩, ⟨1297, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1367, by decide, by decide, by norm_num⟩, ⟨1373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1439, by decide, by decide, by norm_num⟩, ⟨1447, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1511, by decide, by decide, by norm_num⟩, ⟨1523, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1597, by decide, by decide, by norm_num⟩, ⟨1601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1669, by decide, by decide, by norm_num⟩, ⟨1693, by decide, by decide, by norm_num⟩⟩

private theorem interval_42 (n : ℕ) (hlo : 42 ≤ n)
    (hhi : n ≤ 49) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨1759, by decide, by decide, by norm_num⟩, ⟨1777, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1847, by decide, by decide, by norm_num⟩, ⟨1861, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨1933, by decide, by decide, by norm_num⟩, ⟨1949, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2017, by decide, by decide, by norm_num⟩, ⟨2027, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2113, by decide, by decide, by norm_num⟩, ⟨2129, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2207, by decide, by decide, by norm_num⟩, ⟨2213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2297, by decide, by decide, by norm_num⟩, ⟨2309, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2399, by decide, by decide, by norm_num⟩, ⟨2411, by decide, by decide, by norm_num⟩⟩

private theorem interval_50 (n : ℕ) (hlo : 50 ≤ n)
    (hhi : n ≤ 57) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨2477, by decide, by decide, by norm_num⟩, ⟨2503, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2593, by decide, by decide, by norm_num⟩, ⟨2609, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2699, by decide, by decide, by norm_num⟩, ⟨2707, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2803, by decide, by decide, by norm_num⟩, ⟨2819, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨2909, by decide, by decide, by norm_num⟩, ⟨2917, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3023, by decide, by decide, by norm_num⟩, ⟨3037, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3121, by decide, by decide, by norm_num⟩, ⟨3137, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3229, by decide, by decide, by norm_num⟩, ⟨3251, by decide, by decide, by norm_num⟩⟩

private theorem interval_58 (n : ℕ) (hlo : 58 ≤ n)
    (hhi : n ≤ 65) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨3361, by decide, by decide, by norm_num⟩, ⟨3371, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3469, by decide, by decide, by norm_num⟩, ⟨3491, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3593, by decide, by decide, by norm_num⟩, ⟨3607, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3719, by decide, by decide, by norm_num⟩, ⟨3727, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3833, by decide, by decide, by norm_num⟩, ⟨3847, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨3967, by decide, by decide, by norm_num⟩, ⟨3989, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4093, by decide, by decide, by norm_num⟩, ⟨4099, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4219, by decide, by decide, by norm_num⟩, ⟨4229, by decide, by decide, by norm_num⟩⟩

private theorem interval_66 (n : ℕ) (hlo : 66 ≤ n)
    (hhi : n ≤ 73) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨4349, by decide, by decide, by norm_num⟩, ⟨4357, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4483, by decide, by decide, by norm_num⟩, ⟨4493, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4621, by decide, by decide, by norm_num⟩, ⟨4637, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4759, by decide, by decide, by norm_num⟩, ⟨4783, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨4889, by decide, by decide, by norm_num⟩, ⟨4903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5039, by decide, by decide, by norm_num⟩, ⟨5051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5179, by decide, by decide, by norm_num⟩, ⟨5189, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5323, by decide, by decide, by norm_num⟩, ⟨5333, by decide, by decide, by norm_num⟩⟩

private theorem interval_74 (n : ℕ) (hlo : 74 ≤ n)
    (hhi : n ≤ 81) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨5471, by decide, by decide, by norm_num⟩, ⟨5477, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5623, by decide, by decide, by norm_num⟩, ⟨5639, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5749, by decide, by decide, by norm_num⟩, ⟨5779, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨5927, by decide, by decide, by norm_num⟩, ⟨5939, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨6079, by decide, by decide, by norm_num⟩, ⟨6089, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨6229, by decide, by decide, by norm_num⟩, ⟨6247, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨6397, by decide, by decide, by norm_num⟩, ⟨6421, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨6553, by decide, by decide, by norm_num⟩, ⟨6563, by decide, by decide, by norm_num⟩⟩

private theorem interval_82 (n : ℕ) (hlo : 82 ≤ n)
    (hhi : n ≤ 89) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨6719, by decide, by decide, by norm_num⟩, ⟨6733, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨6883, by decide, by decide, by norm_num⟩, ⟨6899, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7043, by decide, by decide, by norm_num⟩, ⟨7057, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7219, by decide, by decide, by norm_num⟩, ⟨7229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7393, by decide, by decide, by norm_num⟩, ⟨7411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7561, by decide, by decide, by norm_num⟩, ⟨7573, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7741, by decide, by decide, by norm_num⟩, ⟨7753, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨7919, by decide, by decide, by norm_num⟩, ⟨7927, by decide, by decide, by norm_num⟩⟩

private theorem interval_90 (n : ℕ) (hlo : 90 ≤ n)
    (hhi : n ≤ 97) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨8093, by decide, by decide, by norm_num⟩, ⟨8101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨8273, by decide, by decide, by norm_num⟩, ⟨8287, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨8461, by decide, by decide, by norm_num⟩, ⟨8467, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨8647, by decide, by decide, by norm_num⟩, ⟨8663, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨8831, by decide, by decide, by norm_num⟩, ⟨8837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨9013, by decide, by decide, by norm_num⟩, ⟨9029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨9209, by decide, by decide, by norm_num⟩, ⟨9221, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨9403, by decide, by decide, by norm_num⟩, ⟨9413, by decide, by decide, by norm_num⟩⟩

private theorem interval_98 (n : ℕ) (hlo : 98 ≤ n)
    (hhi : n ≤ 105) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨9601, by decide, by decide, by norm_num⟩, ⟨9613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨9791, by decide, by decide, by norm_num⟩, ⟨9803, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨9973, by decide, by decide, by norm_num⟩, ⟨10007, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨10193, by decide, by decide, by norm_num⟩, ⟨10211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨10399, by decide, by decide, by norm_num⟩, ⟨10427, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨10607, by decide, by decide, by norm_num⟩, ⟨10613, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨10799, by decide, by decide, by norm_num⟩, ⟨10831, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨11003, by decide, by decide, by norm_num⟩, ⟨11027, by decide, by decide, by norm_num⟩⟩

private theorem interval_106 (n : ℕ) (hlo : 106 ≤ n)
    (hhi : n ≤ 113) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨11213, by decide, by decide, by norm_num⟩, ⟨11239, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨11447, by decide, by decide, by norm_num⟩, ⟨11467, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨11657, by decide, by decide, by norm_num⟩, ⟨11677, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨11867, by decide, by decide, by norm_num⟩, ⟨11887, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨12097, by decide, by decide, by norm_num⟩, ⟨12101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨12301, by decide, by decide, by norm_num⟩, ⟨12323, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨12541, by decide, by decide, by norm_num⟩, ⟨12547, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨12763, by decide, by decide, by norm_num⟩, ⟨12781, by decide, by decide, by norm_num⟩⟩

private theorem interval_114 (n : ℕ) (hlo : 114 ≤ n)
    (hhi : n ≤ 121) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨12983, by decide, by decide, by norm_num⟩, ⟨13001, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨13219, by decide, by decide, by norm_num⟩, ⟨13229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨13451, by decide, by decide, by norm_num⟩, ⟨13457, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨13687, by decide, by decide, by norm_num⟩, ⟨13691, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨13921, by decide, by decide, by norm_num⟩, ⟨13931, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨14159, by decide, by decide, by norm_num⟩, ⟨14173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨14389, by decide, by decide, by norm_num⟩, ⟨14401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨14639, by decide, by decide, by norm_num⟩, ⟨14653, by decide, by decide, by norm_num⟩⟩

private theorem interval_122 (n : ℕ) (hlo : 122 ≤ n)
    (hhi : n ≤ 129) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨14879, by decide, by decide, by norm_num⟩, ⟨14887, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨15121, by decide, by decide, by norm_num⟩, ⟨15131, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨15373, by decide, by decide, by norm_num⟩, ⟨15377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨15619, by decide, by decide, by norm_num⟩, ⟨15629, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨15859, by decide, by decide, by norm_num⟩, ⟨15877, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨16127, by decide, by decide, by norm_num⟩, ⟨16139, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨16381, by decide, by decide, by norm_num⟩, ⟨16411, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨16633, by decide, by decide, by norm_num⟩, ⟨16649, by decide, by decide, by norm_num⟩⟩

private theorem interval_130 (n : ℕ) (hlo : 130 ≤ n)
    (hhi : n ≤ 137) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨16889, by decide, by decide, by norm_num⟩, ⟨16901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨17159, by decide, by decide, by norm_num⟩, ⟨17167, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨17419, by decide, by decide, by norm_num⟩, ⟨17431, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨17683, by decide, by decide, by norm_num⟩, ⟨17707, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨17939, by decide, by decide, by norm_num⟩, ⟨17957, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨18223, by decide, by decide, by norm_num⟩, ⟨18229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨18493, by decide, by decide, by norm_num⟩, ⟨18503, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨18757, by decide, by decide, by norm_num⟩, ⟨18773, by decide, by decide, by norm_num⟩⟩

private theorem interval_138 (n : ℕ) (hlo : 138 ≤ n)
    (hhi : n ≤ 145) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨19037, by decide, by decide, by norm_num⟩, ⟨19051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨19319, by decide, by decide, by norm_num⟩, ⟨19333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨19597, by decide, by decide, by norm_num⟩, ⟨19603, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨19867, by decide, by decide, by norm_num⟩, ⟨19889, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨20161, by decide, by decide, by norm_num⟩, ⟨20173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨20443, by decide, by decide, by norm_num⟩, ⟨20477, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨20731, by decide, by decide, by norm_num⟩, ⟨20743, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨21023, by decide, by decide, by norm_num⟩, ⟨21031, by decide, by decide, by norm_num⟩⟩

private theorem interval_146 (n : ℕ) (hlo : 146 ≤ n)
    (hhi : n ≤ 153) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨21313, by decide, by decide, by norm_num⟩, ⟨21317, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨21601, by decide, by decide, by norm_num⟩, ⟨21611, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨21893, by decide, by decide, by norm_num⟩, ⟨21911, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨22193, by decide, by decide, by norm_num⟩, ⟨22229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨22483, by decide, by decide, by norm_num⟩, ⟨22501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨22787, by decide, by decide, by norm_num⟩, ⟨22807, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨23099, by decide, by decide, by norm_num⟩, ⟨23117, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨23399, by decide, by decide, by norm_num⟩, ⟨23417, by decide, by decide, by norm_num⟩⟩

private theorem interval_154 (n : ℕ) (hlo : 154 ≤ n)
    (hhi : n ≤ 161) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨23689, by decide, by decide, by norm_num⟩, ⟨23719, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨24023, by decide, by decide, by norm_num⟩, ⟨24029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨24329, by decide, by decide, by norm_num⟩, ⟨24337, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨24631, by decide, by decide, by norm_num⟩, ⟨24659, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨24953, by decide, by decide, by norm_num⟩, ⟨24967, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨25261, by decide, by decide, by norm_num⟩, ⟨25301, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨25589, by decide, by decide, by norm_num⟩, ⟨25601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨25919, by decide, by decide, by norm_num⟩, ⟨25931, by decide, by decide, by norm_num⟩⟩

private theorem interval_162 (n : ℕ) (hlo : 162 ≤ n)
    (hhi : n ≤ 169) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨26237, by decide, by decide, by norm_num⟩, ⟨26249, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨26561, by decide, by decide, by norm_num⟩, ⟨26573, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨26893, by decide, by decide, by norm_num⟩, ⟨26903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨27211, by decide, by decide, by norm_num⟩, ⟨27239, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨27551, by decide, by decide, by norm_num⟩, ⟨27581, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨27883, by decide, by decide, by norm_num⟩, ⟨27893, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨28219, by decide, by decide, by norm_num⟩, ⟨28229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨28559, by decide, by decide, by norm_num⟩, ⟨28571, by decide, by decide, by norm_num⟩⟩

private theorem interval_170 (n : ℕ) (hlo : 170 ≤ n)
    (hhi : n ≤ 177) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨28879, by decide, by decide, by norm_num⟩, ⟨28901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨29231, by decide, by decide, by norm_num⟩, ⟨29243, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨29581, by decide, by decide, by norm_num⟩, ⟨29587, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨29927, by decide, by decide, by norm_num⟩, ⟨29947, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨30271, by decide, by decide, by norm_num⟩, ⟨30293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨30593, by decide, by decide, by norm_num⟩, ⟨30631, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨30971, by decide, by decide, by norm_num⟩, ⟨30977, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨31327, by decide, by decide, by norm_num⟩, ⟨31333, by decide, by decide, by norm_num⟩⟩

private theorem interval_178 (n : ℕ) (hlo : 178 ≤ n)
    (hhi : n ≤ 185) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨31667, by decide, by decide, by norm_num⟩, ⟨31687, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨32029, by decide, by decide, by norm_num⟩, ⟨32051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨32381, by decide, by decide, by norm_num⟩, ⟨32401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨32749, by decide, by decide, by norm_num⟩, ⟨32771, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨33119, by decide, by decide, by norm_num⟩, ⟨33149, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨33487, by decide, by decide, by norm_num⟩, ⟨33493, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨33851, by decide, by decide, by norm_num⟩, ⟨33857, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨34217, by decide, by decide, by norm_num⟩, ⟨34231, by decide, by decide, by norm_num⟩⟩

private theorem interval_186 (n : ℕ) (hlo : 186 ≤ n)
    (hhi : n ≤ 193) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨34591, by decide, by decide, by norm_num⟩, ⟨34603, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨34963, by decide, by decide, by norm_num⟩, ⟨34981, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨35339, by decide, by decide, by norm_num⟩, ⟨35353, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨35677, by decide, by decide, by norm_num⟩, ⟨35729, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨36097, by decide, by decide, by norm_num⟩, ⟨36107, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨36479, by decide, by decide, by norm_num⟩, ⟨36493, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨36857, by decide, by decide, by norm_num⟩, ⟨36871, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨37243, by decide, by decide, by norm_num⟩, ⟨37253, by decide, by decide, by norm_num⟩⟩

private theorem interval_194 (n : ℕ) (hlo : 194 ≤ n)
    (hhi : n ≤ 201) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨37633, by decide, by decide, by norm_num⟩, ⟨37643, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨38011, by decide, by decide, by norm_num⟩, ⟨38039, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨38393, by decide, by decide, by norm_num⟩, ⟨38431, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨38803, by decide, by decide, by norm_num⟩, ⟨38821, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨39199, by decide, by decide, by norm_num⟩, ⟨39209, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨39581, by decide, by decide, by norm_num⟩, ⟨39607, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨39989, by decide, by decide, by norm_num⟩, ⟨40009, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨40387, by decide, by decide, by norm_num⟩, ⟨40423, by decide, by decide, by norm_num⟩⟩

private theorem interval_202 (n : ℕ) (hlo : 202 ≤ n)
    (hhi : n ≤ 209) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨40801, by decide, by decide, by norm_num⟩, ⟨40813, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨41203, by decide, by decide, by norm_num⟩, ⟨41213, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨41611, by decide, by decide, by norm_num⟩, ⟨41617, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨42023, by decide, by decide, by norm_num⟩, ⟨42043, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨42433, by decide, by decide, by norm_num⟩, ⟨42437, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨42841, by decide, by decide, by norm_num⟩, ⟨42853, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨43261, by decide, by decide, by norm_num⟩, ⟨43271, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨43669, by decide, by decide, by norm_num⟩, ⟨43691, by decide, by decide, by norm_num⟩⟩

private theorem interval_210 (n : ℕ) (hlo : 210 ≤ n)
    (hhi : n ≤ 217) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨44089, by decide, by decide, by norm_num⟩, ⟨44101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨44519, by decide, by decide, by norm_num⟩, ⟨44531, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨44939, by decide, by decide, by norm_num⟩, ⟨44953, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨45361, by decide, by decide, by norm_num⟩, ⟨45377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨45779, by decide, by decide, by norm_num⟩, ⟨45817, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨46219, by decide, by decide, by norm_num⟩, ⟨46229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨46649, by decide, by decide, by norm_num⟩, ⟨46663, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨47087, by decide, by decide, by norm_num⟩, ⟨47093, by decide, by decide, by norm_num⟩⟩

private theorem interval_218 (n : ℕ) (hlo : 218 ≤ n)
    (hhi : n ≤ 225) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨47521, by decide, by decide, by norm_num⟩, ⟨47527, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨47951, by decide, by decide, by norm_num⟩, ⟨47963, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨48397, by decide, by decide, by norm_num⟩, ⟨48407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨48823, by decide, by decide, by norm_num⟩, ⟨48847, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨49279, by decide, by decide, by norm_num⟩, ⟨49297, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨49727, by decide, by decide, by norm_num⟩, ⟨49739, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨50159, by decide, by decide, by norm_num⟩, ⟨50177, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨50599, by decide, by decide, by norm_num⟩, ⟨50627, by decide, by decide, by norm_num⟩⟩

private theorem interval_226 (n : ℕ) (hlo : 226 ≤ n)
    (hhi : n ≤ 233) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨51071, by decide, by decide, by norm_num⟩, ⟨51109, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨51521, by decide, by decide, by norm_num⟩, ⟨51539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨51977, by decide, by decide, by norm_num⟩, ⟨51991, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨52433, by decide, by decide, by norm_num⟩, ⟨52453, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨52889, by decide, by decide, by norm_num⟩, ⟨52901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨53359, by decide, by decide, by norm_num⟩, ⟨53377, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨53819, by decide, by decide, by norm_num⟩, ⟨53831, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨54287, by decide, by decide, by norm_num⟩, ⟨54293, by decide, by decide, by norm_num⟩⟩

private theorem interval_234 (n : ℕ) (hlo : 234 ≤ n)
    (hhi : n ≤ 241) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨54751, by decide, by decide, by norm_num⟩, ⟨54767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨55219, by decide, by decide, by norm_num⟩, ⟨55229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨55691, by decide, by decide, by norm_num⟩, ⟨55697, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨56167, by decide, by decide, by norm_num⟩, ⟨56171, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨56633, by decide, by decide, by norm_num⟩, ⟨56659, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨57119, by decide, by decide, by norm_num⟩, ⟨57131, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨57593, by decide, by decide, by norm_num⟩, ⟨57601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨58073, by decide, by decide, by norm_num⟩, ⟨58099, by decide, by decide, by norm_num⟩⟩

private theorem interval_242 (n : ℕ) (hlo : 242 ≤ n)
    (hhi : n ≤ 249) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨58549, by decide, by decide, by norm_num⟩, ⟨58567, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨59029, by decide, by decide, by norm_num⟩, ⟨59051, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨59513, by decide, by decide, by norm_num⟩, ⟨59539, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨60017, by decide, by decide, by norm_num⟩, ⟨60029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨60509, by decide, by decide, by norm_num⟩, ⟨60521, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨61007, by decide, by decide, by norm_num⟩, ⟨61027, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨61493, by decide, by decide, by norm_num⟩, ⟨61507, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨61991, by decide, by decide, by norm_num⟩, ⟨62003, by decide, by decide, by norm_num⟩⟩

private theorem interval_250 (n : ℕ) (hlo : 250 ≤ n)
    (hhi : n ≤ 257) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨62497, by decide, by decide, by norm_num⟩, ⟨62501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨62989, by decide, by decide, by norm_num⟩, ⟨63029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨63499, by decide, by decide, by norm_num⟩, ⟨63521, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨64007, by decide, by decide, by norm_num⟩, ⟨64013, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨64513, by decide, by decide, by norm_num⟩, ⟨64553, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨65011, by decide, by decide, by norm_num⟩, ⟨65027, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨65521, by decide, by decide, by norm_num⟩, ⟨65537, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨66047, by decide, by decide, by norm_num⟩, ⟨66067, by decide, by decide, by norm_num⟩⟩

private theorem interval_258 (n : ℕ) (hlo : 258 ≤ n)
    (hhi : n ≤ 265) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨66553, by decide, by decide, by norm_num⟩, ⟨66569, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨67079, by decide, by decide, by norm_num⟩, ⟨67103, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨67589, by decide, by decide, by norm_num⟩, ⟨67601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨68113, by decide, by decide, by norm_num⟩, ⟨68141, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨68639, by decide, by decide, by norm_num⟩, ⟨68659, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨69163, by decide, by decide, by norm_num⟩, ⟨69191, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨69691, by decide, by decide, by norm_num⟩, ⟨69697, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨70223, by decide, by decide, by norm_num⟩, ⟨70229, by decide, by decide, by norm_num⟩⟩

private theorem interval_266 (n : ℕ) (hlo : 266 ≤ n)
    (hhi : n ≤ 273) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨70753, by decide, by decide, by norm_num⟩, ⟨70769, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨71287, by decide, by decide, by norm_num⟩, ⟨71293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨71821, by decide, by decide, by norm_num⟩, ⟨71837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨72353, by decide, by decide, by norm_num⟩, ⟨72367, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨72893, by decide, by decide, by norm_num⟩, ⟨72901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨73433, by decide, by decide, by norm_num⟩, ⟨73453, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨73973, by decide, by decide, by norm_num⟩, ⟨73999, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨74527, by decide, by decide, by norm_num⟩, ⟨74531, by decide, by decide, by norm_num⟩⟩

private theorem interval_274 (n : ℕ) (hlo : 274 ≤ n)
    (hhi : n ≤ 281) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨75041, by decide, by decide, by norm_num⟩, ⟨75079, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨75619, by decide, by decide, by norm_num⟩, ⟨75629, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨76163, by decide, by decide, by norm_num⟩, ⟨76207, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨76717, by decide, by decide, by norm_num⟩, ⟨76733, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨77279, by decide, by decide, by norm_num⟩, ⟨77291, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨77839, by decide, by decide, by norm_num⟩, ⟨77849, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨78367, by decide, by decide, by norm_num⟩, ⟨78401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨78941, by decide, by decide, by norm_num⟩, ⟨78977, by decide, by decide, by norm_num⟩⟩

private theorem interval_282 (n : ℕ) (hlo : 282 ≤ n)
    (hhi : n ≤ 289) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨79493, by decide, by decide, by norm_num⟩, ⟨79531, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨80077, by decide, by decide, by norm_num⟩, ⟨80107, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨80651, by decide, by decide, by norm_num⟩, ⟨80657, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨81223, by decide, by decide, by norm_num⟩, ⟨81233, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨81773, by decide, by decide, by norm_num⟩, ⟨81799, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨82361, by decide, by decide, by norm_num⟩, ⟨82373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨82939, by decide, by decide, by norm_num⟩, ⟨82963, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨83497, by decide, by decide, by norm_num⟩, ⟨83537, by decide, by decide, by norm_num⟩⟩

private theorem interval_290 (n : ℕ) (hlo : 290 ≤ n)
    (hhi : n ≤ 297) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨84089, by decide, by decide, by norm_num⟩, ⟨84121, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨84673, by decide, by decide, by norm_num⟩, ⟨84691, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨85259, by decide, by decide, by norm_num⟩, ⟨85297, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨85847, by decide, by decide, by norm_num⟩, ⟨85853, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨86423, by decide, by decide, by norm_num⟩, ⟨86441, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨87013, by decide, by decide, by norm_num⟩, ⟨87037, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨87613, by decide, by decide, by norm_num⟩, ⟨87623, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨88177, by decide, by decide, by norm_num⟩, ⟨88211, by decide, by decide, by norm_num⟩⟩

private theorem interval_298 (n : ℕ) (hlo : 298 ≤ n)
    (hhi : n ≤ 305) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨88801, by decide, by decide, by norm_num⟩, ⟨88807, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨89399, by decide, by decide, by norm_num⟩, ⟨89413, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨89989, by decide, by decide, by norm_num⟩, ⟨90001, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨90599, by decide, by decide, by norm_num⟩, ⟨90617, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨91199, by decide, by decide, by norm_num⟩, ⟨91229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨91807, by decide, by decide, by norm_num⟩, ⟨91811, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨92413, by decide, by decide, by norm_num⟩, ⟨92419, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨93001, by decide, by decide, by norm_num⟩, ⟨93047, by decide, by decide, by norm_num⟩⟩

private theorem interval_306 (n : ℕ) (hlo : 306 ≤ n)
    (hhi : n ≤ 313) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨93629, by decide, by decide, by norm_num⟩, ⟨93637, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨94229, by decide, by decide, by norm_num⟩, ⟨94253, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨94849, by decide, by decide, by norm_num⟩, ⟨94873, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨95479, by decide, by decide, by norm_num⟩, ⟨95483, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨96097, by decide, by decide, by norm_num⟩, ⟨96137, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨96703, by decide, by decide, by norm_num⟩, ⟨96731, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨97327, by decide, by decide, by norm_num⟩, ⟨97367, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨97967, by decide, by decide, by norm_num⟩, ⟨97973, by decide, by decide, by norm_num⟩⟩

private theorem interval_314 (n : ℕ) (hlo : 314 ≤ n)
    (hhi : n ≤ 321) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨98573, by decide, by decide, by norm_num⟩, ⟨98597, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨99223, by decide, by decide, by norm_num⟩, ⟨99233, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨99839, by decide, by decide, by norm_num⟩, ⟨99859, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨100483, by decide, by decide, by norm_num⟩, ⟨100493, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨101119, by decide, by decide, by norm_num⟩, ⟨101141, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨101749, by decide, by decide, by norm_num⟩, ⟨101771, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨102397, by decide, by decide, by norm_num⟩, ⟨102407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨103007, by decide, by decide, by norm_num⟩, ⟨103043, by decide, by decide, by norm_num⟩⟩

private theorem interval_322 (n : ℕ) (hlo : 322 ≤ n)
    (hhi : n ≤ 329) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨103681, by decide, by decide, by norm_num⟩, ⟨103687, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨104327, by decide, by decide, by norm_num⟩, ⟨104347, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨104971, by decide, by decide, by norm_num⟩, ⟨104987, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨105619, by decide, by decide, by norm_num⟩, ⟨105649, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨106273, by decide, by decide, by norm_num⟩, ⟨106277, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨106921, by decide, by decide, by norm_num⟩, ⟨106937, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨107581, by decide, by decide, by norm_num⟩, ⟨107599, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨108233, by decide, by decide, by norm_num⟩, ⟨108247, by decide, by decide, by norm_num⟩⟩

private theorem interval_330 (n : ℕ) (hlo : 330 ≤ n)
    (hhi : n ≤ 337) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨108893, by decide, by decide, by norm_num⟩, ⟨108907, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨109547, by decide, by decide, by norm_num⟩, ⟨109567, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨110221, by decide, by decide, by norm_num⟩, ⟨110233, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨110881, by decide, by decide, by norm_num⟩, ⟨110899, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨111539, by decide, by decide, by norm_num⟩, ⟨111577, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨112223, by decide, by decide, by norm_num⟩, ⟨112237, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨112877, by decide, by decide, by norm_num⟩, ⟨112901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨113567, by decide, by decide, by norm_num⟩, ⟨113591, by decide, by decide, by norm_num⟩⟩

private theorem interval_338 (n : ℕ) (hlo : 338 ≤ n)
    (hhi : n ≤ 345) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨114229, by decide, by decide, by norm_num⟩, ⟨114259, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨114913, by decide, by decide, by norm_num⟩, ⟨114941, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨115597, by decide, by decide, by norm_num⟩, ⟨115601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨116279, by decide, by decide, by norm_num⟩, ⟨116293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨116959, by decide, by decide, by norm_num⟩, ⟨116969, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨117643, by decide, by decide, by norm_num⟩, ⟨117659, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨118297, by decide, by decide, by norm_num⟩, ⟨118343, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨118973, by decide, by decide, by norm_num⟩, ⟨119027, by decide, by decide, by norm_num⟩⟩

private theorem interval_346 (n : ℕ) (hlo : 346 ≤ n)
    (hhi : n ≤ 353) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨119701, by decide, by decide, by norm_num⟩, ⟨119723, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨120401, by decide, by decide, by norm_num⟩, ⟨120413, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨121081, by decide, by decide, by norm_num⟩, ⟨121123, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨121789, by decide, by decide, by norm_num⟩, ⟨121843, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨122497, by decide, by decide, by norm_num⟩, ⟨122501, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨123191, by decide, by decide, by norm_num⟩, ⟨123203, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨123887, by decide, by decide, by norm_num⟩, ⟨123911, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨124601, by decide, by decide, by norm_num⟩, ⟨124633, by decide, by decide, by norm_num⟩⟩

private theorem interval_354 (n : ℕ) (hlo : 354 ≤ n)
    (hhi : n ≤ 361) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨125311, by decide, by decide, by norm_num⟩, ⟨125329, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨126023, by decide, by decide, by norm_num⟩, ⟨126031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨126733, by decide, by decide, by norm_num⟩, ⟨126739, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨127447, by decide, by decide, by norm_num⟩, ⟨127453, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨128159, by decide, by decide, by norm_num⟩, ⟨128173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨128879, by decide, by decide, by norm_num⟩, ⟨128903, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨129593, by decide, by decide, by norm_num⟩, ⟨129607, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨130307, by decide, by decide, by norm_num⟩, ⟨130337, by decide, by decide, by norm_num⟩⟩

private theorem interval_362 (n : ℕ) (hlo : 362 ≤ n)
    (hhi : n ≤ 369) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨131041, by decide, by decide, by norm_num⟩, ⟨131059, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨131759, by decide, by decide, by norm_num⟩, ⟨131771, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨132491, by decide, by decide, by norm_num⟩, ⟨132499, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨133213, by decide, by decide, by norm_num⟩, ⟨133241, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨133949, by decide, by decide, by norm_num⟩, ⟨133963, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨134683, by decide, by decide, by norm_num⟩, ⟨134699, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨135409, by decide, by decide, by norm_num⟩, ⟨135427, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨136139, by decide, by decide, by norm_num⟩, ⟨136163, by decide, by decide, by norm_num⟩⟩

private theorem interval_370 (n : ℕ) (hlo : 370 ≤ n)
    (hhi : n ≤ 377) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨136897, by decide, by decide, by norm_num⟩, ⟨136943, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨137639, by decide, by decide, by norm_num⟩, ⟨137653, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨138373, by decide, by decide, by norm_num⟩, ⟨138389, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨139123, by decide, by decide, by norm_num⟩, ⟨139133, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨139871, by decide, by decide, by norm_num⟩, ⟨139883, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨140617, by decide, by decide, by norm_num⟩, ⟨140627, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨141371, by decide, by decide, by norm_num⟩, ⟨141397, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨142123, by decide, by decide, by norm_num⟩, ⟨142151, by decide, by decide, by norm_num⟩⟩

private theorem interval_378 (n : ℕ) (hlo : 378 ≤ n)
    (hhi : n ≤ 385) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨142873, by decide, by decide, by norm_num⟩, ⟨142897, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨143629, by decide, by decide, by norm_num⟩, ⟨143651, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨144383, by decide, by decide, by norm_num⟩, ⟨144407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨145139, by decide, by decide, by norm_num⟩, ⟨145177, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨145903, by decide, by decide, by norm_num⟩, ⟨145931, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨146683, by decide, by decide, by norm_num⟩, ⟨146701, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨147451, by decide, by decide, by norm_num⟩, ⟨147457, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨148207, by decide, by decide, by norm_num⟩, ⟨148229, by decide, by decide, by norm_num⟩⟩

private theorem interval_386 (n : ℕ) (hlo : 386 ≤ n)
    (hhi : n ≤ 393) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨148991, by decide, by decide, by norm_num⟩, ⟨148997, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨149767, by decide, by decide, by norm_num⟩, ⟨149771, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨150533, by decide, by decide, by norm_num⟩, ⟨150551, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨151303, by decide, by decide, by norm_num⟩, ⟨151337, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨152093, by decide, by decide, by norm_num⟩, ⟨152111, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨152879, by decide, by decide, by norm_num⟩, ⟨152897, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨153649, by decide, by decide, by norm_num⟩, ⟨153689, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨154439, by decide, by decide, by norm_num⟩, ⟨154459, by decide, by decide, by norm_num⟩⟩

private theorem interval_394 (n : ℕ) (hlo : 394 ≤ n)
    (hhi : n ≤ 401) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨155231, by decide, by decide, by norm_num⟩, ⟨155251, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨156019, by decide, by decide, by norm_num⟩, ⟨156041, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨156799, by decide, by decide, by norm_num⟩, ⟨156817, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨157579, by decide, by decide, by norm_num⟩, ⟨157627, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨158393, by decide, by decide, by norm_num⟩, ⟨158407, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨159199, by decide, by decide, by norm_num⟩, ⟨159209, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨159979, by decide, by decide, by norm_num⟩, ⟨160001, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨160789, by decide, by decide, by norm_num⟩, ⟨160807, by decide, by decide, by norm_num⟩⟩

private theorem interval_402 (n : ℕ) (hlo : 402 ≤ n)
    (hhi : n ≤ 409) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨161599, by decide, by decide, by norm_num⟩, ⟨161611, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨162391, by decide, by decide, by norm_num⟩, ⟨162413, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨163211, by decide, by decide, by norm_num⟩, ⟨163223, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨164023, by decide, by decide, by norm_num⟩, ⟨164039, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨164831, by decide, by decide, by norm_num⟩, ⟨164837, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨165617, by decide, by decide, by norm_num⟩, ⟨165653, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨166457, by decide, by decide, by norm_num⟩, ⟨166471, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨167269, by decide, by decide, by norm_num⟩, ⟨167309, by decide, by decide, by norm_num⟩⟩

private theorem interval_410 (n : ℕ) (hlo : 410 ≤ n)
    (hhi : n ≤ 417) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨168089, by decide, by decide, by norm_num⟩, ⟨168109, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨168913, by decide, by decide, by norm_num⟩, ⟨168937, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨169733, by decide, by decide, by norm_num⟩, ⟨169751, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨170557, by decide, by decide, by norm_num⟩, ⟨170579, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨171383, by decide, by decide, by norm_num⟩, ⟨171401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨172223, by decide, by decide, by norm_num⟩, ⟨172243, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨173053, by decide, by decide, by norm_num⟩, ⟨173059, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨173867, by decide, by decide, by norm_num⟩, ⟨173891, by decide, by decide, by norm_num⟩⟩

private theorem interval_418 (n : ℕ) (hlo : 418 ≤ n)
    (hhi : n ≤ 425) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨174721, by decide, by decide, by norm_num⟩, ⟨174737, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨175543, by decide, by decide, by norm_num⟩, ⟨175573, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨176389, by decide, by decide, by norm_num⟩, ⟨176401, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨177239, by decide, by decide, by norm_num⟩, ⟨177257, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨178069, by decide, by decide, by norm_num⟩, ⟨178091, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨178921, by decide, by decide, by norm_num⟩, ⟨178931, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨179749, by decide, by decide, by norm_num⟩, ⟨179779, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨180623, by decide, by decide, by norm_num⟩, ⟨180629, by decide, by decide, by norm_num⟩⟩

private theorem interval_426 (n : ℕ) (hlo : 426 ≤ n)
    (hhi : n ≤ 433) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨181459, by decide, by decide, by norm_num⟩, ⟨181499, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨182309, by decide, by decide, by norm_num⟩, ⟨182333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨183167, by decide, by decide, by norm_num⟩, ⟨183191, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨184039, by decide, by decide, by norm_num⟩, ⟨184043, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨184879, by decide, by decide, by norm_num⟩, ⟨184901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨185753, by decide, by decide, by norm_num⟩, ⟨185767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨186619, by decide, by decide, by norm_num⟩, ⟨186629, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨187477, by decide, by decide, by norm_num⟩, ⟨187507, by decide, by decide, by norm_num⟩⟩

private theorem interval_434 (n : ℕ) (hlo : 434 ≤ n)
    (hhi : n ≤ 441) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨188351, by decide, by decide, by norm_num⟩, ⟨188359, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨189223, by decide, by decide, by norm_num⟩, ⟨189229, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨190093, by decide, by decide, by norm_num⟩, ⟨190097, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨190921, by decide, by decide, by norm_num⟩, ⟨190979, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨191837, by decide, by decide, by norm_num⟩, ⟨191861, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨192697, by decide, by decide, by norm_num⟩, ⟨192737, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨193597, by decide, by decide, by norm_num⟩, ⟨193601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨194479, by decide, by decide, by norm_num⟩, ⟨194483, by decide, by decide, by norm_num⟩⟩

private theorem interval_442 (n : ℕ) (hlo : 442 ≤ n)
    (hhi : n ≤ 449) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨195359, by decide, by decide, by norm_num⟩, ⟨195389, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨196247, by decide, by decide, by norm_num⟩, ⟨196271, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨197123, by decide, by decide, by norm_num⟩, ⟨197137, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨198017, by decide, by decide, by norm_num⟩, ⟨198031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨198901, by decide, by decide, by norm_num⟩, ⟨198929, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨199807, by decide, by decide, by norm_num⟩, ⟨199811, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨200699, by decide, by decide, by norm_num⟩, ⟨200713, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨201599, by decide, by decide, by norm_num⟩, ⟨201611, by decide, by decide, by norm_num⟩⟩

private theorem interval_450 (n : ℕ) (hlo : 450 ≤ n)
    (hhi : n ≤ 457) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨202493, by decide, by decide, by norm_num⟩, ⟨202519, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨203393, by decide, by decide, by norm_num⟩, ⟨203417, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨204301, by decide, by decide, by norm_num⟩, ⟨204311, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨205201, by decide, by decide, by norm_num⟩, ⟨205211, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨206083, by decide, by decide, by norm_num⟩, ⟨206123, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨207017, by decide, by decide, by norm_num⟩, ⟨207029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨207931, by decide, by decide, by norm_num⟩, ⟨207941, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨208843, by decide, by decide, by norm_num⟩, ⟨208877, by decide, by decide, by norm_num⟩⟩

private theorem interval_458 (n : ℕ) (hlo : 458 ≤ n)
    (hhi : n ≤ 465) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨209743, by decide, by decide, by norm_num⟩, ⟨209767, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨210671, by decide, by decide, by norm_num⟩, ⟨210709, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨211597, by decide, by decide, by norm_num⟩, ⟨211619, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨212507, by decide, by decide, by norm_num⟩, ⟨212557, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨213407, by decide, by decide, by norm_num⟩, ⟨213449, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨214363, by decide, by decide, by norm_num⟩, ⟨214373, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨215279, by decide, by decide, by norm_num⟩, ⟨215297, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨216217, by decide, by decide, by norm_num⟩, ⟨216233, by decide, by decide, by norm_num⟩⟩

private theorem interval_466 (n : ℕ) (hlo : 466 ≤ n)
    (hhi : n ≤ 473) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨217121, by decide, by decide, by norm_num⟩, ⟨217157, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨218087, by decide, by decide, by norm_num⟩, ⟨218107, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨219019, by decide, by decide, by norm_num⟩, ⟨219031, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨219959, by decide, by decide, by norm_num⟩, ⟨219971, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨220897, by decide, by decide, by norm_num⟩, ⟨220901, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨221831, by decide, by decide, by norm_num⟩, ⟨221849, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨222779, by decide, by decide, by norm_num⟩, ⟨222787, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨223711, by decide, by decide, by norm_num⟩, ⟨223747, by decide, by decide, by norm_num⟩⟩

private theorem interval_474 (n : ℕ) (hlo : 474 ≤ n)
    (hhi : n ≤ 481) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨224669, by decide, by decide, by norm_num⟩, ⟨224677, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨225619, by decide, by decide, by norm_num⟩, ⟨225629, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨226571, by decide, by decide, by norm_num⟩, ⟨226601, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨227519, by decide, by decide, by norm_num⟩, ⟨227531, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨228479, by decide, by decide, by norm_num⟩, ⟨228509, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨229433, by decide, by decide, by norm_num⟩, ⟨229459, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨230393, by decide, by decide, by norm_num⟩, ⟨230431, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨231359, by decide, by decide, by norm_num⟩, ⟨231367, by decide, by decide, by norm_num⟩⟩

private theorem interval_482 (n : ℕ) (hlo : 482 ≤ n)
    (hhi : n ≤ 489) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨232307, by decide, by decide, by norm_num⟩, ⟨232333, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨233279, by decide, by decide, by norm_num⟩, ⟨233293, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨234239, by decide, by decide, by norm_num⟩, ⟨234259, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨235211, by decide, by decide, by norm_num⟩, ⟨235231, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨236167, by decide, by decide, by norm_num⟩, ⟨236207, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨237163, by decide, by decide, by norm_num⟩, ⟨237173, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨238141, by decide, by decide, by norm_num⟩, ⟨238151, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨239119, by decide, by decide, by norm_num⟩, ⟨239137, by decide, by decide, by norm_num⟩⟩

private theorem interval_490 (n : ℕ) (hlo : 490 ≤ n)
    (hhi : n ≤ 497) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨240089, by decide, by decide, by norm_num⟩, ⟨240101, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨241079, by decide, by decide, by norm_num⟩, ⟨241093, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨242059, by decide, by decide, by norm_num⟩, ⟨242069, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨243031, by decide, by decide, by norm_num⟩, ⟨243073, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨244033, by decide, by decide, by norm_num⟩, ⟨244043, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨245023, by decide, by decide, by norm_num⟩, ⟨245029, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨246011, by decide, by decide, by norm_num⟩, ⟨246017, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨247007, by decide, by decide, by norm_num⟩, ⟨247031, by decide, by decide, by norm_num⟩⟩

private theorem interval_498 (n : ℕ) (hlo : 498 ≤ n)
    (hhi : n ≤ 500) : Specs.HasOppermannPrimes n := by
  interval_cases n
  · exact ⟨⟨247999, by decide, by decide, by norm_num⟩, ⟨248021, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨248987, by decide, by decide, by norm_num⟩, ⟨249017, by decide, by decide, by norm_num⟩⟩
  · exact ⟨⟨249989, by decide, by decide, by norm_num⟩, ⟨250007, by decide, by decide, by norm_num⟩⟩

theorem oppermann_prefix_shard1_ok : Specs.OppermannPrefixShard1Spec := by
  intro n hlo hhi
  by_cases h : n ≤ 257
  · by_cases h : n ≤ 129
    · by_cases h : n ≤ 65
      · by_cases h : n ≤ 33
        · by_cases h : n ≤ 17
          · by_cases h : n ≤ 9
            · exact interval_2 n (by omega) (by omega)
            · exact interval_10 n (by omega) (by omega)
          · by_cases h : n ≤ 25
            · exact interval_18 n (by omega) (by omega)
            · exact interval_26 n (by omega) (by omega)
        · by_cases h : n ≤ 49
          · by_cases h : n ≤ 41
            · exact interval_34 n (by omega) (by omega)
            · exact interval_42 n (by omega) (by omega)
          · by_cases h : n ≤ 57
            · exact interval_50 n (by omega) (by omega)
            · exact interval_58 n (by omega) (by omega)
      · by_cases h : n ≤ 97
        · by_cases h : n ≤ 81
          · by_cases h : n ≤ 73
            · exact interval_66 n (by omega) (by omega)
            · exact interval_74 n (by omega) (by omega)
          · by_cases h : n ≤ 89
            · exact interval_82 n (by omega) (by omega)
            · exact interval_90 n (by omega) (by omega)
        · by_cases h : n ≤ 113
          · by_cases h : n ≤ 105
            · exact interval_98 n (by omega) (by omega)
            · exact interval_106 n (by omega) (by omega)
          · by_cases h : n ≤ 121
            · exact interval_114 n (by omega) (by omega)
            · exact interval_122 n (by omega) (by omega)
    · by_cases h : n ≤ 193
      · by_cases h : n ≤ 161
        · by_cases h : n ≤ 145
          · by_cases h : n ≤ 137
            · exact interval_130 n (by omega) (by omega)
            · exact interval_138 n (by omega) (by omega)
          · by_cases h : n ≤ 153
            · exact interval_146 n (by omega) (by omega)
            · exact interval_154 n (by omega) (by omega)
        · by_cases h : n ≤ 177
          · by_cases h : n ≤ 169
            · exact interval_162 n (by omega) (by omega)
            · exact interval_170 n (by omega) (by omega)
          · by_cases h : n ≤ 185
            · exact interval_178 n (by omega) (by omega)
            · exact interval_186 n (by omega) (by omega)
      · by_cases h : n ≤ 225
        · by_cases h : n ≤ 209
          · by_cases h : n ≤ 201
            · exact interval_194 n (by omega) (by omega)
            · exact interval_202 n (by omega) (by omega)
          · by_cases h : n ≤ 217
            · exact interval_210 n (by omega) (by omega)
            · exact interval_218 n (by omega) (by omega)
        · by_cases h : n ≤ 241
          · by_cases h : n ≤ 233
            · exact interval_226 n (by omega) (by omega)
            · exact interval_234 n (by omega) (by omega)
          · by_cases h : n ≤ 249
            · exact interval_242 n (by omega) (by omega)
            · exact interval_250 n (by omega) (by omega)
  · by_cases h : n ≤ 385
    · by_cases h : n ≤ 321
      · by_cases h : n ≤ 289
        · by_cases h : n ≤ 273
          · by_cases h : n ≤ 265
            · exact interval_258 n (by omega) (by omega)
            · exact interval_266 n (by omega) (by omega)
          · by_cases h : n ≤ 281
            · exact interval_274 n (by omega) (by omega)
            · exact interval_282 n (by omega) (by omega)
        · by_cases h : n ≤ 305
          · by_cases h : n ≤ 297
            · exact interval_290 n (by omega) (by omega)
            · exact interval_298 n (by omega) (by omega)
          · by_cases h : n ≤ 313
            · exact interval_306 n (by omega) (by omega)
            · exact interval_314 n (by omega) (by omega)
      · by_cases h : n ≤ 353
        · by_cases h : n ≤ 337
          · by_cases h : n ≤ 329
            · exact interval_322 n (by omega) (by omega)
            · exact interval_330 n (by omega) (by omega)
          · by_cases h : n ≤ 345
            · exact interval_338 n (by omega) (by omega)
            · exact interval_346 n (by omega) (by omega)
        · by_cases h : n ≤ 369
          · by_cases h : n ≤ 361
            · exact interval_354 n (by omega) (by omega)
            · exact interval_362 n (by omega) (by omega)
          · by_cases h : n ≤ 377
            · exact interval_370 n (by omega) (by omega)
            · exact interval_378 n (by omega) (by omega)
    · by_cases h : n ≤ 449
      · by_cases h : n ≤ 417
        · by_cases h : n ≤ 401
          · by_cases h : n ≤ 393
            · exact interval_386 n (by omega) (by omega)
            · exact interval_394 n (by omega) (by omega)
          · by_cases h : n ≤ 409
            · exact interval_402 n (by omega) (by omega)
            · exact interval_410 n (by omega) (by omega)
        · by_cases h : n ≤ 433
          · by_cases h : n ≤ 425
            · exact interval_418 n (by omega) (by omega)
            · exact interval_426 n (by omega) (by omega)
          · by_cases h : n ≤ 441
            · exact interval_434 n (by omega) (by omega)
            · exact interval_442 n (by omega) (by omega)
      · by_cases h : n ≤ 481
        · by_cases h : n ≤ 465
          · by_cases h : n ≤ 457
            · exact interval_450 n (by omega) (by omega)
            · exact interval_458 n (by omega) (by omega)
          · by_cases h : n ≤ 473
            · exact interval_466 n (by omega) (by omega)
            · exact interval_474 n (by omega) (by omega)
        · by_cases h : n ≤ 497
          · by_cases h : n ≤ 489
            · exact interval_482 n (by omega) (by omega)
            · exact interval_490 n (by omega) (by omega)
          · exact interval_498 n (by omega) (by omega)

end LegendreOppermannDag.OppermannPrefixShard1
