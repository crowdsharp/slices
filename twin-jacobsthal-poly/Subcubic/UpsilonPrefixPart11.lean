import Subcubic.UpsilonPrefixPart09

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_11 :
    upsilonUpperBlock 100000000 1824 32 = 1797661839 ∧
    upsilonUpperBlock 100000000 1856 32 = 1784150942 ∧
    upsilonUpperBlock 100000000 1888 32 = 1798420107 ∧
    upsilonUpperBlock 100000000 1920 32 = 1988335210 ∧
    upsilonUpperBlock 100000000 1952 32 = 2021776648 ∧
    upsilonUpperBlock 100000000 1984 32 = 2136319071 ∧
    upsilonUpperBlock 100000000 2016 32 = 1866796115 ∧
    upsilonUpperBlock 100000000 2048 32 = 1922591777 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1825 : upsilonUpperTerm 100000000 1825 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1826 : upsilonUpperTerm 100000000 1826 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1827 : upsilonUpperTerm 100000000 1827 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1828 : upsilonUpperTerm 100000000 1828 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1829 : upsilonUpperTerm 100000000 1829 = 110344828 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1830 : upsilonUpperTerm 100000000 1830 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1831 : upsilonUpperTerm 100000000 1831 = 100109290 := by
      rw [upsilonUpperTerm_of_factors _ _ [1831] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1832 : upsilonUpperTerm 100000000 1832 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1833 : upsilonUpperTerm 100000000 1833 = 243478261 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1834 : upsilonUpperTerm 100000000 1834 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1835 : upsilonUpperTerm 100000000 1835 = 150819673 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1836 : upsilonUpperTerm 100000000 1836 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1837 : upsilonUpperTerm 100000000 1837 = 121445784 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1838 : upsilonUpperTerm 100000000 1838 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1839 : upsilonUpperTerm 100000000 1839 = 200653595 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1840 : upsilonUpperTerm 100000000 1840 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1841 : upsilonUpperTerm 100000000 1841 = 134351146 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1842 : upsilonUpperTerm 100000000 1842 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1843 : upsilonUpperTerm 100000000 1843 = 113425926 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1844 : upsilonUpperTerm 100000000 1844 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1845 : upsilonUpperTerm 100000000 1845 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1846 : upsilonUpperTerm 100000000 1846 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1847 : upsilonUpperTerm 100000000 1847 = 100108343 := by
      rw [upsilonUpperTerm_of_factors _ _ [1847] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1848 : upsilonUpperTerm 100000000 1848 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1849 : upsilonUpperTerm 100000000 1849 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1850 : upsilonUpperTerm 100000000 1850 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1851 : upsilonUpperTerm 100000000 1851 = 200649351 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1852 : upsilonUpperTerm 100000000 1852 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1853 : upsilonUpperTerm 100000000 1853 = 114583334 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1854 : upsilonUpperTerm 100000000 1854 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1855 : upsilonUpperTerm 100000000 1855 = 207692308 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1856 : upsilonUpperTerm 100000000 1856 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1824 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1824 1 = 0 := upsilonUpperBlock_step b0 h1825
    have b2 : upsilonUpperBlock 100000000 1824 2 = 0 := upsilonUpperBlock_step b1 h1826
    have b3 : upsilonUpperBlock 100000000 1824 3 = 0 := upsilonUpperBlock_step b2 h1827
    have b4 : upsilonUpperBlock 100000000 1824 4 = 0 := upsilonUpperBlock_step b3 h1828
    have b5 : upsilonUpperBlock 100000000 1824 5 = 110344828 := upsilonUpperBlock_step b4 h1829
    have b6 : upsilonUpperBlock 100000000 1824 6 = 110344828 := upsilonUpperBlock_step b5 h1830
    have b7 : upsilonUpperBlock 100000000 1824 7 = 210454118 := upsilonUpperBlock_step b6 h1831
    have b8 : upsilonUpperBlock 100000000 1824 8 = 210454118 := upsilonUpperBlock_step b7 h1832
    have b9 : upsilonUpperBlock 100000000 1824 9 = 453932379 := upsilonUpperBlock_step b8 h1833
    have b10 : upsilonUpperBlock 100000000 1824 10 = 453932379 := upsilonUpperBlock_step b9 h1834
    have b11 : upsilonUpperBlock 100000000 1824 11 = 604752052 := upsilonUpperBlock_step b10 h1835
    have b12 : upsilonUpperBlock 100000000 1824 12 = 604752052 := upsilonUpperBlock_step b11 h1836
    have b13 : upsilonUpperBlock 100000000 1824 13 = 726197836 := upsilonUpperBlock_step b12 h1837
    have b14 : upsilonUpperBlock 100000000 1824 14 = 726197836 := upsilonUpperBlock_step b13 h1838
    have b15 : upsilonUpperBlock 100000000 1824 15 = 926851431 := upsilonUpperBlock_step b14 h1839
    have b16 : upsilonUpperBlock 100000000 1824 16 = 926851431 := upsilonUpperBlock_step b15 h1840
    have b17 : upsilonUpperBlock 100000000 1824 17 = 1061202577 := upsilonUpperBlock_step b16 h1841
    have b18 : upsilonUpperBlock 100000000 1824 18 = 1061202577 := upsilonUpperBlock_step b17 h1842
    have b19 : upsilonUpperBlock 100000000 1824 19 = 1174628503 := upsilonUpperBlock_step b18 h1843
    have b20 : upsilonUpperBlock 100000000 1824 20 = 1174628503 := upsilonUpperBlock_step b19 h1844
    have b21 : upsilonUpperBlock 100000000 1824 21 = 1174628503 := upsilonUpperBlock_step b20 h1845
    have b22 : upsilonUpperBlock 100000000 1824 22 = 1174628503 := upsilonUpperBlock_step b21 h1846
    have b23 : upsilonUpperBlock 100000000 1824 23 = 1274736846 := upsilonUpperBlock_step b22 h1847
    have b24 : upsilonUpperBlock 100000000 1824 24 = 1274736846 := upsilonUpperBlock_step b23 h1848
    have b25 : upsilonUpperBlock 100000000 1824 25 = 1274736846 := upsilonUpperBlock_step b24 h1849
    have b26 : upsilonUpperBlock 100000000 1824 26 = 1274736846 := upsilonUpperBlock_step b25 h1850
    have b27 : upsilonUpperBlock 100000000 1824 27 = 1475386197 := upsilonUpperBlock_step b26 h1851
    have b28 : upsilonUpperBlock 100000000 1824 28 = 1475386197 := upsilonUpperBlock_step b27 h1852
    have b29 : upsilonUpperBlock 100000000 1824 29 = 1589969531 := upsilonUpperBlock_step b28 h1853
    have b30 : upsilonUpperBlock 100000000 1824 30 = 1589969531 := upsilonUpperBlock_step b29 h1854
    have b31 : upsilonUpperBlock 100000000 1824 31 = 1797661839 := upsilonUpperBlock_step b30 h1855
    have b32 : upsilonUpperBlock 100000000 1824 32 = 1797661839 := upsilonUpperBlock_step b31 h1856
    exact b32
  ·
    have h1857 : upsilonUpperTerm 100000000 1857 = 200647250 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1858 : upsilonUpperTerm 100000000 1858 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1859 : upsilonUpperTerm 100000000 1859 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1860 : upsilonUpperTerm 100000000 1860 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1861 : upsilonUpperTerm 100000000 1861 = 100107527 := by
      rw [upsilonUpperTerm_of_factors _ _ [1861] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1862 : upsilonUpperTerm 100000000 1862 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1863 : upsilonUpperTerm 100000000 1863 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1864 : upsilonUpperTerm 100000000 1864 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1865 : upsilonUpperTerm 100000000 1865 = 150806452 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1866 : upsilonUpperTerm 100000000 1866 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1867 : upsilonUpperTerm 100000000 1867 = 100107182 := by
      rw [upsilonUpperTerm_of_factors _ _ [1867] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1868 : upsilonUpperTerm 100000000 1868 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1869 : upsilonUpperTerm 100000000 1869 = 272727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1870 : upsilonUpperTerm 100000000 1870 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1871 : upsilonUpperTerm 100000000 1871 = 100106952 := by
      rw [upsilonUpperTerm_of_factors _ _ [1871] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1872 : upsilonUpperTerm 100000000 1872 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1873 : upsilonUpperTerm 100000000 1873 = 100106838 := by
      rw [upsilonUpperTerm_of_factors _ _ [1873] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1874 : upsilonUpperTerm 100000000 1874 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1875 : upsilonUpperTerm 100000000 1875 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1876 : upsilonUpperTerm 100000000 1876 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1877 : upsilonUpperTerm 100000000 1877 = 100106610 := by
      rw [upsilonUpperTerm_of_factors _ _ [1877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1878 : upsilonUpperTerm 100000000 1878 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1879 : upsilonUpperTerm 100000000 1879 = 100106497 := by
      rw [upsilonUpperTerm_of_factors _ _ [1879] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1880 : upsilonUpperTerm 100000000 1880 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1881 : upsilonUpperTerm 100000000 1881 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1882 : upsilonUpperTerm 100000000 1882 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1883 : upsilonUpperTerm 100000000 1883 = 134328359 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1884 : upsilonUpperTerm 100000000 1884 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1885 : upsilonUpperTerm 100000000 1885 = 187500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1886 : upsilonUpperTerm 100000000 1886 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1887 : upsilonUpperTerm 100000000 1887 = 237500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1888 : upsilonUpperTerm 100000000 1888 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1856 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1856 1 = 200647250 := upsilonUpperBlock_step b0 h1857
    have b2 : upsilonUpperBlock 100000000 1856 2 = 200647250 := upsilonUpperBlock_step b1 h1858
    have b3 : upsilonUpperBlock 100000000 1856 3 = 200647250 := upsilonUpperBlock_step b2 h1859
    have b4 : upsilonUpperBlock 100000000 1856 4 = 200647250 := upsilonUpperBlock_step b3 h1860
    have b5 : upsilonUpperBlock 100000000 1856 5 = 300754777 := upsilonUpperBlock_step b4 h1861
    have b6 : upsilonUpperBlock 100000000 1856 6 = 300754777 := upsilonUpperBlock_step b5 h1862
    have b7 : upsilonUpperBlock 100000000 1856 7 = 300754777 := upsilonUpperBlock_step b6 h1863
    have b8 : upsilonUpperBlock 100000000 1856 8 = 300754777 := upsilonUpperBlock_step b7 h1864
    have b9 : upsilonUpperBlock 100000000 1856 9 = 451561229 := upsilonUpperBlock_step b8 h1865
    have b10 : upsilonUpperBlock 100000000 1856 10 = 451561229 := upsilonUpperBlock_step b9 h1866
    have b11 : upsilonUpperBlock 100000000 1856 11 = 551668411 := upsilonUpperBlock_step b10 h1867
    have b12 : upsilonUpperBlock 100000000 1856 12 = 551668411 := upsilonUpperBlock_step b11 h1868
    have b13 : upsilonUpperBlock 100000000 1856 13 = 824395684 := upsilonUpperBlock_step b12 h1869
    have b14 : upsilonUpperBlock 100000000 1856 14 = 824395684 := upsilonUpperBlock_step b13 h1870
    have b15 : upsilonUpperBlock 100000000 1856 15 = 924502636 := upsilonUpperBlock_step b14 h1871
    have b16 : upsilonUpperBlock 100000000 1856 16 = 924502636 := upsilonUpperBlock_step b15 h1872
    have b17 : upsilonUpperBlock 100000000 1856 17 = 1024609474 := upsilonUpperBlock_step b16 h1873
    have b18 : upsilonUpperBlock 100000000 1856 18 = 1024609474 := upsilonUpperBlock_step b17 h1874
    have b19 : upsilonUpperBlock 100000000 1856 19 = 1024609474 := upsilonUpperBlock_step b18 h1875
    have b20 : upsilonUpperBlock 100000000 1856 20 = 1024609474 := upsilonUpperBlock_step b19 h1876
    have b21 : upsilonUpperBlock 100000000 1856 21 = 1124716084 := upsilonUpperBlock_step b20 h1877
    have b22 : upsilonUpperBlock 100000000 1856 22 = 1124716084 := upsilonUpperBlock_step b21 h1878
    have b23 : upsilonUpperBlock 100000000 1856 23 = 1224822581 := upsilonUpperBlock_step b22 h1879
    have b24 : upsilonUpperBlock 100000000 1856 24 = 1224822581 := upsilonUpperBlock_step b23 h1880
    have b25 : upsilonUpperBlock 100000000 1856 25 = 1224822581 := upsilonUpperBlock_step b24 h1881
    have b26 : upsilonUpperBlock 100000000 1856 26 = 1224822581 := upsilonUpperBlock_step b25 h1882
    have b27 : upsilonUpperBlock 100000000 1856 27 = 1359150940 := upsilonUpperBlock_step b26 h1883
    have b28 : upsilonUpperBlock 100000000 1856 28 = 1359150940 := upsilonUpperBlock_step b27 h1884
    have b29 : upsilonUpperBlock 100000000 1856 29 = 1546650941 := upsilonUpperBlock_step b28 h1885
    have b30 : upsilonUpperBlock 100000000 1856 30 = 1546650941 := upsilonUpperBlock_step b29 h1886
    have b31 : upsilonUpperBlock 100000000 1856 31 = 1784150942 := upsilonUpperBlock_step b30 h1887
    have b32 : upsilonUpperBlock 100000000 1856 32 = 1784150942 := upsilonUpperBlock_step b31 h1888
    exact b32
  ·
    have h1889 : upsilonUpperTerm 100000000 1889 = 100105933 := by
      rw [upsilonUpperTerm_of_factors _ _ [1889] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1890 : upsilonUpperTerm 100000000 1890 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1891 : upsilonUpperTerm 100000000 1891 = 110222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1892 : upsilonUpperTerm 100000000 1892 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1893 : upsilonUpperTerm 100000000 1893 = 200634921 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1894 : upsilonUpperTerm 100000000 1894 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1895 : upsilonUpperTerm 100000000 1895 = 150793651 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1896 : upsilonUpperTerm 100000000 1896 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1897 : upsilonUpperTerm 100000000 1897 = 134320988 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1898 : upsilonUpperTerm 100000000 1898 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1899 : upsilonUpperTerm 100000000 1899 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1900 : upsilonUpperTerm 100000000 1900 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1901 : upsilonUpperTerm 100000000 1901 = 100105264 := by
      rw [upsilonUpperTerm_of_factors _ _ [1901] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1902 : upsilonUpperTerm 100000000 1902 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1903 : upsilonUpperTerm 100000000 1903 = 121395349 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1904 : upsilonUpperTerm 100000000 1904 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1905 : upsilonUpperTerm 100000000 1905 = 304761905 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1906 : upsilonUpperTerm 100000000 1906 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1907 : upsilonUpperTerm 100000000 1907 = 100104932 := by
      rw [upsilonUpperTerm_of_factors _ _ [1907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1908 : upsilonUpperTerm 100000000 1908 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1909 : upsilonUpperTerm 100000000 1909 = 111751663 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1910 : upsilonUpperTerm 100000000 1910 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1911 : upsilonUpperTerm 100000000 1911 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1912 : upsilonUpperTerm 100000000 1912 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1913 : upsilonUpperTerm 100000000 1913 = 100104603 := by
      rw [upsilonUpperTerm_of_factors _ _ [1913] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1914 : upsilonUpperTerm 100000000 1914 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1915 : upsilonUpperTerm 100000000 1915 = 150785341 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1916 : upsilonUpperTerm 100000000 1916 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1917 : upsilonUpperTerm 100000000 1917 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1918 : upsilonUpperTerm 100000000 1918 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1919 : upsilonUpperTerm 100000000 1919 = 113333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1920 : upsilonUpperTerm 100000000 1920 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1888 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1888 1 = 100105933 := upsilonUpperBlock_step b0 h1889
    have b2 : upsilonUpperBlock 100000000 1888 2 = 100105933 := upsilonUpperBlock_step b1 h1890
    have b3 : upsilonUpperBlock 100000000 1888 3 = 210328156 := upsilonUpperBlock_step b2 h1891
    have b4 : upsilonUpperBlock 100000000 1888 4 = 210328156 := upsilonUpperBlock_step b3 h1892
    have b5 : upsilonUpperBlock 100000000 1888 5 = 410963077 := upsilonUpperBlock_step b4 h1893
    have b6 : upsilonUpperBlock 100000000 1888 6 = 410963077 := upsilonUpperBlock_step b5 h1894
    have b7 : upsilonUpperBlock 100000000 1888 7 = 561756728 := upsilonUpperBlock_step b6 h1895
    have b8 : upsilonUpperBlock 100000000 1888 8 = 561756728 := upsilonUpperBlock_step b7 h1896
    have b9 : upsilonUpperBlock 100000000 1888 9 = 696077716 := upsilonUpperBlock_step b8 h1897
    have b10 : upsilonUpperBlock 100000000 1888 10 = 696077716 := upsilonUpperBlock_step b9 h1898
    have b11 : upsilonUpperBlock 100000000 1888 11 = 696077716 := upsilonUpperBlock_step b10 h1899
    have b12 : upsilonUpperBlock 100000000 1888 12 = 696077716 := upsilonUpperBlock_step b11 h1900
    have b13 : upsilonUpperBlock 100000000 1888 13 = 796182980 := upsilonUpperBlock_step b12 h1901
    have b14 : upsilonUpperBlock 100000000 1888 14 = 796182980 := upsilonUpperBlock_step b13 h1902
    have b15 : upsilonUpperBlock 100000000 1888 15 = 917578329 := upsilonUpperBlock_step b14 h1903
    have b16 : upsilonUpperBlock 100000000 1888 16 = 917578329 := upsilonUpperBlock_step b15 h1904
    have b17 : upsilonUpperBlock 100000000 1888 17 = 1222340234 := upsilonUpperBlock_step b16 h1905
    have b18 : upsilonUpperBlock 100000000 1888 18 = 1222340234 := upsilonUpperBlock_step b17 h1906
    have b19 : upsilonUpperBlock 100000000 1888 19 = 1322445166 := upsilonUpperBlock_step b18 h1907
    have b20 : upsilonUpperBlock 100000000 1888 20 = 1322445166 := upsilonUpperBlock_step b19 h1908
    have b21 : upsilonUpperBlock 100000000 1888 21 = 1434196829 := upsilonUpperBlock_step b20 h1909
    have b22 : upsilonUpperBlock 100000000 1888 22 = 1434196829 := upsilonUpperBlock_step b21 h1910
    have b23 : upsilonUpperBlock 100000000 1888 23 = 1434196829 := upsilonUpperBlock_step b22 h1911
    have b24 : upsilonUpperBlock 100000000 1888 24 = 1434196829 := upsilonUpperBlock_step b23 h1912
    have b25 : upsilonUpperBlock 100000000 1888 25 = 1534301432 := upsilonUpperBlock_step b24 h1913
    have b26 : upsilonUpperBlock 100000000 1888 26 = 1534301432 := upsilonUpperBlock_step b25 h1914
    have b27 : upsilonUpperBlock 100000000 1888 27 = 1685086773 := upsilonUpperBlock_step b26 h1915
    have b28 : upsilonUpperBlock 100000000 1888 28 = 1685086773 := upsilonUpperBlock_step b27 h1916
    have b29 : upsilonUpperBlock 100000000 1888 29 = 1685086773 := upsilonUpperBlock_step b28 h1917
    have b30 : upsilonUpperBlock 100000000 1888 30 = 1685086773 := upsilonUpperBlock_step b29 h1918
    have b31 : upsilonUpperBlock 100000000 1888 31 = 1798420107 := upsilonUpperBlock_step b30 h1919
    have b32 : upsilonUpperBlock 100000000 1888 32 = 1798420107 := upsilonUpperBlock_step b31 h1920
    exact b32
  ·
    have h1921 : upsilonUpperTerm 100000000 1921 = 114508929 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1922 : upsilonUpperTerm 100000000 1922 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1923 : upsilonUpperTerm 100000000 1923 = 200625001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1924 : upsilonUpperTerm 100000000 1924 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1925 : upsilonUpperTerm 100000000 1925 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1926 : upsilonUpperTerm 100000000 1926 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1927 : upsilonUpperTerm 100000000 1927 = 109565218 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1928 : upsilonUpperTerm 100000000 1928 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1929 : upsilonUpperTerm 100000000 1929 = 200623053 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1930 : upsilonUpperTerm 100000000 1930 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1931 : upsilonUpperTerm 100000000 1931 = 100103627 := by
      rw [upsilonUpperTerm_of_factors _ _ [1931] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1932 : upsilonUpperTerm 100000000 1932 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1933 : upsilonUpperTerm 100000000 1933 = 100103520 := by
      rw [upsilonUpperTerm_of_factors _ _ [1933] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1934 : upsilonUpperTerm 100000000 1934 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1935 : upsilonUpperTerm 100000000 1935 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1936 : upsilonUpperTerm 100000000 1936 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1937 : upsilonUpperTerm 100000000 1937 = 118243244 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1938 : upsilonUpperTerm 100000000 1938 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1939 : upsilonUpperTerm 100000000 1939 = 134299517 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1940 : upsilonUpperTerm 100000000 1940 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1941 : upsilonUpperTerm 100000000 1941 = 200619196 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1942 : upsilonUpperTerm 100000000 1942 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1943 : upsilonUpperTerm 100000000 1943 = 110389611 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1944 : upsilonUpperTerm 100000000 1944 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1945 : upsilonUpperTerm 100000000 1945 = 150773196 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1946 : upsilonUpperTerm 100000000 1946 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1947 : upsilonUpperTerm 100000000 1947 = 248275863 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1948 : upsilonUpperTerm 100000000 1948 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1949 : upsilonUpperTerm 100000000 1949 = 100102670 := by
      rw [upsilonUpperTerm_of_factors _ _ [1949] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1950 : upsilonUpperTerm 100000000 1950 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1951 : upsilonUpperTerm 100000000 1951 = 100102565 := by
      rw [upsilonUpperTerm_of_factors _ _ [1951] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1952 : upsilonUpperTerm 100000000 1952 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1920 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1920 1 = 114508929 := upsilonUpperBlock_step b0 h1921
    have b2 : upsilonUpperBlock 100000000 1920 2 = 114508929 := upsilonUpperBlock_step b1 h1922
    have b3 : upsilonUpperBlock 100000000 1920 3 = 315133930 := upsilonUpperBlock_step b2 h1923
    have b4 : upsilonUpperBlock 100000000 1920 4 = 315133930 := upsilonUpperBlock_step b3 h1924
    have b5 : upsilonUpperBlock 100000000 1920 5 = 315133930 := upsilonUpperBlock_step b4 h1925
    have b6 : upsilonUpperBlock 100000000 1920 6 = 315133930 := upsilonUpperBlock_step b5 h1926
    have b7 : upsilonUpperBlock 100000000 1920 7 = 424699148 := upsilonUpperBlock_step b6 h1927
    have b8 : upsilonUpperBlock 100000000 1920 8 = 424699148 := upsilonUpperBlock_step b7 h1928
    have b9 : upsilonUpperBlock 100000000 1920 9 = 625322201 := upsilonUpperBlock_step b8 h1929
    have b10 : upsilonUpperBlock 100000000 1920 10 = 625322201 := upsilonUpperBlock_step b9 h1930
    have b11 : upsilonUpperBlock 100000000 1920 11 = 725425828 := upsilonUpperBlock_step b10 h1931
    have b12 : upsilonUpperBlock 100000000 1920 12 = 725425828 := upsilonUpperBlock_step b11 h1932
    have b13 : upsilonUpperBlock 100000000 1920 13 = 825529348 := upsilonUpperBlock_step b12 h1933
    have b14 : upsilonUpperBlock 100000000 1920 14 = 825529348 := upsilonUpperBlock_step b13 h1934
    have b15 : upsilonUpperBlock 100000000 1920 15 = 825529348 := upsilonUpperBlock_step b14 h1935
    have b16 : upsilonUpperBlock 100000000 1920 16 = 825529348 := upsilonUpperBlock_step b15 h1936
    have b17 : upsilonUpperBlock 100000000 1920 17 = 943772592 := upsilonUpperBlock_step b16 h1937
    have b18 : upsilonUpperBlock 100000000 1920 18 = 943772592 := upsilonUpperBlock_step b17 h1938
    have b19 : upsilonUpperBlock 100000000 1920 19 = 1078072109 := upsilonUpperBlock_step b18 h1939
    have b20 : upsilonUpperBlock 100000000 1920 20 = 1078072109 := upsilonUpperBlock_step b19 h1940
    have b21 : upsilonUpperBlock 100000000 1920 21 = 1278691305 := upsilonUpperBlock_step b20 h1941
    have b22 : upsilonUpperBlock 100000000 1920 22 = 1278691305 := upsilonUpperBlock_step b21 h1942
    have b23 : upsilonUpperBlock 100000000 1920 23 = 1389080916 := upsilonUpperBlock_step b22 h1943
    have b24 : upsilonUpperBlock 100000000 1920 24 = 1389080916 := upsilonUpperBlock_step b23 h1944
    have b25 : upsilonUpperBlock 100000000 1920 25 = 1539854112 := upsilonUpperBlock_step b24 h1945
    have b26 : upsilonUpperBlock 100000000 1920 26 = 1539854112 := upsilonUpperBlock_step b25 h1946
    have b27 : upsilonUpperBlock 100000000 1920 27 = 1788129975 := upsilonUpperBlock_step b26 h1947
    have b28 : upsilonUpperBlock 100000000 1920 28 = 1788129975 := upsilonUpperBlock_step b27 h1948
    have b29 : upsilonUpperBlock 100000000 1920 29 = 1888232645 := upsilonUpperBlock_step b28 h1949
    have b30 : upsilonUpperBlock 100000000 1920 30 = 1888232645 := upsilonUpperBlock_step b29 h1950
    have b31 : upsilonUpperBlock 100000000 1920 31 = 1988335210 := upsilonUpperBlock_step b30 h1951
    have b32 : upsilonUpperBlock 100000000 1920 32 = 1988335210 := upsilonUpperBlock_step b31 h1952
    exact b32
  ·
    have h1953 : upsilonUpperTerm 100000000 1953 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1954 : upsilonUpperTerm 100000000 1954 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1955 : upsilonUpperTerm 100000000 1955 = 184090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1956 : upsilonUpperTerm 100000000 1956 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1957 : upsilonUpperTerm 100000000 1957 = 113289761 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1958 : upsilonUpperTerm 100000000 1958 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1959 : upsilonUpperTerm 100000000 1959 = 200613497 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1960 : upsilonUpperTerm 100000000 1960 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1961 : upsilonUpperTerm 100000000 1961 = 109615385 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1962 : upsilonUpperTerm 100000000 1962 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1963 : upsilonUpperTerm 100000000 1963 = 118222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1964 : upsilonUpperTerm 100000000 1964 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1965 : upsilonUpperTerm 100000000 1965 = 304615385 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1966 : upsilonUpperTerm 100000000 1966 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1967 : upsilonUpperTerm 100000000 1967 = 134285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1968 : upsilonUpperTerm 100000000 1968 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1969 : upsilonUpperTerm 100000000 1969 = 121348315 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1970 : upsilonUpperTerm 100000000 1970 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1971 : upsilonUpperTerm 100000000 1971 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1972 : upsilonUpperTerm 100000000 1972 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1973 : upsilonUpperTerm 100000000 1973 = 100101420 := by
      rw [upsilonUpperTerm_of_factors _ _ [1973] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1974 : upsilonUpperTerm 100000000 1974 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1975 : upsilonUpperTerm 100000000 1975 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1976 : upsilonUpperTerm 100000000 1976 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1977 : upsilonUpperTerm 100000000 1977 = 200607903 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1978 : upsilonUpperTerm 100000000 1978 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1979 : upsilonUpperTerm 100000000 1979 = 100101113 := by
      rw [upsilonUpperTerm_of_factors _ _ [1979] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1980 : upsilonUpperTerm 100000000 1980 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1981 : upsilonUpperTerm 100000000 1981 = 134278960 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1982 : upsilonUpperTerm 100000000 1982 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1983 : upsilonUpperTerm 100000000 1983 = 200606061 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1984 : upsilonUpperTerm 100000000 1984 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1952 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1952 1 = 0 := upsilonUpperBlock_step b0 h1953
    have b2 : upsilonUpperBlock 100000000 1952 2 = 0 := upsilonUpperBlock_step b1 h1954
    have b3 : upsilonUpperBlock 100000000 1952 3 = 184090910 := upsilonUpperBlock_step b2 h1955
    have b4 : upsilonUpperBlock 100000000 1952 4 = 184090910 := upsilonUpperBlock_step b3 h1956
    have b5 : upsilonUpperBlock 100000000 1952 5 = 297380671 := upsilonUpperBlock_step b4 h1957
    have b6 : upsilonUpperBlock 100000000 1952 6 = 297380671 := upsilonUpperBlock_step b5 h1958
    have b7 : upsilonUpperBlock 100000000 1952 7 = 497994168 := upsilonUpperBlock_step b6 h1959
    have b8 : upsilonUpperBlock 100000000 1952 8 = 497994168 := upsilonUpperBlock_step b7 h1960
    have b9 : upsilonUpperBlock 100000000 1952 9 = 607609553 := upsilonUpperBlock_step b8 h1961
    have b10 : upsilonUpperBlock 100000000 1952 10 = 607609553 := upsilonUpperBlock_step b9 h1962
    have b11 : upsilonUpperBlock 100000000 1952 11 = 725831776 := upsilonUpperBlock_step b10 h1963
    have b12 : upsilonUpperBlock 100000000 1952 12 = 725831776 := upsilonUpperBlock_step b11 h1964
    have b13 : upsilonUpperBlock 100000000 1952 13 = 1030447161 := upsilonUpperBlock_step b12 h1965
    have b14 : upsilonUpperBlock 100000000 1952 14 = 1030447161 := upsilonUpperBlock_step b13 h1966
    have b15 : upsilonUpperBlock 100000000 1952 15 = 1164732876 := upsilonUpperBlock_step b14 h1967
    have b16 : upsilonUpperBlock 100000000 1952 16 = 1164732876 := upsilonUpperBlock_step b15 h1968
    have b17 : upsilonUpperBlock 100000000 1952 17 = 1286081191 := upsilonUpperBlock_step b16 h1969
    have b18 : upsilonUpperBlock 100000000 1952 18 = 1286081191 := upsilonUpperBlock_step b17 h1970
    have b19 : upsilonUpperBlock 100000000 1952 19 = 1286081191 := upsilonUpperBlock_step b18 h1971
    have b20 : upsilonUpperBlock 100000000 1952 20 = 1286081191 := upsilonUpperBlock_step b19 h1972
    have b21 : upsilonUpperBlock 100000000 1952 21 = 1386182611 := upsilonUpperBlock_step b20 h1973
    have b22 : upsilonUpperBlock 100000000 1952 22 = 1386182611 := upsilonUpperBlock_step b21 h1974
    have b23 : upsilonUpperBlock 100000000 1952 23 = 1386182611 := upsilonUpperBlock_step b22 h1975
    have b24 : upsilonUpperBlock 100000000 1952 24 = 1386182611 := upsilonUpperBlock_step b23 h1976
    have b25 : upsilonUpperBlock 100000000 1952 25 = 1586790514 := upsilonUpperBlock_step b24 h1977
    have b26 : upsilonUpperBlock 100000000 1952 26 = 1586790514 := upsilonUpperBlock_step b25 h1978
    have b27 : upsilonUpperBlock 100000000 1952 27 = 1686891627 := upsilonUpperBlock_step b26 h1979
    have b28 : upsilonUpperBlock 100000000 1952 28 = 1686891627 := upsilonUpperBlock_step b27 h1980
    have b29 : upsilonUpperBlock 100000000 1952 29 = 1821170587 := upsilonUpperBlock_step b28 h1981
    have b30 : upsilonUpperBlock 100000000 1952 30 = 1821170587 := upsilonUpperBlock_step b29 h1982
    have b31 : upsilonUpperBlock 100000000 1952 31 = 2021776648 := upsilonUpperBlock_step b30 h1983
    have b32 : upsilonUpperBlock 100000000 1952 32 = 2021776648 := upsilonUpperBlock_step b31 h1984
    exact b32
  ·
    have h1985 : upsilonUpperTerm 100000000 1985 = 150757576 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1986 : upsilonUpperTerm 100000000 1986 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1987 : upsilonUpperTerm 100000000 1987 = 100100705 := by
      rw [upsilonUpperTerm_of_factors _ _ [1987] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1988 : upsilonUpperTerm 100000000 1988 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1989 : upsilonUpperTerm 100000000 1989 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1990 : upsilonUpperTerm 100000000 1990 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1991 : upsilonUpperTerm 100000000 1991 = 121333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1992 : upsilonUpperTerm 100000000 1992 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1993 : upsilonUpperTerm 100000000 1993 = 100100402 := by
      rw [upsilonUpperTerm_of_factors _ _ [1993] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1994 : upsilonUpperTerm 100000000 1994 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1995 : upsilonUpperTerm 100000000 1995 = 444444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1996 : upsilonUpperTerm 100000000 1996 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1997 : upsilonUpperTerm 100000000 1997 = 100100201 := by
      rw [upsilonUpperTerm_of_factors _ _ [1997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1998 : upsilonUpperTerm 100000000 1998 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1999 : upsilonUpperTerm 100000000 1999 = 100100101 := by
      rw [upsilonUpperTerm_of_factors _ _ [1999] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2000 : upsilonUpperTerm 100000000 2000 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2001 : upsilonUpperTerm 100000000 2001 = 233766234 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2002 : upsilonUpperTerm 100000000 2002 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2003 : upsilonUpperTerm 100000000 2003 = 100099901 := by
      rw [upsilonUpperTerm_of_factors _ _ [2003] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2004 : upsilonUpperTerm 100000000 2004 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2005 : upsilonUpperTerm 100000000 2005 = 150750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2006 : upsilonUpperTerm 100000000 2006 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2007 : upsilonUpperTerm 100000000 2007 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2008 : upsilonUpperTerm 100000000 2008 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2009 : upsilonUpperTerm 100000000 2009 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2010 : upsilonUpperTerm 100000000 2010 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2011 : upsilonUpperTerm 100000000 2011 = 100099503 := by
      rw [upsilonUpperTerm_of_factors _ _ [2011] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2012 : upsilonUpperTerm 100000000 2012 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2013 : upsilonUpperTerm 100000000 2013 = 248000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2014 : upsilonUpperTerm 100000000 2014 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2015 : upsilonUpperTerm 100000000 2015 = 186666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2016 : upsilonUpperTerm 100000000 2016 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1984 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1984 1 = 150757576 := upsilonUpperBlock_step b0 h1985
    have b2 : upsilonUpperBlock 100000000 1984 2 = 150757576 := upsilonUpperBlock_step b1 h1986
    have b3 : upsilonUpperBlock 100000000 1984 3 = 250858281 := upsilonUpperBlock_step b2 h1987
    have b4 : upsilonUpperBlock 100000000 1984 4 = 250858281 := upsilonUpperBlock_step b3 h1988
    have b5 : upsilonUpperBlock 100000000 1984 5 = 250858281 := upsilonUpperBlock_step b4 h1989
    have b6 : upsilonUpperBlock 100000000 1984 6 = 250858281 := upsilonUpperBlock_step b5 h1990
    have b7 : upsilonUpperBlock 100000000 1984 7 = 372191615 := upsilonUpperBlock_step b6 h1991
    have b8 : upsilonUpperBlock 100000000 1984 8 = 372191615 := upsilonUpperBlock_step b7 h1992
    have b9 : upsilonUpperBlock 100000000 1984 9 = 472292017 := upsilonUpperBlock_step b8 h1993
    have b10 : upsilonUpperBlock 100000000 1984 10 = 472292017 := upsilonUpperBlock_step b9 h1994
    have b11 : upsilonUpperBlock 100000000 1984 11 = 916736462 := upsilonUpperBlock_step b10 h1995
    have b12 : upsilonUpperBlock 100000000 1984 12 = 916736462 := upsilonUpperBlock_step b11 h1996
    have b13 : upsilonUpperBlock 100000000 1984 13 = 1016836663 := upsilonUpperBlock_step b12 h1997
    have b14 : upsilonUpperBlock 100000000 1984 14 = 1016836663 := upsilonUpperBlock_step b13 h1998
    have b15 : upsilonUpperBlock 100000000 1984 15 = 1116936764 := upsilonUpperBlock_step b14 h1999
    have b16 : upsilonUpperBlock 100000000 1984 16 = 1116936764 := upsilonUpperBlock_step b15 h2000
    have b17 : upsilonUpperBlock 100000000 1984 17 = 1350702998 := upsilonUpperBlock_step b16 h2001
    have b18 : upsilonUpperBlock 100000000 1984 18 = 1350702998 := upsilonUpperBlock_step b17 h2002
    have b19 : upsilonUpperBlock 100000000 1984 19 = 1450802899 := upsilonUpperBlock_step b18 h2003
    have b20 : upsilonUpperBlock 100000000 1984 20 = 1450802899 := upsilonUpperBlock_step b19 h2004
    have b21 : upsilonUpperBlock 100000000 1984 21 = 1601552900 := upsilonUpperBlock_step b20 h2005
    have b22 : upsilonUpperBlock 100000000 1984 22 = 1601552900 := upsilonUpperBlock_step b21 h2006
    have b23 : upsilonUpperBlock 100000000 1984 23 = 1601552900 := upsilonUpperBlock_step b22 h2007
    have b24 : upsilonUpperBlock 100000000 1984 24 = 1601552900 := upsilonUpperBlock_step b23 h2008
    have b25 : upsilonUpperBlock 100000000 1984 25 = 1601552900 := upsilonUpperBlock_step b24 h2009
    have b26 : upsilonUpperBlock 100000000 1984 26 = 1601552900 := upsilonUpperBlock_step b25 h2010
    have b27 : upsilonUpperBlock 100000000 1984 27 = 1701652403 := upsilonUpperBlock_step b26 h2011
    have b28 : upsilonUpperBlock 100000000 1984 28 = 1701652403 := upsilonUpperBlock_step b27 h2012
    have b29 : upsilonUpperBlock 100000000 1984 29 = 1949652404 := upsilonUpperBlock_step b28 h2013
    have b30 : upsilonUpperBlock 100000000 1984 30 = 1949652404 := upsilonUpperBlock_step b29 h2014
    have b31 : upsilonUpperBlock 100000000 1984 31 = 2136319071 := upsilonUpperBlock_step b30 h2015
    have b32 : upsilonUpperBlock 100000000 1984 32 = 2136319071 := upsilonUpperBlock_step b31 h2016
    exact b32
  ·
    have h2017 : upsilonUpperTerm 100000000 2017 = 100099207 := by
      rw [upsilonUpperTerm_of_factors _ _ [2017] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2018 : upsilonUpperTerm 100000000 2018 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2019 : upsilonUpperTerm 100000000 2019 = 200595239 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2020 : upsilonUpperTerm 100000000 2020 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2021 : upsilonUpperTerm 100000000 2021 = 109316771 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2022 : upsilonUpperTerm 100000000 2022 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2023 : upsilonUpperTerm 100000000 2023 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2024 : upsilonUpperTerm 100000000 2024 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2025 : upsilonUpperTerm 100000000 2025 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2026 : upsilonUpperTerm 100000000 2026 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2027 : upsilonUpperTerm 100000000 2027 = 100098717 := by
      rw [upsilonUpperTerm_of_factors _ _ [2027] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2028 : upsilonUpperTerm 100000000 2028 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2029 : upsilonUpperTerm 100000000 2029 = 100098620 := by
      rw [upsilonUpperTerm_of_factors _ _ [2029] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2030 : upsilonUpperTerm 100000000 2030 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2031 : upsilonUpperTerm 100000000 2031 = 200591716 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2032 : upsilonUpperTerm 100000000 2032 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2033 : upsilonUpperTerm 100000000 2033 = 113207548 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2034 : upsilonUpperTerm 100000000 2034 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2035 : upsilonUpperTerm 100000000 2035 = 190000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2036 : upsilonUpperTerm 100000000 2036 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2037 : upsilonUpperTerm 100000000 2037 = 272222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2038 : upsilonUpperTerm 100000000 2038 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2039 : upsilonUpperTerm 100000000 2039 = 100098136 := by
      rw [upsilonUpperTerm_of_factors _ _ [2039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2040 : upsilonUpperTerm 100000000 2040 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2041 : upsilonUpperTerm 100000000 2041 = 118162394 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2042 : upsilonUpperTerm 100000000 2042 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2043 : upsilonUpperTerm 100000000 2043 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2044 : upsilonUpperTerm 100000000 2044 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2045 : upsilonUpperTerm 100000000 2045 = 150735295 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2046 : upsilonUpperTerm 100000000 2046 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2047 : upsilonUpperTerm 100000000 2047 = 111570248 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2048 : upsilonUpperTerm 100000000 2048 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2016 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2016 1 = 100099207 := upsilonUpperBlock_step b0 h2017
    have b2 : upsilonUpperBlock 100000000 2016 2 = 100099207 := upsilonUpperBlock_step b1 h2018
    have b3 : upsilonUpperBlock 100000000 2016 3 = 300694446 := upsilonUpperBlock_step b2 h2019
    have b4 : upsilonUpperBlock 100000000 2016 4 = 300694446 := upsilonUpperBlock_step b3 h2020
    have b5 : upsilonUpperBlock 100000000 2016 5 = 410011217 := upsilonUpperBlock_step b4 h2021
    have b6 : upsilonUpperBlock 100000000 2016 6 = 410011217 := upsilonUpperBlock_step b5 h2022
    have b7 : upsilonUpperBlock 100000000 2016 7 = 410011217 := upsilonUpperBlock_step b6 h2023
    have b8 : upsilonUpperBlock 100000000 2016 8 = 410011217 := upsilonUpperBlock_step b7 h2024
    have b9 : upsilonUpperBlock 100000000 2016 9 = 410011217 := upsilonUpperBlock_step b8 h2025
    have b10 : upsilonUpperBlock 100000000 2016 10 = 410011217 := upsilonUpperBlock_step b9 h2026
    have b11 : upsilonUpperBlock 100000000 2016 11 = 510109934 := upsilonUpperBlock_step b10 h2027
    have b12 : upsilonUpperBlock 100000000 2016 12 = 510109934 := upsilonUpperBlock_step b11 h2028
    have b13 : upsilonUpperBlock 100000000 2016 13 = 610208554 := upsilonUpperBlock_step b12 h2029
    have b14 : upsilonUpperBlock 100000000 2016 14 = 610208554 := upsilonUpperBlock_step b13 h2030
    have b15 : upsilonUpperBlock 100000000 2016 15 = 810800270 := upsilonUpperBlock_step b14 h2031
    have b16 : upsilonUpperBlock 100000000 2016 16 = 810800270 := upsilonUpperBlock_step b15 h2032
    have b17 : upsilonUpperBlock 100000000 2016 17 = 924007818 := upsilonUpperBlock_step b16 h2033
    have b18 : upsilonUpperBlock 100000000 2016 18 = 924007818 := upsilonUpperBlock_step b17 h2034
    have b19 : upsilonUpperBlock 100000000 2016 19 = 1114007819 := upsilonUpperBlock_step b18 h2035
    have b20 : upsilonUpperBlock 100000000 2016 20 = 1114007819 := upsilonUpperBlock_step b19 h2036
    have b21 : upsilonUpperBlock 100000000 2016 21 = 1386230042 := upsilonUpperBlock_step b20 h2037
    have b22 : upsilonUpperBlock 100000000 2016 22 = 1386230042 := upsilonUpperBlock_step b21 h2038
    have b23 : upsilonUpperBlock 100000000 2016 23 = 1486328178 := upsilonUpperBlock_step b22 h2039
    have b24 : upsilonUpperBlock 100000000 2016 24 = 1486328178 := upsilonUpperBlock_step b23 h2040
    have b25 : upsilonUpperBlock 100000000 2016 25 = 1604490572 := upsilonUpperBlock_step b24 h2041
    have b26 : upsilonUpperBlock 100000000 2016 26 = 1604490572 := upsilonUpperBlock_step b25 h2042
    have b27 : upsilonUpperBlock 100000000 2016 27 = 1604490572 := upsilonUpperBlock_step b26 h2043
    have b28 : upsilonUpperBlock 100000000 2016 28 = 1604490572 := upsilonUpperBlock_step b27 h2044
    have b29 : upsilonUpperBlock 100000000 2016 29 = 1755225867 := upsilonUpperBlock_step b28 h2045
    have b30 : upsilonUpperBlock 100000000 2016 30 = 1755225867 := upsilonUpperBlock_step b29 h2046
    have b31 : upsilonUpperBlock 100000000 2016 31 = 1866796115 := upsilonUpperBlock_step b30 h2047
    have b32 : upsilonUpperBlock 100000000 2016 32 = 1866796115 := upsilonUpperBlock_step b31 h2048
    exact b32
  ·
    have h2049 : upsilonUpperTerm 100000000 2049 = 200586511 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2050 : upsilonUpperTerm 100000000 2050 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2051 : upsilonUpperTerm 100000000 2051 = 134246576 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2052 : upsilonUpperTerm 100000000 2052 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2053 : upsilonUpperTerm 100000000 2053 = 100097466 := by
      rw [upsilonUpperTerm_of_factors _ _ [2053] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2054 : upsilonUpperTerm 100000000 2054 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2055 : upsilonUpperTerm 100000000 2055 = 304411765 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2056 : upsilonUpperTerm 100000000 2056 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2057 : upsilonUpperTerm 100000000 2057 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2058 : upsilonUpperTerm 100000000 2058 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2059 : upsilonUpperTerm 100000000 2059 = 110204082 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2060 : upsilonUpperTerm 100000000 2060 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2061 : upsilonUpperTerm 100000000 2061 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2062 : upsilonUpperTerm 100000000 2062 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2063 : upsilonUpperTerm 100000000 2063 = 100096994 := by
      rw [upsilonUpperTerm_of_factors _ _ [2063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2064 : upsilonUpperTerm 100000000 2064 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2065 : upsilonUpperTerm 100000000 2065 = 206896552 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2066 : upsilonUpperTerm 100000000 2066 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2067 : upsilonUpperTerm 100000000 2067 = 242307693 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2068 : upsilonUpperTerm 100000000 2068 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2069 : upsilonUpperTerm 100000000 2069 = 100096712 := by
      rw [upsilonUpperTerm_of_factors _ _ [2069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2070 : upsilonUpperTerm 100000000 2070 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2071 : upsilonUpperTerm 100000000 2071 = 113168725 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2072 : upsilonUpperTerm 100000000 2072 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2073 : upsilonUpperTerm 100000000 2073 = 200579711 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2074 : upsilonUpperTerm 100000000 2074 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2075 : upsilonUpperTerm 100000000 2075 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2076 : upsilonUpperTerm 100000000 2076 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2077 : upsilonUpperTerm 100000000 2077 = 109898990 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2078 : upsilonUpperTerm 100000000 2078 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2079 : upsilonUpperTerm 100000000 2079 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2080 : upsilonUpperTerm 100000000 2080 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2048 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2048 1 = 200586511 := upsilonUpperBlock_step b0 h2049
    have b2 : upsilonUpperBlock 100000000 2048 2 = 200586511 := upsilonUpperBlock_step b1 h2050
    have b3 : upsilonUpperBlock 100000000 2048 3 = 334833087 := upsilonUpperBlock_step b2 h2051
    have b4 : upsilonUpperBlock 100000000 2048 4 = 334833087 := upsilonUpperBlock_step b3 h2052
    have b5 : upsilonUpperBlock 100000000 2048 5 = 434930553 := upsilonUpperBlock_step b4 h2053
    have b6 : upsilonUpperBlock 100000000 2048 6 = 434930553 := upsilonUpperBlock_step b5 h2054
    have b7 : upsilonUpperBlock 100000000 2048 7 = 739342318 := upsilonUpperBlock_step b6 h2055
    have b8 : upsilonUpperBlock 100000000 2048 8 = 739342318 := upsilonUpperBlock_step b7 h2056
    have b9 : upsilonUpperBlock 100000000 2048 9 = 739342318 := upsilonUpperBlock_step b8 h2057
    have b10 : upsilonUpperBlock 100000000 2048 10 = 739342318 := upsilonUpperBlock_step b9 h2058
    have b11 : upsilonUpperBlock 100000000 2048 11 = 849546400 := upsilonUpperBlock_step b10 h2059
    have b12 : upsilonUpperBlock 100000000 2048 12 = 849546400 := upsilonUpperBlock_step b11 h2060
    have b13 : upsilonUpperBlock 100000000 2048 13 = 849546400 := upsilonUpperBlock_step b12 h2061
    have b14 : upsilonUpperBlock 100000000 2048 14 = 849546400 := upsilonUpperBlock_step b13 h2062
    have b15 : upsilonUpperBlock 100000000 2048 15 = 949643394 := upsilonUpperBlock_step b14 h2063
    have b16 : upsilonUpperBlock 100000000 2048 16 = 949643394 := upsilonUpperBlock_step b15 h2064
    have b17 : upsilonUpperBlock 100000000 2048 17 = 1156539946 := upsilonUpperBlock_step b16 h2065
    have b18 : upsilonUpperBlock 100000000 2048 18 = 1156539946 := upsilonUpperBlock_step b17 h2066
    have b19 : upsilonUpperBlock 100000000 2048 19 = 1398847639 := upsilonUpperBlock_step b18 h2067
    have b20 : upsilonUpperBlock 100000000 2048 20 = 1398847639 := upsilonUpperBlock_step b19 h2068
    have b21 : upsilonUpperBlock 100000000 2048 21 = 1498944351 := upsilonUpperBlock_step b20 h2069
    have b22 : upsilonUpperBlock 100000000 2048 22 = 1498944351 := upsilonUpperBlock_step b21 h2070
    have b23 : upsilonUpperBlock 100000000 2048 23 = 1612113076 := upsilonUpperBlock_step b22 h2071
    have b24 : upsilonUpperBlock 100000000 2048 24 = 1612113076 := upsilonUpperBlock_step b23 h2072
    have b25 : upsilonUpperBlock 100000000 2048 25 = 1812692787 := upsilonUpperBlock_step b24 h2073
    have b26 : upsilonUpperBlock 100000000 2048 26 = 1812692787 := upsilonUpperBlock_step b25 h2074
    have b27 : upsilonUpperBlock 100000000 2048 27 = 1812692787 := upsilonUpperBlock_step b26 h2075
    have b28 : upsilonUpperBlock 100000000 2048 28 = 1812692787 := upsilonUpperBlock_step b27 h2076
    have b29 : upsilonUpperBlock 100000000 2048 29 = 1922591777 := upsilonUpperBlock_step b28 h2077
    have b30 : upsilonUpperBlock 100000000 2048 30 = 1922591777 := upsilonUpperBlock_step b29 h2078
    have b31 : upsilonUpperBlock 100000000 2048 31 = 1922591777 := upsilonUpperBlock_step b30 h2079
    have b32 : upsilonUpperBlock 100000000 2048 32 = 1922591777 := upsilonUpperBlock_step b31 h2080
    exact b32

end Subcubic.UpsilonFinite
