import Subcubic.SelbergPrefixPart10

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_12 :
    selbergScaledBlock 100000000 1824 32 = 807759 ∧
    selbergScaledBlock 100000000 1856 32 = 787002 ∧
    selbergScaledBlock 100000000 1888 32 = 806925 ∧
    selbergScaledBlock 100000000 1920 32 = 871185 ∧
    selbergScaledBlock 100000000 1952 32 = 835113 ∧
    selbergScaledBlock 100000000 1984 1 = 63131 ∧
    selbergScaledBlock 100000000 1985 31 = 768143 ∧
    selbergScaledBlock 100000000 2016 32 = 772467 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1825 : selbergScaledTerm 100000000 1825 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1826 : selbergScaledTerm 100000000 1826 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1827 : selbergScaledTerm 100000000 1827 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1828 : selbergScaledTerm 100000000 1828 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1829 : selbergScaledTerm 100000000 1829 = 57471 := by
      rw [selbergScaledTerm_of_factors _ _ [31,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1830 : selbergScaledTerm 100000000 1830 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1831 : selbergScaledTerm 100000000 1831 = 54644 := by
      rw [selbergScaledTerm_of_factors _ _ [1831] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1832 : selbergScaledTerm 100000000 1832 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1833 : selbergScaledTerm 100000000 1833 = 90579 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1834 : selbergScaledTerm 100000000 1834 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1835 : selbergScaledTerm 100000000 1835 = 68306 := by
      rw [selbergScaledTerm_of_factors _ _ [5,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1836 : selbergScaledTerm 100000000 1836 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1837 : selbergScaledTerm 100000000 1837 = 60240 := by
      rw [selbergScaledTerm_of_factors _ _ [11,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1838 : selbergScaledTerm 100000000 1838 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1839 : selbergScaledTerm 100000000 1839 = 81699 := by
      rw [selbergScaledTerm_of_factors _ _ [3,613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1840 : selbergScaledTerm 100000000 1840 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1841 : selbergScaledTerm 100000000 1841 = 63613 := by
      rw [selbergScaledTerm_of_factors _ _ [7,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1842 : selbergScaledTerm 100000000 1842 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1843 : selbergScaledTerm 100000000 1843 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [19,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1844 : selbergScaledTerm 100000000 1844 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1845 : selbergScaledTerm 100000000 1845 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1846 : selbergScaledTerm 100000000 1846 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1847 : selbergScaledTerm 100000000 1847 = 54171 := by
      rw [selbergScaledTerm_of_factors _ _ [1847] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1848 : selbergScaledTerm 100000000 1848 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1849 : selbergScaledTerm 100000000 1849 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [43,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1850 : selbergScaledTerm 100000000 1850 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1851 : selbergScaledTerm 100000000 1851 = 81168 := by
      rw [selbergScaledTerm_of_factors _ _ [3,617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1852 : selbergScaledTerm 100000000 1852 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1853 : selbergScaledTerm 100000000 1853 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [17,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1854 : selbergScaledTerm 100000000 1854 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1855 : selbergScaledTerm 100000000 1855 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1856 : selbergScaledTerm 100000000 1856 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1824 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1824 1 = 0 := selbergScaledBlock_step b0 h1825
    have b2 : selbergScaledBlock 100000000 1824 2 = 0 := selbergScaledBlock_step b1 h1826
    have b3 : selbergScaledBlock 100000000 1824 3 = 0 := selbergScaledBlock_step b2 h1827
    have b4 : selbergScaledBlock 100000000 1824 4 = 0 := selbergScaledBlock_step b3 h1828
    have b5 : selbergScaledBlock 100000000 1824 5 = 57471 := selbergScaledBlock_step b4 h1829
    have b6 : selbergScaledBlock 100000000 1824 6 = 57471 := selbergScaledBlock_step b5 h1830
    have b7 : selbergScaledBlock 100000000 1824 7 = 112115 := selbergScaledBlock_step b6 h1831
    have b8 : selbergScaledBlock 100000000 1824 8 = 112115 := selbergScaledBlock_step b7 h1832
    have b9 : selbergScaledBlock 100000000 1824 9 = 202694 := selbergScaledBlock_step b8 h1833
    have b10 : selbergScaledBlock 100000000 1824 10 = 202694 := selbergScaledBlock_step b9 h1834
    have b11 : selbergScaledBlock 100000000 1824 11 = 271000 := selbergScaledBlock_step b10 h1835
    have b12 : selbergScaledBlock 100000000 1824 12 = 271000 := selbergScaledBlock_step b11 h1836
    have b13 : selbergScaledBlock 100000000 1824 13 = 331240 := selbergScaledBlock_step b12 h1837
    have b14 : selbergScaledBlock 100000000 1824 14 = 331240 := selbergScaledBlock_step b13 h1838
    have b15 : selbergScaledBlock 100000000 1824 15 = 412939 := selbergScaledBlock_step b14 h1839
    have b16 : selbergScaledBlock 100000000 1824 16 = 412939 := selbergScaledBlock_step b15 h1840
    have b17 : selbergScaledBlock 100000000 1824 17 = 476552 := selbergScaledBlock_step b16 h1841
    have b18 : selbergScaledBlock 100000000 1824 18 = 476552 := selbergScaledBlock_step b17 h1842
    have b19 : selbergScaledBlock 100000000 1824 19 = 534422 := selbergScaledBlock_step b18 h1843
    have b20 : selbergScaledBlock 100000000 1824 20 = 534422 := selbergScaledBlock_step b19 h1844
    have b21 : selbergScaledBlock 100000000 1824 21 = 534422 := selbergScaledBlock_step b20 h1845
    have b22 : selbergScaledBlock 100000000 1824 22 = 534422 := selbergScaledBlock_step b21 h1846
    have b23 : selbergScaledBlock 100000000 1824 23 = 588593 := selbergScaledBlock_step b22 h1847
    have b24 : selbergScaledBlock 100000000 1824 24 = 588593 := selbergScaledBlock_step b23 h1848
    have b25 : selbergScaledBlock 100000000 1824 25 = 588593 := selbergScaledBlock_step b24 h1849
    have b26 : selbergScaledBlock 100000000 1824 26 = 588593 := selbergScaledBlock_step b25 h1850
    have b27 : selbergScaledBlock 100000000 1824 27 = 669761 := selbergScaledBlock_step b26 h1851
    have b28 : selbergScaledBlock 100000000 1824 28 = 669761 := selbergScaledBlock_step b27 h1852
    have b29 : selbergScaledBlock 100000000 1824 29 = 727631 := selbergScaledBlock_step b28 h1853
    have b30 : selbergScaledBlock 100000000 1824 30 = 727631 := selbergScaledBlock_step b29 h1854
    have b31 : selbergScaledBlock 100000000 1824 31 = 807759 := selbergScaledBlock_step b30 h1855
    have b32 : selbergScaledBlock 100000000 1824 32 = 807759 := selbergScaledBlock_step b31 h1856
    exact b32
  ·
    have h1857 : selbergScaledTerm 100000000 1857 = 80906 := by
      rw [selbergScaledTerm_of_factors _ _ [3,619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1858 : selbergScaledTerm 100000000 1858 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1859 : selbergScaledTerm 100000000 1859 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1860 : selbergScaledTerm 100000000 1860 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1861 : selbergScaledTerm 100000000 1861 = 53763 := by
      rw [selbergScaledTerm_of_factors _ _ [1861] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1862 : selbergScaledTerm 100000000 1862 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1863 : selbergScaledTerm 100000000 1863 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1864 : selbergScaledTerm 100000000 1864 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1865 : selbergScaledTerm 100000000 1865 = 67204 := by
      rw [selbergScaledTerm_of_factors _ _ [5,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1866 : selbergScaledTerm 100000000 1866 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1867 : selbergScaledTerm 100000000 1867 = 53590 := by
      rw [selbergScaledTerm_of_factors _ _ [1867] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1868 : selbergScaledTerm 100000000 1868 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1869 : selbergScaledTerm 100000000 1869 = 94696 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1870 : selbergScaledTerm 100000000 1870 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1871 : selbergScaledTerm 100000000 1871 = 53475 := by
      rw [selbergScaledTerm_of_factors _ _ [1871] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1872 : selbergScaledTerm 100000000 1872 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1873 : selbergScaledTerm 100000000 1873 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [1873] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1874 : selbergScaledTerm 100000000 1874 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1875 : selbergScaledTerm 100000000 1875 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1876 : selbergScaledTerm 100000000 1876 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1877 : selbergScaledTerm 100000000 1877 = 53304 := by
      rw [selbergScaledTerm_of_factors _ _ [1877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1878 : selbergScaledTerm 100000000 1878 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1879 : selbergScaledTerm 100000000 1879 = 53248 := by
      rw [selbergScaledTerm_of_factors _ _ [1879] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1880 : selbergScaledTerm 100000000 1880 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1881 : selbergScaledTerm 100000000 1881 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1882 : selbergScaledTerm 100000000 1882 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1883 : selbergScaledTerm 100000000 1883 = 62189 := by
      rw [selbergScaledTerm_of_factors _ _ [7,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1884 : selbergScaledTerm 100000000 1884 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1885 : selbergScaledTerm 100000000 1885 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1886 : selbergScaledTerm 100000000 1886 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1887 : selbergScaledTerm 100000000 1887 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1888 : selbergScaledTerm 100000000 1888 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1856 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1856 1 = 80906 := selbergScaledBlock_step b0 h1857
    have b2 : selbergScaledBlock 100000000 1856 2 = 80906 := selbergScaledBlock_step b1 h1858
    have b3 : selbergScaledBlock 100000000 1856 3 = 80906 := selbergScaledBlock_step b2 h1859
    have b4 : selbergScaledBlock 100000000 1856 4 = 80906 := selbergScaledBlock_step b3 h1860
    have b5 : selbergScaledBlock 100000000 1856 5 = 134669 := selbergScaledBlock_step b4 h1861
    have b6 : selbergScaledBlock 100000000 1856 6 = 134669 := selbergScaledBlock_step b5 h1862
    have b7 : selbergScaledBlock 100000000 1856 7 = 134669 := selbergScaledBlock_step b6 h1863
    have b8 : selbergScaledBlock 100000000 1856 8 = 134669 := selbergScaledBlock_step b7 h1864
    have b9 : selbergScaledBlock 100000000 1856 9 = 201873 := selbergScaledBlock_step b8 h1865
    have b10 : selbergScaledBlock 100000000 1856 10 = 201873 := selbergScaledBlock_step b9 h1866
    have b11 : selbergScaledBlock 100000000 1856 11 = 255463 := selbergScaledBlock_step b10 h1867
    have b12 : selbergScaledBlock 100000000 1856 12 = 255463 := selbergScaledBlock_step b11 h1868
    have b13 : selbergScaledBlock 100000000 1856 13 = 350159 := selbergScaledBlock_step b12 h1869
    have b14 : selbergScaledBlock 100000000 1856 14 = 350159 := selbergScaledBlock_step b13 h1870
    have b15 : selbergScaledBlock 100000000 1856 15 = 403634 := selbergScaledBlock_step b14 h1871
    have b16 : selbergScaledBlock 100000000 1856 16 = 403634 := selbergScaledBlock_step b15 h1872
    have b17 : selbergScaledBlock 100000000 1856 17 = 457052 := selbergScaledBlock_step b16 h1873
    have b18 : selbergScaledBlock 100000000 1856 18 = 457052 := selbergScaledBlock_step b17 h1874
    have b19 : selbergScaledBlock 100000000 1856 19 = 457052 := selbergScaledBlock_step b18 h1875
    have b20 : selbergScaledBlock 100000000 1856 20 = 457052 := selbergScaledBlock_step b19 h1876
    have b21 : selbergScaledBlock 100000000 1856 21 = 510356 := selbergScaledBlock_step b20 h1877
    have b22 : selbergScaledBlock 100000000 1856 22 = 510356 := selbergScaledBlock_step b21 h1878
    have b23 : selbergScaledBlock 100000000 1856 23 = 563604 := selbergScaledBlock_step b22 h1879
    have b24 : selbergScaledBlock 100000000 1856 24 = 563604 := selbergScaledBlock_step b23 h1880
    have b25 : selbergScaledBlock 100000000 1856 25 = 563604 := selbergScaledBlock_step b24 h1881
    have b26 : selbergScaledBlock 100000000 1856 26 = 563604 := selbergScaledBlock_step b25 h1882
    have b27 : selbergScaledBlock 100000000 1856 27 = 625793 := selbergScaledBlock_step b26 h1883
    have b28 : selbergScaledBlock 100000000 1856 28 = 625793 := selbergScaledBlock_step b27 h1884
    have b29 : selbergScaledBlock 100000000 1856 29 = 700197 := selbergScaledBlock_step b28 h1885
    have b30 : selbergScaledBlock 100000000 1856 30 = 700197 := selbergScaledBlock_step b29 h1886
    have b31 : selbergScaledBlock 100000000 1856 31 = 787002 := selbergScaledBlock_step b30 h1887
    have b32 : selbergScaledBlock 100000000 1856 32 = 787002 := selbergScaledBlock_step b31 h1888
    exact b32
  ·
    have h1889 : selbergScaledTerm 100000000 1889 = 52966 := by
      rw [selbergScaledTerm_of_factors _ _ [1889] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1890 : selbergScaledTerm 100000000 1890 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1891 : selbergScaledTerm 100000000 1891 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [31,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1892 : selbergScaledTerm 100000000 1892 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1893 : selbergScaledTerm 100000000 1893 = 79365 := by
      rw [selbergScaledTerm_of_factors _ _ [3,631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1894 : selbergScaledTerm 100000000 1894 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1895 : selbergScaledTerm 100000000 1895 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [5,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1896 : selbergScaledTerm 100000000 1896 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1897 : selbergScaledTerm 100000000 1897 = 61728 := by
      rw [selbergScaledTerm_of_factors _ _ [7,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1898 : selbergScaledTerm 100000000 1898 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1899 : selbergScaledTerm 100000000 1899 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1900 : selbergScaledTerm 100000000 1900 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1901 : selbergScaledTerm 100000000 1901 = 52631 := by
      rw [selbergScaledTerm_of_factors _ _ [1901] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1902 : selbergScaledTerm 100000000 1902 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1903 : selbergScaledTerm 100000000 1903 = 58139 := by
      rw [selbergScaledTerm_of_factors _ _ [11,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1904 : selbergScaledTerm 100000000 1904 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1905 : selbergScaledTerm 100000000 1905 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1906 : selbergScaledTerm 100000000 1906 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1907 : selbergScaledTerm 100000000 1907 = 52465 := by
      rw [selbergScaledTerm_of_factors _ _ [1907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1908 : selbergScaledTerm 100000000 1908 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1909 : selbergScaledTerm 100000000 1909 = 55432 := by
      rw [selbergScaledTerm_of_factors _ _ [23,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1910 : selbergScaledTerm 100000000 1910 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1911 : selbergScaledTerm 100000000 1911 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1912 : selbergScaledTerm 100000000 1912 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1913 : selbergScaledTerm 100000000 1913 = 52301 := by
      rw [selbergScaledTerm_of_factors _ _ [1913] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1914 : selbergScaledTerm 100000000 1914 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1915 : selbergScaledTerm 100000000 1915 = 65445 := by
      rw [selbergScaledTerm_of_factors _ _ [5,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1916 : selbergScaledTerm 100000000 1916 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1917 : selbergScaledTerm 100000000 1917 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1918 : selbergScaledTerm 100000000 1918 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1919 : selbergScaledTerm 100000000 1919 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [19,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1920 : selbergScaledTerm 100000000 1920 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1888 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1888 1 = 52966 := selbergScaledBlock_step b0 h1889
    have b2 : selbergScaledBlock 100000000 1888 2 = 52966 := selbergScaledBlock_step b1 h1890
    have b3 : selbergScaledBlock 100000000 1888 3 = 108521 := selbergScaledBlock_step b2 h1891
    have b4 : selbergScaledBlock 100000000 1888 4 = 108521 := selbergScaledBlock_step b3 h1892
    have b5 : selbergScaledBlock 100000000 1888 5 = 187886 := selbergScaledBlock_step b4 h1893
    have b6 : selbergScaledBlock 100000000 1888 6 = 187886 := selbergScaledBlock_step b5 h1894
    have b7 : selbergScaledBlock 100000000 1888 7 = 254023 := selbergScaledBlock_step b6 h1895
    have b8 : selbergScaledBlock 100000000 1888 8 = 254023 := selbergScaledBlock_step b7 h1896
    have b9 : selbergScaledBlock 100000000 1888 9 = 315751 := selbergScaledBlock_step b8 h1897
    have b10 : selbergScaledBlock 100000000 1888 10 = 315751 := selbergScaledBlock_step b9 h1898
    have b11 : selbergScaledBlock 100000000 1888 11 = 315751 := selbergScaledBlock_step b10 h1899
    have b12 : selbergScaledBlock 100000000 1888 12 = 315751 := selbergScaledBlock_step b11 h1900
    have b13 : selbergScaledBlock 100000000 1888 13 = 368382 := selbergScaledBlock_step b12 h1901
    have b14 : selbergScaledBlock 100000000 1888 14 = 368382 := selbergScaledBlock_step b13 h1902
    have b15 : selbergScaledBlock 100000000 1888 15 = 426521 := selbergScaledBlock_step b14 h1903
    have b16 : selbergScaledBlock 100000000 1888 16 = 426521 := selbergScaledBlock_step b15 h1904
    have b17 : selbergScaledBlock 100000000 1888 17 = 525727 := selbergScaledBlock_step b16 h1905
    have b18 : selbergScaledBlock 100000000 1888 18 = 525727 := selbergScaledBlock_step b17 h1906
    have b19 : selbergScaledBlock 100000000 1888 19 = 578192 := selbergScaledBlock_step b18 h1907
    have b20 : selbergScaledBlock 100000000 1888 20 = 578192 := selbergScaledBlock_step b19 h1908
    have b21 : selbergScaledBlock 100000000 1888 21 = 633624 := selbergScaledBlock_step b20 h1909
    have b22 : selbergScaledBlock 100000000 1888 22 = 633624 := selbergScaledBlock_step b21 h1910
    have b23 : selbergScaledBlock 100000000 1888 23 = 633624 := selbergScaledBlock_step b22 h1911
    have b24 : selbergScaledBlock 100000000 1888 24 = 633624 := selbergScaledBlock_step b23 h1912
    have b25 : selbergScaledBlock 100000000 1888 25 = 685925 := selbergScaledBlock_step b24 h1913
    have b26 : selbergScaledBlock 100000000 1888 26 = 685925 := selbergScaledBlock_step b25 h1914
    have b27 : selbergScaledBlock 100000000 1888 27 = 751370 := selbergScaledBlock_step b26 h1915
    have b28 : selbergScaledBlock 100000000 1888 28 = 751370 := selbergScaledBlock_step b27 h1916
    have b29 : selbergScaledBlock 100000000 1888 29 = 751370 := selbergScaledBlock_step b28 h1917
    have b30 : selbergScaledBlock 100000000 1888 30 = 751370 := selbergScaledBlock_step b29 h1918
    have b31 : selbergScaledBlock 100000000 1888 31 = 806925 := selbergScaledBlock_step b30 h1919
    have b32 : selbergScaledBlock 100000000 1888 32 = 806925 := selbergScaledBlock_step b31 h1920
    exact b32
  ·
    have h1921 : selbergScaledTerm 100000000 1921 = 55803 := by
      rw [selbergScaledTerm_of_factors _ _ [17,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1922 : selbergScaledTerm 100000000 1922 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1923 : selbergScaledTerm 100000000 1923 = 78125 := by
      rw [selbergScaledTerm_of_factors _ _ [3,641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1924 : selbergScaledTerm 100000000 1924 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1925 : selbergScaledTerm 100000000 1925 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1926 : selbergScaledTerm 100000000 1926 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1927 : selbergScaledTerm 100000000 1927 = 54347 := by
      rw [selbergScaledTerm_of_factors _ _ [41,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1928 : selbergScaledTerm 100000000 1928 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1929 : selbergScaledTerm 100000000 1929 = 77881 := by
      rw [selbergScaledTerm_of_factors _ _ [3,643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1930 : selbergScaledTerm 100000000 1930 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1931 : selbergScaledTerm 100000000 1931 = 51813 := by
      rw [selbergScaledTerm_of_factors _ _ [1931] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1932 : selbergScaledTerm 100000000 1932 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1933 : selbergScaledTerm 100000000 1933 = 51759 := by
      rw [selbergScaledTerm_of_factors _ _ [1933] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1934 : selbergScaledTerm 100000000 1934 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1935 : selbergScaledTerm 100000000 1935 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1936 : selbergScaledTerm 100000000 1936 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1937 : selbergScaledTerm 100000000 1937 = 56306 := by
      rw [selbergScaledTerm_of_factors _ _ [13,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1938 : selbergScaledTerm 100000000 1938 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1939 : selbergScaledTerm 100000000 1939 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [7,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1940 : selbergScaledTerm 100000000 1940 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1941 : selbergScaledTerm 100000000 1941 = 77399 := by
      rw [selbergScaledTerm_of_factors _ _ [3,647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1942 : selbergScaledTerm 100000000 1942 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1943 : selbergScaledTerm 100000000 1943 = 54112 := by
      rw [selbergScaledTerm_of_factors _ _ [29,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1944 : selbergScaledTerm 100000000 1944 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1945 : selbergScaledTerm 100000000 1945 = 64432 := by
      rw [selbergScaledTerm_of_factors _ _ [5,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1946 : selbergScaledTerm 100000000 1946 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1947 : selbergScaledTerm 100000000 1947 = 86206 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1948 : selbergScaledTerm 100000000 1948 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1949 : selbergScaledTerm 100000000 1949 = 51334 := by
      rw [selbergScaledTerm_of_factors _ _ [1949] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1950 : selbergScaledTerm 100000000 1950 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1951 : selbergScaledTerm 100000000 1951 = 51282 := by
      rw [selbergScaledTerm_of_factors _ _ [1951] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1952 : selbergScaledTerm 100000000 1952 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1920 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1920 1 = 55803 := selbergScaledBlock_step b0 h1921
    have b2 : selbergScaledBlock 100000000 1920 2 = 55803 := selbergScaledBlock_step b1 h1922
    have b3 : selbergScaledBlock 100000000 1920 3 = 133928 := selbergScaledBlock_step b2 h1923
    have b4 : selbergScaledBlock 100000000 1920 4 = 133928 := selbergScaledBlock_step b3 h1924
    have b5 : selbergScaledBlock 100000000 1920 5 = 133928 := selbergScaledBlock_step b4 h1925
    have b6 : selbergScaledBlock 100000000 1920 6 = 133928 := selbergScaledBlock_step b5 h1926
    have b7 : selbergScaledBlock 100000000 1920 7 = 188275 := selbergScaledBlock_step b6 h1927
    have b8 : selbergScaledBlock 100000000 1920 8 = 188275 := selbergScaledBlock_step b7 h1928
    have b9 : selbergScaledBlock 100000000 1920 9 = 266156 := selbergScaledBlock_step b8 h1929
    have b10 : selbergScaledBlock 100000000 1920 10 = 266156 := selbergScaledBlock_step b9 h1930
    have b11 : selbergScaledBlock 100000000 1920 11 = 317969 := selbergScaledBlock_step b10 h1931
    have b12 : selbergScaledBlock 100000000 1920 12 = 317969 := selbergScaledBlock_step b11 h1932
    have b13 : selbergScaledBlock 100000000 1920 13 = 369728 := selbergScaledBlock_step b12 h1933
    have b14 : selbergScaledBlock 100000000 1920 14 = 369728 := selbergScaledBlock_step b13 h1934
    have b15 : selbergScaledBlock 100000000 1920 15 = 369728 := selbergScaledBlock_step b14 h1935
    have b16 : selbergScaledBlock 100000000 1920 16 = 369728 := selbergScaledBlock_step b15 h1936
    have b17 : selbergScaledBlock 100000000 1920 17 = 426034 := selbergScaledBlock_step b16 h1937
    have b18 : selbergScaledBlock 100000000 1920 18 = 426034 := selbergScaledBlock_step b17 h1938
    have b19 : selbergScaledBlock 100000000 1920 19 = 486420 := selbergScaledBlock_step b18 h1939
    have b20 : selbergScaledBlock 100000000 1920 20 = 486420 := selbergScaledBlock_step b19 h1940
    have b21 : selbergScaledBlock 100000000 1920 21 = 563819 := selbergScaledBlock_step b20 h1941
    have b22 : selbergScaledBlock 100000000 1920 22 = 563819 := selbergScaledBlock_step b21 h1942
    have b23 : selbergScaledBlock 100000000 1920 23 = 617931 := selbergScaledBlock_step b22 h1943
    have b24 : selbergScaledBlock 100000000 1920 24 = 617931 := selbergScaledBlock_step b23 h1944
    have b25 : selbergScaledBlock 100000000 1920 25 = 682363 := selbergScaledBlock_step b24 h1945
    have b26 : selbergScaledBlock 100000000 1920 26 = 682363 := selbergScaledBlock_step b25 h1946
    have b27 : selbergScaledBlock 100000000 1920 27 = 768569 := selbergScaledBlock_step b26 h1947
    have b28 : selbergScaledBlock 100000000 1920 28 = 768569 := selbergScaledBlock_step b27 h1948
    have b29 : selbergScaledBlock 100000000 1920 29 = 819903 := selbergScaledBlock_step b28 h1949
    have b30 : selbergScaledBlock 100000000 1920 30 = 819903 := selbergScaledBlock_step b29 h1950
    have b31 : selbergScaledBlock 100000000 1920 31 = 871185 := selbergScaledBlock_step b30 h1951
    have b32 : selbergScaledBlock 100000000 1920 32 = 871185 := selbergScaledBlock_step b31 h1952
    exact b32
  ·
    have h1953 : selbergScaledTerm 100000000 1953 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1954 : selbergScaledTerm 100000000 1954 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1955 : selbergScaledTerm 100000000 1955 = 71022 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1956 : selbergScaledTerm 100000000 1956 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1957 : selbergScaledTerm 100000000 1957 = 54466 := by
      rw [selbergScaledTerm_of_factors _ _ [19,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1958 : selbergScaledTerm 100000000 1958 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1959 : selbergScaledTerm 100000000 1959 = 76687 := by
      rw [selbergScaledTerm_of_factors _ _ [3,653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1960 : selbergScaledTerm 100000000 1960 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1961 : selbergScaledTerm 100000000 1961 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [37,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1962 : selbergScaledTerm 100000000 1962 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1963 : selbergScaledTerm 100000000 1963 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [13,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1964 : selbergScaledTerm 100000000 1964 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1965 : selbergScaledTerm 100000000 1965 = 96153 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1966 : selbergScaledTerm 100000000 1966 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1967 : selbergScaledTerm 100000000 1967 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [7,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1968 : selbergScaledTerm 100000000 1968 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1969 : selbergScaledTerm 100000000 1969 = 56179 := by
      rw [selbergScaledTerm_of_factors _ _ [11,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1970 : selbergScaledTerm 100000000 1970 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1971 : selbergScaledTerm 100000000 1971 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1972 : selbergScaledTerm 100000000 1972 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1973 : selbergScaledTerm 100000000 1973 = 50709 := by
      rw [selbergScaledTerm_of_factors _ _ [1973] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1974 : selbergScaledTerm 100000000 1974 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1975 : selbergScaledTerm 100000000 1975 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1976 : selbergScaledTerm 100000000 1976 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1977 : selbergScaledTerm 100000000 1977 = 75987 := by
      rw [selbergScaledTerm_of_factors _ _ [3,659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1978 : selbergScaledTerm 100000000 1978 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1979 : selbergScaledTerm 100000000 1979 = 50556 := by
      rw [selbergScaledTerm_of_factors _ _ [1979] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1980 : selbergScaledTerm 100000000 1980 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1981 : selbergScaledTerm 100000000 1981 = 59101 := by
      rw [selbergScaledTerm_of_factors _ _ [7,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1982 : selbergScaledTerm 100000000 1982 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1983 : selbergScaledTerm 100000000 1983 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [3,661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1984 : selbergScaledTerm 100000000 1984 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1952 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1952 1 = 0 := selbergScaledBlock_step b0 h1953
    have b2 : selbergScaledBlock 100000000 1952 2 = 0 := selbergScaledBlock_step b1 h1954
    have b3 : selbergScaledBlock 100000000 1952 3 = 71022 := selbergScaledBlock_step b2 h1955
    have b4 : selbergScaledBlock 100000000 1952 4 = 71022 := selbergScaledBlock_step b3 h1956
    have b5 : selbergScaledBlock 100000000 1952 5 = 125488 := selbergScaledBlock_step b4 h1957
    have b6 : selbergScaledBlock 100000000 1952 6 = 125488 := selbergScaledBlock_step b5 h1958
    have b7 : selbergScaledBlock 100000000 1952 7 = 202175 := selbergScaledBlock_step b6 h1959
    have b8 : selbergScaledBlock 100000000 1952 8 = 202175 := selbergScaledBlock_step b7 h1960
    have b9 : selbergScaledBlock 100000000 1952 9 = 255593 := selbergScaledBlock_step b8 h1961
    have b10 : selbergScaledBlock 100000000 1952 10 = 255593 := selbergScaledBlock_step b9 h1962
    have b11 : selbergScaledBlock 100000000 1952 11 = 311148 := selbergScaledBlock_step b10 h1963
    have b12 : selbergScaledBlock 100000000 1952 12 = 311148 := selbergScaledBlock_step b11 h1964
    have b13 : selbergScaledBlock 100000000 1952 13 = 407301 := selbergScaledBlock_step b12 h1965
    have b14 : selbergScaledBlock 100000000 1952 14 = 407301 := selbergScaledBlock_step b13 h1966
    have b15 : selbergScaledBlock 100000000 1952 15 = 466824 := selbergScaledBlock_step b14 h1967
    have b16 : selbergScaledBlock 100000000 1952 16 = 466824 := selbergScaledBlock_step b15 h1968
    have b17 : selbergScaledBlock 100000000 1952 17 = 523003 := selbergScaledBlock_step b16 h1969
    have b18 : selbergScaledBlock 100000000 1952 18 = 523003 := selbergScaledBlock_step b17 h1970
    have b19 : selbergScaledBlock 100000000 1952 19 = 523003 := selbergScaledBlock_step b18 h1971
    have b20 : selbergScaledBlock 100000000 1952 20 = 523003 := selbergScaledBlock_step b19 h1972
    have b21 : selbergScaledBlock 100000000 1952 21 = 573712 := selbergScaledBlock_step b20 h1973
    have b22 : selbergScaledBlock 100000000 1952 22 = 573712 := selbergScaledBlock_step b21 h1974
    have b23 : selbergScaledBlock 100000000 1952 23 = 573712 := selbergScaledBlock_step b22 h1975
    have b24 : selbergScaledBlock 100000000 1952 24 = 573712 := selbergScaledBlock_step b23 h1976
    have b25 : selbergScaledBlock 100000000 1952 25 = 649699 := selbergScaledBlock_step b24 h1977
    have b26 : selbergScaledBlock 100000000 1952 26 = 649699 := selbergScaledBlock_step b25 h1978
    have b27 : selbergScaledBlock 100000000 1952 27 = 700255 := selbergScaledBlock_step b26 h1979
    have b28 : selbergScaledBlock 100000000 1952 28 = 700255 := selbergScaledBlock_step b27 h1980
    have b29 : selbergScaledBlock 100000000 1952 29 = 759356 := selbergScaledBlock_step b28 h1981
    have b30 : selbergScaledBlock 100000000 1952 30 = 759356 := selbergScaledBlock_step b29 h1982
    have b31 : selbergScaledBlock 100000000 1952 31 = 835113 := selbergScaledBlock_step b30 h1983
    have b32 : selbergScaledBlock 100000000 1952 32 = 835113 := selbergScaledBlock_step b31 h1984
    exact b32
  ·
    have h1985 : selbergScaledTerm 100000000 1985 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [5,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 1984 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1984 1 = 63131 := selbergScaledBlock_step b0 h1985
    exact b1
  ·
    have h1986 : selbergScaledTerm 100000000 1986 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1987 : selbergScaledTerm 100000000 1987 = 50352 := by
      rw [selbergScaledTerm_of_factors _ _ [1987] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1988 : selbergScaledTerm 100000000 1988 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1989 : selbergScaledTerm 100000000 1989 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1990 : selbergScaledTerm 100000000 1990 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1991 : selbergScaledTerm 100000000 1991 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [11,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1992 : selbergScaledTerm 100000000 1992 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1993 : selbergScaledTerm 100000000 1993 = 50200 := by
      rw [selbergScaledTerm_of_factors _ _ [1993] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1994 : selbergScaledTerm 100000000 1994 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1995 : selbergScaledTerm 100000000 1995 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1996 : selbergScaledTerm 100000000 1996 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1997 : selbergScaledTerm 100000000 1997 = 50100 := by
      rw [selbergScaledTerm_of_factors _ _ [1997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1998 : selbergScaledTerm 100000000 1998 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1999 : selbergScaledTerm 100000000 1999 = 50050 := by
      rw [selbergScaledTerm_of_factors _ _ [1999] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2000 : selbergScaledTerm 100000000 2000 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2001 : selbergScaledTerm 100000000 2001 = 81168 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2002 : selbergScaledTerm 100000000 2002 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2003 : selbergScaledTerm 100000000 2003 = 49950 := by
      rw [selbergScaledTerm_of_factors _ _ [2003] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2004 : selbergScaledTerm 100000000 2004 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2005 : selbergScaledTerm 100000000 2005 = 62500 := by
      rw [selbergScaledTerm_of_factors _ _ [5,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2006 : selbergScaledTerm 100000000 2006 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2007 : selbergScaledTerm 100000000 2007 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2008 : selbergScaledTerm 100000000 2008 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2009 : selbergScaledTerm 100000000 2009 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2010 : selbergScaledTerm 100000000 2010 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2011 : selbergScaledTerm 100000000 2011 = 49751 := by
      rw [selbergScaledTerm_of_factors _ _ [2011] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2012 : selbergScaledTerm 100000000 2012 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2013 : selbergScaledTerm 100000000 2013 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2014 : selbergScaledTerm 100000000 2014 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2015 : selbergScaledTerm 100000000 2015 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2016 : selbergScaledTerm 100000000 2016 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1985 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1985 1 = 0 := selbergScaledBlock_step b0 h1986
    have b2 : selbergScaledBlock 100000000 1985 2 = 50352 := selbergScaledBlock_step b1 h1987
    have b3 : selbergScaledBlock 100000000 1985 3 = 50352 := selbergScaledBlock_step b2 h1988
    have b4 : selbergScaledBlock 100000000 1985 4 = 50352 := selbergScaledBlock_step b3 h1989
    have b5 : selbergScaledBlock 100000000 1985 5 = 50352 := selbergScaledBlock_step b4 h1990
    have b6 : selbergScaledBlock 100000000 1985 6 = 105907 := selbergScaledBlock_step b5 h1991
    have b7 : selbergScaledBlock 100000000 1985 7 = 105907 := selbergScaledBlock_step b6 h1992
    have b8 : selbergScaledBlock 100000000 1985 8 = 156107 := selbergScaledBlock_step b7 h1993
    have b9 : selbergScaledBlock 100000000 1985 9 = 156107 := selbergScaledBlock_step b8 h1994
    have b10 : selbergScaledBlock 100000000 1985 10 = 271847 := selbergScaledBlock_step b9 h1995
    have b11 : selbergScaledBlock 100000000 1985 11 = 271847 := selbergScaledBlock_step b10 h1996
    have b12 : selbergScaledBlock 100000000 1985 12 = 321947 := selbergScaledBlock_step b11 h1997
    have b13 : selbergScaledBlock 100000000 1985 13 = 321947 := selbergScaledBlock_step b12 h1998
    have b14 : selbergScaledBlock 100000000 1985 14 = 371997 := selbergScaledBlock_step b13 h1999
    have b15 : selbergScaledBlock 100000000 1985 15 = 371997 := selbergScaledBlock_step b14 h2000
    have b16 : selbergScaledBlock 100000000 1985 16 = 453165 := selbergScaledBlock_step b15 h2001
    have b17 : selbergScaledBlock 100000000 1985 17 = 453165 := selbergScaledBlock_step b16 h2002
    have b18 : selbergScaledBlock 100000000 1985 18 = 503115 := selbergScaledBlock_step b17 h2003
    have b19 : selbergScaledBlock 100000000 1985 19 = 503115 := selbergScaledBlock_step b18 h2004
    have b20 : selbergScaledBlock 100000000 1985 20 = 565615 := selbergScaledBlock_step b19 h2005
    have b21 : selbergScaledBlock 100000000 1985 21 = 565615 := selbergScaledBlock_step b20 h2006
    have b22 : selbergScaledBlock 100000000 1985 22 = 565615 := selbergScaledBlock_step b21 h2007
    have b23 : selbergScaledBlock 100000000 1985 23 = 565615 := selbergScaledBlock_step b22 h2008
    have b24 : selbergScaledBlock 100000000 1985 24 = 565615 := selbergScaledBlock_step b23 h2009
    have b25 : selbergScaledBlock 100000000 1985 25 = 565615 := selbergScaledBlock_step b24 h2010
    have b26 : selbergScaledBlock 100000000 1985 26 = 615366 := selbergScaledBlock_step b25 h2011
    have b27 : selbergScaledBlock 100000000 1985 27 = 615366 := selbergScaledBlock_step b26 h2012
    have b28 : selbergScaledBlock 100000000 1985 28 = 698699 := selbergScaledBlock_step b27 h2013
    have b29 : selbergScaledBlock 100000000 1985 29 = 698699 := selbergScaledBlock_step b28 h2014
    have b30 : selbergScaledBlock 100000000 1985 30 = 768143 := selbergScaledBlock_step b29 h2015
    have b31 : selbergScaledBlock 100000000 1985 31 = 768143 := selbergScaledBlock_step b30 h2016
    exact b31
  ·
    have h2017 : selbergScaledTerm 100000000 2017 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [2017] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2018 : selbergScaledTerm 100000000 2018 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2019 : selbergScaledTerm 100000000 2019 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [3,673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2020 : selbergScaledTerm 100000000 2020 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2021 : selbergScaledTerm 100000000 2021 = 51759 := by
      rw [selbergScaledTerm_of_factors _ _ [43,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2022 : selbergScaledTerm 100000000 2022 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2023 : selbergScaledTerm 100000000 2023 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2024 : selbergScaledTerm 100000000 2024 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2025 : selbergScaledTerm 100000000 2025 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2026 : selbergScaledTerm 100000000 2026 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2027 : selbergScaledTerm 100000000 2027 = 49358 := by
      rw [selbergScaledTerm_of_factors _ _ [2027] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2028 : selbergScaledTerm 100000000 2028 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2029 : selbergScaledTerm 100000000 2029 = 49309 := by
      rw [selbergScaledTerm_of_factors _ _ [2029] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2030 : selbergScaledTerm 100000000 2030 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2031 : selbergScaledTerm 100000000 2031 = 73964 := by
      rw [selbergScaledTerm_of_factors _ _ [3,677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2032 : selbergScaledTerm 100000000 2032 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2033 : selbergScaledTerm 100000000 2033 = 52410 := by
      rw [selbergScaledTerm_of_factors _ _ [19,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2034 : selbergScaledTerm 100000000 2034 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2035 : selbergScaledTerm 100000000 2035 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2036 : selbergScaledTerm 100000000 2036 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2037 : selbergScaledTerm 100000000 2037 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2038 : selbergScaledTerm 100000000 2038 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2039 : selbergScaledTerm 100000000 2039 = 49067 := by
      rw [selbergScaledTerm_of_factors _ _ [2039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2040 : selbergScaledTerm 100000000 2040 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2041 : selbergScaledTerm 100000000 2041 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [13,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2042 : selbergScaledTerm 100000000 2042 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2043 : selbergScaledTerm 100000000 2043 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2044 : selbergScaledTerm 100000000 2044 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2045 : selbergScaledTerm 100000000 2045 = 61274 := by
      rw [selbergScaledTerm_of_factors _ _ [5,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2046 : selbergScaledTerm 100000000 2046 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2047 : selbergScaledTerm 100000000 2047 = 51652 := by
      rw [selbergScaledTerm_of_factors _ _ [23,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2048 : selbergScaledTerm 100000000 2048 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2016 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2016 1 = 49603 := selbergScaledBlock_step b0 h2017
    have b2 : selbergScaledBlock 100000000 2016 2 = 49603 := selbergScaledBlock_step b1 h2018
    have b3 : selbergScaledBlock 100000000 2016 3 = 124007 := selbergScaledBlock_step b2 h2019
    have b4 : selbergScaledBlock 100000000 2016 4 = 124007 := selbergScaledBlock_step b3 h2020
    have b5 : selbergScaledBlock 100000000 2016 5 = 175766 := selbergScaledBlock_step b4 h2021
    have b6 : selbergScaledBlock 100000000 2016 6 = 175766 := selbergScaledBlock_step b5 h2022
    have b7 : selbergScaledBlock 100000000 2016 7 = 175766 := selbergScaledBlock_step b6 h2023
    have b8 : selbergScaledBlock 100000000 2016 8 = 175766 := selbergScaledBlock_step b7 h2024
    have b9 : selbergScaledBlock 100000000 2016 9 = 175766 := selbergScaledBlock_step b8 h2025
    have b10 : selbergScaledBlock 100000000 2016 10 = 175766 := selbergScaledBlock_step b9 h2026
    have b11 : selbergScaledBlock 100000000 2016 11 = 225124 := selbergScaledBlock_step b10 h2027
    have b12 : selbergScaledBlock 100000000 2016 12 = 225124 := selbergScaledBlock_step b11 h2028
    have b13 : selbergScaledBlock 100000000 2016 13 = 274433 := selbergScaledBlock_step b12 h2029
    have b14 : selbergScaledBlock 100000000 2016 14 = 274433 := selbergScaledBlock_step b13 h2030
    have b15 : selbergScaledBlock 100000000 2016 15 = 348397 := selbergScaledBlock_step b14 h2031
    have b16 : selbergScaledBlock 100000000 2016 16 = 348397 := selbergScaledBlock_step b15 h2032
    have b17 : selbergScaledBlock 100000000 2016 17 = 400807 := selbergScaledBlock_step b16 h2033
    have b18 : selbergScaledBlock 100000000 2016 18 = 400807 := selbergScaledBlock_step b17 h2034
    have b19 : selbergScaledBlock 100000000 2016 19 = 470251 := selbergScaledBlock_step b18 h2035
    have b20 : selbergScaledBlock 100000000 2016 20 = 470251 := selbergScaledBlock_step b19 h2036
    have b21 : selbergScaledBlock 100000000 2016 21 = 557056 := selbergScaledBlock_step b20 h2037
    have b22 : selbergScaledBlock 100000000 2016 22 = 557056 := selbergScaledBlock_step b21 h2038
    have b23 : selbergScaledBlock 100000000 2016 23 = 606123 := selbergScaledBlock_step b22 h2039
    have b24 : selbergScaledBlock 100000000 2016 24 = 606123 := selbergScaledBlock_step b23 h2040
    have b25 : selbergScaledBlock 100000000 2016 25 = 659541 := selbergScaledBlock_step b24 h2041
    have b26 : selbergScaledBlock 100000000 2016 26 = 659541 := selbergScaledBlock_step b25 h2042
    have b27 : selbergScaledBlock 100000000 2016 27 = 659541 := selbergScaledBlock_step b26 h2043
    have b28 : selbergScaledBlock 100000000 2016 28 = 659541 := selbergScaledBlock_step b27 h2044
    have b29 : selbergScaledBlock 100000000 2016 29 = 720815 := selbergScaledBlock_step b28 h2045
    have b30 : selbergScaledBlock 100000000 2016 30 = 720815 := selbergScaledBlock_step b29 h2046
    have b31 : selbergScaledBlock 100000000 2016 31 = 772467 := selbergScaledBlock_step b30 h2047
    have b32 : selbergScaledBlock 100000000 2016 32 = 772467 := selbergScaledBlock_step b31 h2048
    exact b32

end Subcubic.SelbergFinite
