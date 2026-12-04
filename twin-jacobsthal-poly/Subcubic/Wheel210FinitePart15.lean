import Subcubic.Wheel210FinitePart14

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_15 :
    wheelScaledBlock 100000000 1792 64 = 747304 ∧
    wheelScaledBlock 100000000 1856 64 = 755842 ∧
    wheelScaledBlock 100000000 1920 64 = 747639 ∧
    wheelScaledBlock 100000000 1984 64 = 762534 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1793 : wheelScaledTerm 100000000 1793 = 61728 := by
      rw [wheelScaledTerm_of_factors _ _ [11,163] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1794 : wheelScaledTerm 100000000 1794 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1795 : wheelScaledTerm 100000000 1795 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1796 : wheelScaledTerm 100000000 1796 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1797 : wheelScaledTerm 100000000 1797 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1798 : wheelScaledTerm 100000000 1798 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1799 : wheelScaledTerm 100000000 1799 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1800 : wheelScaledTerm 100000000 1800 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1801 : wheelScaledTerm 100000000 1801 = 55555 := by
      rw [wheelScaledTerm_of_factors _ _ [1801] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1802 : wheelScaledTerm 100000000 1802 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1803 : wheelScaledTerm 100000000 1803 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1804 : wheelScaledTerm 100000000 1804 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1805 : wheelScaledTerm 100000000 1805 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1806 : wheelScaledTerm 100000000 1806 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1807 : wheelScaledTerm 100000000 1807 = 60386 := by
      rw [wheelScaledTerm_of_factors _ _ [13,139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1808 : wheelScaledTerm 100000000 1808 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1809 : wheelScaledTerm 100000000 1809 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1810 : wheelScaledTerm 100000000 1810 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1811 : wheelScaledTerm 100000000 1811 = 55248 := by
      rw [wheelScaledTerm_of_factors _ _ [1811] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1812 : wheelScaledTerm 100000000 1812 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1813 : wheelScaledTerm 100000000 1813 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1814 : wheelScaledTerm 100000000 1814 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1815 : wheelScaledTerm 100000000 1815 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1816 : wheelScaledTerm 100000000 1816 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1817 : wheelScaledTerm 100000000 1817 = 58275 := by
      rw [wheelScaledTerm_of_factors _ _ [23,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1818 : wheelScaledTerm 100000000 1818 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1819 : wheelScaledTerm 100000000 1819 = 58962 := by
      rw [wheelScaledTerm_of_factors _ _ [17,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1820 : wheelScaledTerm 100000000 1820 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1821 : wheelScaledTerm 100000000 1821 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1822 : wheelScaledTerm 100000000 1822 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1823 : wheelScaledTerm 100000000 1823 = 54884 := by
      rw [wheelScaledTerm_of_factors _ _ [1823] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1824 : wheelScaledTerm 100000000 1824 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1825 : wheelScaledTerm 100000000 1825 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1826 : wheelScaledTerm 100000000 1826 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1827 : wheelScaledTerm 100000000 1827 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1828 : wheelScaledTerm 100000000 1828 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1829 : wheelScaledTerm 100000000 1829 = 57471 := by
      rw [wheelScaledTerm_of_factors _ _ [31,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1830 : wheelScaledTerm 100000000 1830 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1831 : wheelScaledTerm 100000000 1831 = 54644 := by
      rw [wheelScaledTerm_of_factors _ _ [1831] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1832 : wheelScaledTerm 100000000 1832 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1833 : wheelScaledTerm 100000000 1833 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1834 : wheelScaledTerm 100000000 1834 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1835 : wheelScaledTerm 100000000 1835 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1836 : wheelScaledTerm 100000000 1836 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1837 : wheelScaledTerm 100000000 1837 = 60240 := by
      rw [wheelScaledTerm_of_factors _ _ [11,167] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1838 : wheelScaledTerm 100000000 1838 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1839 : wheelScaledTerm 100000000 1839 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1840 : wheelScaledTerm 100000000 1840 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1841 : wheelScaledTerm 100000000 1841 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1842 : wheelScaledTerm 100000000 1842 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1843 : wheelScaledTerm 100000000 1843 = 57870 := by
      rw [wheelScaledTerm_of_factors _ _ [19,97] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1844 : wheelScaledTerm 100000000 1844 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1845 : wheelScaledTerm 100000000 1845 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1846 : wheelScaledTerm 100000000 1846 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1847 : wheelScaledTerm 100000000 1847 = 54171 := by
      rw [wheelScaledTerm_of_factors _ _ [1847] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1848 : wheelScaledTerm 100000000 1848 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1849 : wheelScaledTerm 100000000 1849 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [43,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1850 : wheelScaledTerm 100000000 1850 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1851 : wheelScaledTerm 100000000 1851 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1852 : wheelScaledTerm 100000000 1852 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1853 : wheelScaledTerm 100000000 1853 = 57870 := by
      rw [wheelScaledTerm_of_factors _ _ [17,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1854 : wheelScaledTerm 100000000 1854 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1855 : wheelScaledTerm 100000000 1855 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1856 : wheelScaledTerm 100000000 1856 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1792 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1792 1 = 61728 := wheelScaledBlock_step b0 h1793
    have b2 : wheelScaledBlock 100000000 1792 2 = 61728 := wheelScaledBlock_step b1 h1794
    have b3 : wheelScaledBlock 100000000 1792 3 = 61728 := wheelScaledBlock_step b2 h1795
    have b4 : wheelScaledBlock 100000000 1792 4 = 61728 := wheelScaledBlock_step b3 h1796
    have b5 : wheelScaledBlock 100000000 1792 5 = 61728 := wheelScaledBlock_step b4 h1797
    have b6 : wheelScaledBlock 100000000 1792 6 = 61728 := wheelScaledBlock_step b5 h1798
    have b7 : wheelScaledBlock 100000000 1792 7 = 61728 := wheelScaledBlock_step b6 h1799
    have b8 : wheelScaledBlock 100000000 1792 8 = 61728 := wheelScaledBlock_step b7 h1800
    have b9 : wheelScaledBlock 100000000 1792 9 = 117283 := wheelScaledBlock_step b8 h1801
    have b10 : wheelScaledBlock 100000000 1792 10 = 117283 := wheelScaledBlock_step b9 h1802
    have b11 : wheelScaledBlock 100000000 1792 11 = 117283 := wheelScaledBlock_step b10 h1803
    have b12 : wheelScaledBlock 100000000 1792 12 = 117283 := wheelScaledBlock_step b11 h1804
    have b13 : wheelScaledBlock 100000000 1792 13 = 117283 := wheelScaledBlock_step b12 h1805
    have b14 : wheelScaledBlock 100000000 1792 14 = 117283 := wheelScaledBlock_step b13 h1806
    have b15 : wheelScaledBlock 100000000 1792 15 = 177669 := wheelScaledBlock_step b14 h1807
    have b16 : wheelScaledBlock 100000000 1792 16 = 177669 := wheelScaledBlock_step b15 h1808
    have b17 : wheelScaledBlock 100000000 1792 17 = 177669 := wheelScaledBlock_step b16 h1809
    have b18 : wheelScaledBlock 100000000 1792 18 = 177669 := wheelScaledBlock_step b17 h1810
    have b19 : wheelScaledBlock 100000000 1792 19 = 232917 := wheelScaledBlock_step b18 h1811
    have b20 : wheelScaledBlock 100000000 1792 20 = 232917 := wheelScaledBlock_step b19 h1812
    have b21 : wheelScaledBlock 100000000 1792 21 = 232917 := wheelScaledBlock_step b20 h1813
    have b22 : wheelScaledBlock 100000000 1792 22 = 232917 := wheelScaledBlock_step b21 h1814
    have b23 : wheelScaledBlock 100000000 1792 23 = 232917 := wheelScaledBlock_step b22 h1815
    have b24 : wheelScaledBlock 100000000 1792 24 = 232917 := wheelScaledBlock_step b23 h1816
    have b25 : wheelScaledBlock 100000000 1792 25 = 291192 := wheelScaledBlock_step b24 h1817
    have b26 : wheelScaledBlock 100000000 1792 26 = 291192 := wheelScaledBlock_step b25 h1818
    have b27 : wheelScaledBlock 100000000 1792 27 = 350154 := wheelScaledBlock_step b26 h1819
    have b28 : wheelScaledBlock 100000000 1792 28 = 350154 := wheelScaledBlock_step b27 h1820
    have b29 : wheelScaledBlock 100000000 1792 29 = 350154 := wheelScaledBlock_step b28 h1821
    have b30 : wheelScaledBlock 100000000 1792 30 = 350154 := wheelScaledBlock_step b29 h1822
    have b31 : wheelScaledBlock 100000000 1792 31 = 405038 := wheelScaledBlock_step b30 h1823
    have b32 : wheelScaledBlock 100000000 1792 32 = 405038 := wheelScaledBlock_step b31 h1824
    have b33 : wheelScaledBlock 100000000 1792 33 = 405038 := wheelScaledBlock_step b32 h1825
    have b34 : wheelScaledBlock 100000000 1792 34 = 405038 := wheelScaledBlock_step b33 h1826
    have b35 : wheelScaledBlock 100000000 1792 35 = 405038 := wheelScaledBlock_step b34 h1827
    have b36 : wheelScaledBlock 100000000 1792 36 = 405038 := wheelScaledBlock_step b35 h1828
    have b37 : wheelScaledBlock 100000000 1792 37 = 462509 := wheelScaledBlock_step b36 h1829
    have b38 : wheelScaledBlock 100000000 1792 38 = 462509 := wheelScaledBlock_step b37 h1830
    have b39 : wheelScaledBlock 100000000 1792 39 = 517153 := wheelScaledBlock_step b38 h1831
    have b40 : wheelScaledBlock 100000000 1792 40 = 517153 := wheelScaledBlock_step b39 h1832
    have b41 : wheelScaledBlock 100000000 1792 41 = 517153 := wheelScaledBlock_step b40 h1833
    have b42 : wheelScaledBlock 100000000 1792 42 = 517153 := wheelScaledBlock_step b41 h1834
    have b43 : wheelScaledBlock 100000000 1792 43 = 517153 := wheelScaledBlock_step b42 h1835
    have b44 : wheelScaledBlock 100000000 1792 44 = 517153 := wheelScaledBlock_step b43 h1836
    have b45 : wheelScaledBlock 100000000 1792 45 = 577393 := wheelScaledBlock_step b44 h1837
    have b46 : wheelScaledBlock 100000000 1792 46 = 577393 := wheelScaledBlock_step b45 h1838
    have b47 : wheelScaledBlock 100000000 1792 47 = 577393 := wheelScaledBlock_step b46 h1839
    have b48 : wheelScaledBlock 100000000 1792 48 = 577393 := wheelScaledBlock_step b47 h1840
    have b49 : wheelScaledBlock 100000000 1792 49 = 577393 := wheelScaledBlock_step b48 h1841
    have b50 : wheelScaledBlock 100000000 1792 50 = 577393 := wheelScaledBlock_step b49 h1842
    have b51 : wheelScaledBlock 100000000 1792 51 = 635263 := wheelScaledBlock_step b50 h1843
    have b52 : wheelScaledBlock 100000000 1792 52 = 635263 := wheelScaledBlock_step b51 h1844
    have b53 : wheelScaledBlock 100000000 1792 53 = 635263 := wheelScaledBlock_step b52 h1845
    have b54 : wheelScaledBlock 100000000 1792 54 = 635263 := wheelScaledBlock_step b53 h1846
    have b55 : wheelScaledBlock 100000000 1792 55 = 689434 := wheelScaledBlock_step b54 h1847
    have b56 : wheelScaledBlock 100000000 1792 56 = 689434 := wheelScaledBlock_step b55 h1848
    have b57 : wheelScaledBlock 100000000 1792 57 = 689434 := wheelScaledBlock_step b56 h1849
    have b58 : wheelScaledBlock 100000000 1792 58 = 689434 := wheelScaledBlock_step b57 h1850
    have b59 : wheelScaledBlock 100000000 1792 59 = 689434 := wheelScaledBlock_step b58 h1851
    have b60 : wheelScaledBlock 100000000 1792 60 = 689434 := wheelScaledBlock_step b59 h1852
    have b61 : wheelScaledBlock 100000000 1792 61 = 747304 := wheelScaledBlock_step b60 h1853
    have b62 : wheelScaledBlock 100000000 1792 62 = 747304 := wheelScaledBlock_step b61 h1854
    have b63 : wheelScaledBlock 100000000 1792 63 = 747304 := wheelScaledBlock_step b62 h1855
    have b64 : wheelScaledBlock 100000000 1792 64 = 747304 := wheelScaledBlock_step b63 h1856
    exact b64
  ·
    have h1857 : wheelScaledTerm 100000000 1857 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1858 : wheelScaledTerm 100000000 1858 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1859 : wheelScaledTerm 100000000 1859 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,13,13] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1860 : wheelScaledTerm 100000000 1860 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1861 : wheelScaledTerm 100000000 1861 = 53763 := by
      rw [wheelScaledTerm_of_factors _ _ [1861] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1862 : wheelScaledTerm 100000000 1862 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1863 : wheelScaledTerm 100000000 1863 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1864 : wheelScaledTerm 100000000 1864 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1865 : wheelScaledTerm 100000000 1865 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1866 : wheelScaledTerm 100000000 1866 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1867 : wheelScaledTerm 100000000 1867 = 53590 := by
      rw [wheelScaledTerm_of_factors _ _ [1867] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1868 : wheelScaledTerm 100000000 1868 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1869 : wheelScaledTerm 100000000 1869 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1870 : wheelScaledTerm 100000000 1870 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1871 : wheelScaledTerm 100000000 1871 = 53475 := by
      rw [wheelScaledTerm_of_factors _ _ [1871] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1872 : wheelScaledTerm 100000000 1872 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1873 : wheelScaledTerm 100000000 1873 = 53418 := by
      rw [wheelScaledTerm_of_factors _ _ [1873] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1874 : wheelScaledTerm 100000000 1874 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1875 : wheelScaledTerm 100000000 1875 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1876 : wheelScaledTerm 100000000 1876 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1877 : wheelScaledTerm 100000000 1877 = 53304 := by
      rw [wheelScaledTerm_of_factors _ _ [1877] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1878 : wheelScaledTerm 100000000 1878 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1879 : wheelScaledTerm 100000000 1879 = 53248 := by
      rw [wheelScaledTerm_of_factors _ _ [1879] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1880 : wheelScaledTerm 100000000 1880 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1881 : wheelScaledTerm 100000000 1881 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1882 : wheelScaledTerm 100000000 1882 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1883 : wheelScaledTerm 100000000 1883 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1884 : wheelScaledTerm 100000000 1884 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1885 : wheelScaledTerm 100000000 1885 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1886 : wheelScaledTerm 100000000 1886 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1887 : wheelScaledTerm 100000000 1887 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1888 : wheelScaledTerm 100000000 1888 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1889 : wheelScaledTerm 100000000 1889 = 52966 := by
      rw [wheelScaledTerm_of_factors _ _ [1889] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1890 : wheelScaledTerm 100000000 1890 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1891 : wheelScaledTerm 100000000 1891 = 55555 := by
      rw [wheelScaledTerm_of_factors _ _ [31,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1892 : wheelScaledTerm 100000000 1892 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1893 : wheelScaledTerm 100000000 1893 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1894 : wheelScaledTerm 100000000 1894 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1895 : wheelScaledTerm 100000000 1895 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1896 : wheelScaledTerm 100000000 1896 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1897 : wheelScaledTerm 100000000 1897 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1898 : wheelScaledTerm 100000000 1898 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1899 : wheelScaledTerm 100000000 1899 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1900 : wheelScaledTerm 100000000 1900 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1901 : wheelScaledTerm 100000000 1901 = 52631 := by
      rw [wheelScaledTerm_of_factors _ _ [1901] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1902 : wheelScaledTerm 100000000 1902 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1903 : wheelScaledTerm 100000000 1903 = 58139 := by
      rw [wheelScaledTerm_of_factors _ _ [11,173] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1904 : wheelScaledTerm 100000000 1904 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1905 : wheelScaledTerm 100000000 1905 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1906 : wheelScaledTerm 100000000 1906 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1907 : wheelScaledTerm 100000000 1907 = 52465 := by
      rw [wheelScaledTerm_of_factors _ _ [1907] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1908 : wheelScaledTerm 100000000 1908 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1909 : wheelScaledTerm 100000000 1909 = 55432 := by
      rw [wheelScaledTerm_of_factors _ _ [23,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1910 : wheelScaledTerm 100000000 1910 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1911 : wheelScaledTerm 100000000 1911 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1912 : wheelScaledTerm 100000000 1912 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1913 : wheelScaledTerm 100000000 1913 = 52301 := by
      rw [wheelScaledTerm_of_factors _ _ [1913] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1914 : wheelScaledTerm 100000000 1914 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1915 : wheelScaledTerm 100000000 1915 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1916 : wheelScaledTerm 100000000 1916 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1917 : wheelScaledTerm 100000000 1917 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1918 : wheelScaledTerm 100000000 1918 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1919 : wheelScaledTerm 100000000 1919 = 55555 := by
      rw [wheelScaledTerm_of_factors _ _ [19,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1920 : wheelScaledTerm 100000000 1920 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1856 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1856 1 = 0 := wheelScaledBlock_step b0 h1857
    have b2 : wheelScaledBlock 100000000 1856 2 = 0 := wheelScaledBlock_step b1 h1858
    have b3 : wheelScaledBlock 100000000 1856 3 = 0 := wheelScaledBlock_step b2 h1859
    have b4 : wheelScaledBlock 100000000 1856 4 = 0 := wheelScaledBlock_step b3 h1860
    have b5 : wheelScaledBlock 100000000 1856 5 = 53763 := wheelScaledBlock_step b4 h1861
    have b6 : wheelScaledBlock 100000000 1856 6 = 53763 := wheelScaledBlock_step b5 h1862
    have b7 : wheelScaledBlock 100000000 1856 7 = 53763 := wheelScaledBlock_step b6 h1863
    have b8 : wheelScaledBlock 100000000 1856 8 = 53763 := wheelScaledBlock_step b7 h1864
    have b9 : wheelScaledBlock 100000000 1856 9 = 53763 := wheelScaledBlock_step b8 h1865
    have b10 : wheelScaledBlock 100000000 1856 10 = 53763 := wheelScaledBlock_step b9 h1866
    have b11 : wheelScaledBlock 100000000 1856 11 = 107353 := wheelScaledBlock_step b10 h1867
    have b12 : wheelScaledBlock 100000000 1856 12 = 107353 := wheelScaledBlock_step b11 h1868
    have b13 : wheelScaledBlock 100000000 1856 13 = 107353 := wheelScaledBlock_step b12 h1869
    have b14 : wheelScaledBlock 100000000 1856 14 = 107353 := wheelScaledBlock_step b13 h1870
    have b15 : wheelScaledBlock 100000000 1856 15 = 160828 := wheelScaledBlock_step b14 h1871
    have b16 : wheelScaledBlock 100000000 1856 16 = 160828 := wheelScaledBlock_step b15 h1872
    have b17 : wheelScaledBlock 100000000 1856 17 = 214246 := wheelScaledBlock_step b16 h1873
    have b18 : wheelScaledBlock 100000000 1856 18 = 214246 := wheelScaledBlock_step b17 h1874
    have b19 : wheelScaledBlock 100000000 1856 19 = 214246 := wheelScaledBlock_step b18 h1875
    have b20 : wheelScaledBlock 100000000 1856 20 = 214246 := wheelScaledBlock_step b19 h1876
    have b21 : wheelScaledBlock 100000000 1856 21 = 267550 := wheelScaledBlock_step b20 h1877
    have b22 : wheelScaledBlock 100000000 1856 22 = 267550 := wheelScaledBlock_step b21 h1878
    have b23 : wheelScaledBlock 100000000 1856 23 = 320798 := wheelScaledBlock_step b22 h1879
    have b24 : wheelScaledBlock 100000000 1856 24 = 320798 := wheelScaledBlock_step b23 h1880
    have b25 : wheelScaledBlock 100000000 1856 25 = 320798 := wheelScaledBlock_step b24 h1881
    have b26 : wheelScaledBlock 100000000 1856 26 = 320798 := wheelScaledBlock_step b25 h1882
    have b27 : wheelScaledBlock 100000000 1856 27 = 320798 := wheelScaledBlock_step b26 h1883
    have b28 : wheelScaledBlock 100000000 1856 28 = 320798 := wheelScaledBlock_step b27 h1884
    have b29 : wheelScaledBlock 100000000 1856 29 = 320798 := wheelScaledBlock_step b28 h1885
    have b30 : wheelScaledBlock 100000000 1856 30 = 320798 := wheelScaledBlock_step b29 h1886
    have b31 : wheelScaledBlock 100000000 1856 31 = 320798 := wheelScaledBlock_step b30 h1887
    have b32 : wheelScaledBlock 100000000 1856 32 = 320798 := wheelScaledBlock_step b31 h1888
    have b33 : wheelScaledBlock 100000000 1856 33 = 373764 := wheelScaledBlock_step b32 h1889
    have b34 : wheelScaledBlock 100000000 1856 34 = 373764 := wheelScaledBlock_step b33 h1890
    have b35 : wheelScaledBlock 100000000 1856 35 = 429319 := wheelScaledBlock_step b34 h1891
    have b36 : wheelScaledBlock 100000000 1856 36 = 429319 := wheelScaledBlock_step b35 h1892
    have b37 : wheelScaledBlock 100000000 1856 37 = 429319 := wheelScaledBlock_step b36 h1893
    have b38 : wheelScaledBlock 100000000 1856 38 = 429319 := wheelScaledBlock_step b37 h1894
    have b39 : wheelScaledBlock 100000000 1856 39 = 429319 := wheelScaledBlock_step b38 h1895
    have b40 : wheelScaledBlock 100000000 1856 40 = 429319 := wheelScaledBlock_step b39 h1896
    have b41 : wheelScaledBlock 100000000 1856 41 = 429319 := wheelScaledBlock_step b40 h1897
    have b42 : wheelScaledBlock 100000000 1856 42 = 429319 := wheelScaledBlock_step b41 h1898
    have b43 : wheelScaledBlock 100000000 1856 43 = 429319 := wheelScaledBlock_step b42 h1899
    have b44 : wheelScaledBlock 100000000 1856 44 = 429319 := wheelScaledBlock_step b43 h1900
    have b45 : wheelScaledBlock 100000000 1856 45 = 481950 := wheelScaledBlock_step b44 h1901
    have b46 : wheelScaledBlock 100000000 1856 46 = 481950 := wheelScaledBlock_step b45 h1902
    have b47 : wheelScaledBlock 100000000 1856 47 = 540089 := wheelScaledBlock_step b46 h1903
    have b48 : wheelScaledBlock 100000000 1856 48 = 540089 := wheelScaledBlock_step b47 h1904
    have b49 : wheelScaledBlock 100000000 1856 49 = 540089 := wheelScaledBlock_step b48 h1905
    have b50 : wheelScaledBlock 100000000 1856 50 = 540089 := wheelScaledBlock_step b49 h1906
    have b51 : wheelScaledBlock 100000000 1856 51 = 592554 := wheelScaledBlock_step b50 h1907
    have b52 : wheelScaledBlock 100000000 1856 52 = 592554 := wheelScaledBlock_step b51 h1908
    have b53 : wheelScaledBlock 100000000 1856 53 = 647986 := wheelScaledBlock_step b52 h1909
    have b54 : wheelScaledBlock 100000000 1856 54 = 647986 := wheelScaledBlock_step b53 h1910
    have b55 : wheelScaledBlock 100000000 1856 55 = 647986 := wheelScaledBlock_step b54 h1911
    have b56 : wheelScaledBlock 100000000 1856 56 = 647986 := wheelScaledBlock_step b55 h1912
    have b57 : wheelScaledBlock 100000000 1856 57 = 700287 := wheelScaledBlock_step b56 h1913
    have b58 : wheelScaledBlock 100000000 1856 58 = 700287 := wheelScaledBlock_step b57 h1914
    have b59 : wheelScaledBlock 100000000 1856 59 = 700287 := wheelScaledBlock_step b58 h1915
    have b60 : wheelScaledBlock 100000000 1856 60 = 700287 := wheelScaledBlock_step b59 h1916
    have b61 : wheelScaledBlock 100000000 1856 61 = 700287 := wheelScaledBlock_step b60 h1917
    have b62 : wheelScaledBlock 100000000 1856 62 = 700287 := wheelScaledBlock_step b61 h1918
    have b63 : wheelScaledBlock 100000000 1856 63 = 755842 := wheelScaledBlock_step b62 h1919
    have b64 : wheelScaledBlock 100000000 1856 64 = 755842 := wheelScaledBlock_step b63 h1920
    exact b64
  ·
    have h1921 : wheelScaledTerm 100000000 1921 = 55803 := by
      rw [wheelScaledTerm_of_factors _ _ [17,113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1922 : wheelScaledTerm 100000000 1922 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1923 : wheelScaledTerm 100000000 1923 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1924 : wheelScaledTerm 100000000 1924 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1925 : wheelScaledTerm 100000000 1925 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1926 : wheelScaledTerm 100000000 1926 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1927 : wheelScaledTerm 100000000 1927 = 54347 := by
      rw [wheelScaledTerm_of_factors _ _ [41,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1928 : wheelScaledTerm 100000000 1928 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1929 : wheelScaledTerm 100000000 1929 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1930 : wheelScaledTerm 100000000 1930 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1931 : wheelScaledTerm 100000000 1931 = 51813 := by
      rw [wheelScaledTerm_of_factors _ _ [1931] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1932 : wheelScaledTerm 100000000 1932 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1933 : wheelScaledTerm 100000000 1933 = 51759 := by
      rw [wheelScaledTerm_of_factors _ _ [1933] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1934 : wheelScaledTerm 100000000 1934 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1935 : wheelScaledTerm 100000000 1935 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1936 : wheelScaledTerm 100000000 1936 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1937 : wheelScaledTerm 100000000 1937 = 56306 := by
      rw [wheelScaledTerm_of_factors _ _ [13,149] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1938 : wheelScaledTerm 100000000 1938 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1939 : wheelScaledTerm 100000000 1939 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1940 : wheelScaledTerm 100000000 1940 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1941 : wheelScaledTerm 100000000 1941 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1942 : wheelScaledTerm 100000000 1942 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1943 : wheelScaledTerm 100000000 1943 = 54112 := by
      rw [wheelScaledTerm_of_factors _ _ [29,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1944 : wheelScaledTerm 100000000 1944 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1945 : wheelScaledTerm 100000000 1945 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1946 : wheelScaledTerm 100000000 1946 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1947 : wheelScaledTerm 100000000 1947 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1948 : wheelScaledTerm 100000000 1948 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1949 : wheelScaledTerm 100000000 1949 = 51334 := by
      rw [wheelScaledTerm_of_factors _ _ [1949] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1950 : wheelScaledTerm 100000000 1950 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1951 : wheelScaledTerm 100000000 1951 = 51282 := by
      rw [wheelScaledTerm_of_factors _ _ [1951] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1952 : wheelScaledTerm 100000000 1952 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1953 : wheelScaledTerm 100000000 1953 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1954 : wheelScaledTerm 100000000 1954 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1955 : wheelScaledTerm 100000000 1955 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1956 : wheelScaledTerm 100000000 1956 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1957 : wheelScaledTerm 100000000 1957 = 54466 := by
      rw [wheelScaledTerm_of_factors _ _ [19,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1958 : wheelScaledTerm 100000000 1958 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1959 : wheelScaledTerm 100000000 1959 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1960 : wheelScaledTerm 100000000 1960 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1961 : wheelScaledTerm 100000000 1961 = 53418 := by
      rw [wheelScaledTerm_of_factors _ _ [37,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1962 : wheelScaledTerm 100000000 1962 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1963 : wheelScaledTerm 100000000 1963 = 55555 := by
      rw [wheelScaledTerm_of_factors _ _ [13,151] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1964 : wheelScaledTerm 100000000 1964 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1965 : wheelScaledTerm 100000000 1965 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1966 : wheelScaledTerm 100000000 1966 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1967 : wheelScaledTerm 100000000 1967 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1968 : wheelScaledTerm 100000000 1968 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1969 : wheelScaledTerm 100000000 1969 = 56179 := by
      rw [wheelScaledTerm_of_factors _ _ [11,179] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1970 : wheelScaledTerm 100000000 1970 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1971 : wheelScaledTerm 100000000 1971 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1972 : wheelScaledTerm 100000000 1972 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1973 : wheelScaledTerm 100000000 1973 = 50709 := by
      rw [wheelScaledTerm_of_factors _ _ [1973] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1974 : wheelScaledTerm 100000000 1974 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1975 : wheelScaledTerm 100000000 1975 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1976 : wheelScaledTerm 100000000 1976 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1977 : wheelScaledTerm 100000000 1977 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1978 : wheelScaledTerm 100000000 1978 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1979 : wheelScaledTerm 100000000 1979 = 50556 := by
      rw [wheelScaledTerm_of_factors _ _ [1979] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1980 : wheelScaledTerm 100000000 1980 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1981 : wheelScaledTerm 100000000 1981 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1982 : wheelScaledTerm 100000000 1982 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1983 : wheelScaledTerm 100000000 1983 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1984 : wheelScaledTerm 100000000 1984 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1920 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1920 1 = 55803 := wheelScaledBlock_step b0 h1921
    have b2 : wheelScaledBlock 100000000 1920 2 = 55803 := wheelScaledBlock_step b1 h1922
    have b3 : wheelScaledBlock 100000000 1920 3 = 55803 := wheelScaledBlock_step b2 h1923
    have b4 : wheelScaledBlock 100000000 1920 4 = 55803 := wheelScaledBlock_step b3 h1924
    have b5 : wheelScaledBlock 100000000 1920 5 = 55803 := wheelScaledBlock_step b4 h1925
    have b6 : wheelScaledBlock 100000000 1920 6 = 55803 := wheelScaledBlock_step b5 h1926
    have b7 : wheelScaledBlock 100000000 1920 7 = 110150 := wheelScaledBlock_step b6 h1927
    have b8 : wheelScaledBlock 100000000 1920 8 = 110150 := wheelScaledBlock_step b7 h1928
    have b9 : wheelScaledBlock 100000000 1920 9 = 110150 := wheelScaledBlock_step b8 h1929
    have b10 : wheelScaledBlock 100000000 1920 10 = 110150 := wheelScaledBlock_step b9 h1930
    have b11 : wheelScaledBlock 100000000 1920 11 = 161963 := wheelScaledBlock_step b10 h1931
    have b12 : wheelScaledBlock 100000000 1920 12 = 161963 := wheelScaledBlock_step b11 h1932
    have b13 : wheelScaledBlock 100000000 1920 13 = 213722 := wheelScaledBlock_step b12 h1933
    have b14 : wheelScaledBlock 100000000 1920 14 = 213722 := wheelScaledBlock_step b13 h1934
    have b15 : wheelScaledBlock 100000000 1920 15 = 213722 := wheelScaledBlock_step b14 h1935
    have b16 : wheelScaledBlock 100000000 1920 16 = 213722 := wheelScaledBlock_step b15 h1936
    have b17 : wheelScaledBlock 100000000 1920 17 = 270028 := wheelScaledBlock_step b16 h1937
    have b18 : wheelScaledBlock 100000000 1920 18 = 270028 := wheelScaledBlock_step b17 h1938
    have b19 : wheelScaledBlock 100000000 1920 19 = 270028 := wheelScaledBlock_step b18 h1939
    have b20 : wheelScaledBlock 100000000 1920 20 = 270028 := wheelScaledBlock_step b19 h1940
    have b21 : wheelScaledBlock 100000000 1920 21 = 270028 := wheelScaledBlock_step b20 h1941
    have b22 : wheelScaledBlock 100000000 1920 22 = 270028 := wheelScaledBlock_step b21 h1942
    have b23 : wheelScaledBlock 100000000 1920 23 = 324140 := wheelScaledBlock_step b22 h1943
    have b24 : wheelScaledBlock 100000000 1920 24 = 324140 := wheelScaledBlock_step b23 h1944
    have b25 : wheelScaledBlock 100000000 1920 25 = 324140 := wheelScaledBlock_step b24 h1945
    have b26 : wheelScaledBlock 100000000 1920 26 = 324140 := wheelScaledBlock_step b25 h1946
    have b27 : wheelScaledBlock 100000000 1920 27 = 324140 := wheelScaledBlock_step b26 h1947
    have b28 : wheelScaledBlock 100000000 1920 28 = 324140 := wheelScaledBlock_step b27 h1948
    have b29 : wheelScaledBlock 100000000 1920 29 = 375474 := wheelScaledBlock_step b28 h1949
    have b30 : wheelScaledBlock 100000000 1920 30 = 375474 := wheelScaledBlock_step b29 h1950
    have b31 : wheelScaledBlock 100000000 1920 31 = 426756 := wheelScaledBlock_step b30 h1951
    have b32 : wheelScaledBlock 100000000 1920 32 = 426756 := wheelScaledBlock_step b31 h1952
    have b33 : wheelScaledBlock 100000000 1920 33 = 426756 := wheelScaledBlock_step b32 h1953
    have b34 : wheelScaledBlock 100000000 1920 34 = 426756 := wheelScaledBlock_step b33 h1954
    have b35 : wheelScaledBlock 100000000 1920 35 = 426756 := wheelScaledBlock_step b34 h1955
    have b36 : wheelScaledBlock 100000000 1920 36 = 426756 := wheelScaledBlock_step b35 h1956
    have b37 : wheelScaledBlock 100000000 1920 37 = 481222 := wheelScaledBlock_step b36 h1957
    have b38 : wheelScaledBlock 100000000 1920 38 = 481222 := wheelScaledBlock_step b37 h1958
    have b39 : wheelScaledBlock 100000000 1920 39 = 481222 := wheelScaledBlock_step b38 h1959
    have b40 : wheelScaledBlock 100000000 1920 40 = 481222 := wheelScaledBlock_step b39 h1960
    have b41 : wheelScaledBlock 100000000 1920 41 = 534640 := wheelScaledBlock_step b40 h1961
    have b42 : wheelScaledBlock 100000000 1920 42 = 534640 := wheelScaledBlock_step b41 h1962
    have b43 : wheelScaledBlock 100000000 1920 43 = 590195 := wheelScaledBlock_step b42 h1963
    have b44 : wheelScaledBlock 100000000 1920 44 = 590195 := wheelScaledBlock_step b43 h1964
    have b45 : wheelScaledBlock 100000000 1920 45 = 590195 := wheelScaledBlock_step b44 h1965
    have b46 : wheelScaledBlock 100000000 1920 46 = 590195 := wheelScaledBlock_step b45 h1966
    have b47 : wheelScaledBlock 100000000 1920 47 = 590195 := wheelScaledBlock_step b46 h1967
    have b48 : wheelScaledBlock 100000000 1920 48 = 590195 := wheelScaledBlock_step b47 h1968
    have b49 : wheelScaledBlock 100000000 1920 49 = 646374 := wheelScaledBlock_step b48 h1969
    have b50 : wheelScaledBlock 100000000 1920 50 = 646374 := wheelScaledBlock_step b49 h1970
    have b51 : wheelScaledBlock 100000000 1920 51 = 646374 := wheelScaledBlock_step b50 h1971
    have b52 : wheelScaledBlock 100000000 1920 52 = 646374 := wheelScaledBlock_step b51 h1972
    have b53 : wheelScaledBlock 100000000 1920 53 = 697083 := wheelScaledBlock_step b52 h1973
    have b54 : wheelScaledBlock 100000000 1920 54 = 697083 := wheelScaledBlock_step b53 h1974
    have b55 : wheelScaledBlock 100000000 1920 55 = 697083 := wheelScaledBlock_step b54 h1975
    have b56 : wheelScaledBlock 100000000 1920 56 = 697083 := wheelScaledBlock_step b55 h1976
    have b57 : wheelScaledBlock 100000000 1920 57 = 697083 := wheelScaledBlock_step b56 h1977
    have b58 : wheelScaledBlock 100000000 1920 58 = 697083 := wheelScaledBlock_step b57 h1978
    have b59 : wheelScaledBlock 100000000 1920 59 = 747639 := wheelScaledBlock_step b58 h1979
    have b60 : wheelScaledBlock 100000000 1920 60 = 747639 := wheelScaledBlock_step b59 h1980
    have b61 : wheelScaledBlock 100000000 1920 61 = 747639 := wheelScaledBlock_step b60 h1981
    have b62 : wheelScaledBlock 100000000 1920 62 = 747639 := wheelScaledBlock_step b61 h1982
    have b63 : wheelScaledBlock 100000000 1920 63 = 747639 := wheelScaledBlock_step b62 h1983
    have b64 : wheelScaledBlock 100000000 1920 64 = 747639 := wheelScaledBlock_step b63 h1984
    exact b64
  ·
    have h1985 : wheelScaledTerm 100000000 1985 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1986 : wheelScaledTerm 100000000 1986 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1987 : wheelScaledTerm 100000000 1987 = 50352 := by
      rw [wheelScaledTerm_of_factors _ _ [1987] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1988 : wheelScaledTerm 100000000 1988 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1989 : wheelScaledTerm 100000000 1989 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1990 : wheelScaledTerm 100000000 1990 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1991 : wheelScaledTerm 100000000 1991 = 55555 := by
      rw [wheelScaledTerm_of_factors _ _ [11,181] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1992 : wheelScaledTerm 100000000 1992 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1993 : wheelScaledTerm 100000000 1993 = 50200 := by
      rw [wheelScaledTerm_of_factors _ _ [1993] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1994 : wheelScaledTerm 100000000 1994 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1995 : wheelScaledTerm 100000000 1995 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1996 : wheelScaledTerm 100000000 1996 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1997 : wheelScaledTerm 100000000 1997 = 50100 := by
      rw [wheelScaledTerm_of_factors _ _ [1997] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1998 : wheelScaledTerm 100000000 1998 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1999 : wheelScaledTerm 100000000 1999 = 50050 := by
      rw [wheelScaledTerm_of_factors _ _ [1999] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2000 : wheelScaledTerm 100000000 2000 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2001 : wheelScaledTerm 100000000 2001 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2002 : wheelScaledTerm 100000000 2002 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2003 : wheelScaledTerm 100000000 2003 = 49950 := by
      rw [wheelScaledTerm_of_factors _ _ [2003] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2004 : wheelScaledTerm 100000000 2004 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2005 : wheelScaledTerm 100000000 2005 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2006 : wheelScaledTerm 100000000 2006 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2007 : wheelScaledTerm 100000000 2007 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2008 : wheelScaledTerm 100000000 2008 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2009 : wheelScaledTerm 100000000 2009 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2010 : wheelScaledTerm 100000000 2010 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2011 : wheelScaledTerm 100000000 2011 = 49751 := by
      rw [wheelScaledTerm_of_factors _ _ [2011] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2012 : wheelScaledTerm 100000000 2012 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2013 : wheelScaledTerm 100000000 2013 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2014 : wheelScaledTerm 100000000 2014 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2015 : wheelScaledTerm 100000000 2015 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2016 : wheelScaledTerm 100000000 2016 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2017 : wheelScaledTerm 100000000 2017 = 49603 := by
      rw [wheelScaledTerm_of_factors _ _ [2017] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2018 : wheelScaledTerm 100000000 2018 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2019 : wheelScaledTerm 100000000 2019 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2020 : wheelScaledTerm 100000000 2020 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2021 : wheelScaledTerm 100000000 2021 = 51759 := by
      rw [wheelScaledTerm_of_factors _ _ [43,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2022 : wheelScaledTerm 100000000 2022 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2023 : wheelScaledTerm 100000000 2023 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2024 : wheelScaledTerm 100000000 2024 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2025 : wheelScaledTerm 100000000 2025 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2026 : wheelScaledTerm 100000000 2026 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2027 : wheelScaledTerm 100000000 2027 = 49358 := by
      rw [wheelScaledTerm_of_factors _ _ [2027] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2028 : wheelScaledTerm 100000000 2028 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2029 : wheelScaledTerm 100000000 2029 = 49309 := by
      rw [wheelScaledTerm_of_factors _ _ [2029] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2030 : wheelScaledTerm 100000000 2030 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2031 : wheelScaledTerm 100000000 2031 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2032 : wheelScaledTerm 100000000 2032 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2033 : wheelScaledTerm 100000000 2033 = 52410 := by
      rw [wheelScaledTerm_of_factors _ _ [19,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2034 : wheelScaledTerm 100000000 2034 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2035 : wheelScaledTerm 100000000 2035 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2036 : wheelScaledTerm 100000000 2036 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2037 : wheelScaledTerm 100000000 2037 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2038 : wheelScaledTerm 100000000 2038 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2039 : wheelScaledTerm 100000000 2039 = 49067 := by
      rw [wheelScaledTerm_of_factors _ _ [2039] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2040 : wheelScaledTerm 100000000 2040 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2041 : wheelScaledTerm 100000000 2041 = 53418 := by
      rw [wheelScaledTerm_of_factors _ _ [13,157] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2042 : wheelScaledTerm 100000000 2042 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2043 : wheelScaledTerm 100000000 2043 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2044 : wheelScaledTerm 100000000 2044 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2045 : wheelScaledTerm 100000000 2045 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2046 : wheelScaledTerm 100000000 2046 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2047 : wheelScaledTerm 100000000 2047 = 51652 := by
      rw [wheelScaledTerm_of_factors _ _ [23,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2048 : wheelScaledTerm 100000000 2048 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1984 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1984 1 = 0 := wheelScaledBlock_step b0 h1985
    have b2 : wheelScaledBlock 100000000 1984 2 = 0 := wheelScaledBlock_step b1 h1986
    have b3 : wheelScaledBlock 100000000 1984 3 = 50352 := wheelScaledBlock_step b2 h1987
    have b4 : wheelScaledBlock 100000000 1984 4 = 50352 := wheelScaledBlock_step b3 h1988
    have b5 : wheelScaledBlock 100000000 1984 5 = 50352 := wheelScaledBlock_step b4 h1989
    have b6 : wheelScaledBlock 100000000 1984 6 = 50352 := wheelScaledBlock_step b5 h1990
    have b7 : wheelScaledBlock 100000000 1984 7 = 105907 := wheelScaledBlock_step b6 h1991
    have b8 : wheelScaledBlock 100000000 1984 8 = 105907 := wheelScaledBlock_step b7 h1992
    have b9 : wheelScaledBlock 100000000 1984 9 = 156107 := wheelScaledBlock_step b8 h1993
    have b10 : wheelScaledBlock 100000000 1984 10 = 156107 := wheelScaledBlock_step b9 h1994
    have b11 : wheelScaledBlock 100000000 1984 11 = 156107 := wheelScaledBlock_step b10 h1995
    have b12 : wheelScaledBlock 100000000 1984 12 = 156107 := wheelScaledBlock_step b11 h1996
    have b13 : wheelScaledBlock 100000000 1984 13 = 206207 := wheelScaledBlock_step b12 h1997
    have b14 : wheelScaledBlock 100000000 1984 14 = 206207 := wheelScaledBlock_step b13 h1998
    have b15 : wheelScaledBlock 100000000 1984 15 = 256257 := wheelScaledBlock_step b14 h1999
    have b16 : wheelScaledBlock 100000000 1984 16 = 256257 := wheelScaledBlock_step b15 h2000
    have b17 : wheelScaledBlock 100000000 1984 17 = 256257 := wheelScaledBlock_step b16 h2001
    have b18 : wheelScaledBlock 100000000 1984 18 = 256257 := wheelScaledBlock_step b17 h2002
    have b19 : wheelScaledBlock 100000000 1984 19 = 306207 := wheelScaledBlock_step b18 h2003
    have b20 : wheelScaledBlock 100000000 1984 20 = 306207 := wheelScaledBlock_step b19 h2004
    have b21 : wheelScaledBlock 100000000 1984 21 = 306207 := wheelScaledBlock_step b20 h2005
    have b22 : wheelScaledBlock 100000000 1984 22 = 306207 := wheelScaledBlock_step b21 h2006
    have b23 : wheelScaledBlock 100000000 1984 23 = 306207 := wheelScaledBlock_step b22 h2007
    have b24 : wheelScaledBlock 100000000 1984 24 = 306207 := wheelScaledBlock_step b23 h2008
    have b25 : wheelScaledBlock 100000000 1984 25 = 306207 := wheelScaledBlock_step b24 h2009
    have b26 : wheelScaledBlock 100000000 1984 26 = 306207 := wheelScaledBlock_step b25 h2010
    have b27 : wheelScaledBlock 100000000 1984 27 = 355958 := wheelScaledBlock_step b26 h2011
    have b28 : wheelScaledBlock 100000000 1984 28 = 355958 := wheelScaledBlock_step b27 h2012
    have b29 : wheelScaledBlock 100000000 1984 29 = 355958 := wheelScaledBlock_step b28 h2013
    have b30 : wheelScaledBlock 100000000 1984 30 = 355958 := wheelScaledBlock_step b29 h2014
    have b31 : wheelScaledBlock 100000000 1984 31 = 355958 := wheelScaledBlock_step b30 h2015
    have b32 : wheelScaledBlock 100000000 1984 32 = 355958 := wheelScaledBlock_step b31 h2016
    have b33 : wheelScaledBlock 100000000 1984 33 = 405561 := wheelScaledBlock_step b32 h2017
    have b34 : wheelScaledBlock 100000000 1984 34 = 405561 := wheelScaledBlock_step b33 h2018
    have b35 : wheelScaledBlock 100000000 1984 35 = 405561 := wheelScaledBlock_step b34 h2019
    have b36 : wheelScaledBlock 100000000 1984 36 = 405561 := wheelScaledBlock_step b35 h2020
    have b37 : wheelScaledBlock 100000000 1984 37 = 457320 := wheelScaledBlock_step b36 h2021
    have b38 : wheelScaledBlock 100000000 1984 38 = 457320 := wheelScaledBlock_step b37 h2022
    have b39 : wheelScaledBlock 100000000 1984 39 = 457320 := wheelScaledBlock_step b38 h2023
    have b40 : wheelScaledBlock 100000000 1984 40 = 457320 := wheelScaledBlock_step b39 h2024
    have b41 : wheelScaledBlock 100000000 1984 41 = 457320 := wheelScaledBlock_step b40 h2025
    have b42 : wheelScaledBlock 100000000 1984 42 = 457320 := wheelScaledBlock_step b41 h2026
    have b43 : wheelScaledBlock 100000000 1984 43 = 506678 := wheelScaledBlock_step b42 h2027
    have b44 : wheelScaledBlock 100000000 1984 44 = 506678 := wheelScaledBlock_step b43 h2028
    have b45 : wheelScaledBlock 100000000 1984 45 = 555987 := wheelScaledBlock_step b44 h2029
    have b46 : wheelScaledBlock 100000000 1984 46 = 555987 := wheelScaledBlock_step b45 h2030
    have b47 : wheelScaledBlock 100000000 1984 47 = 555987 := wheelScaledBlock_step b46 h2031
    have b48 : wheelScaledBlock 100000000 1984 48 = 555987 := wheelScaledBlock_step b47 h2032
    have b49 : wheelScaledBlock 100000000 1984 49 = 608397 := wheelScaledBlock_step b48 h2033
    have b50 : wheelScaledBlock 100000000 1984 50 = 608397 := wheelScaledBlock_step b49 h2034
    have b51 : wheelScaledBlock 100000000 1984 51 = 608397 := wheelScaledBlock_step b50 h2035
    have b52 : wheelScaledBlock 100000000 1984 52 = 608397 := wheelScaledBlock_step b51 h2036
    have b53 : wheelScaledBlock 100000000 1984 53 = 608397 := wheelScaledBlock_step b52 h2037
    have b54 : wheelScaledBlock 100000000 1984 54 = 608397 := wheelScaledBlock_step b53 h2038
    have b55 : wheelScaledBlock 100000000 1984 55 = 657464 := wheelScaledBlock_step b54 h2039
    have b56 : wheelScaledBlock 100000000 1984 56 = 657464 := wheelScaledBlock_step b55 h2040
    have b57 : wheelScaledBlock 100000000 1984 57 = 710882 := wheelScaledBlock_step b56 h2041
    have b58 : wheelScaledBlock 100000000 1984 58 = 710882 := wheelScaledBlock_step b57 h2042
    have b59 : wheelScaledBlock 100000000 1984 59 = 710882 := wheelScaledBlock_step b58 h2043
    have b60 : wheelScaledBlock 100000000 1984 60 = 710882 := wheelScaledBlock_step b59 h2044
    have b61 : wheelScaledBlock 100000000 1984 61 = 710882 := wheelScaledBlock_step b60 h2045
    have b62 : wheelScaledBlock 100000000 1984 62 = 710882 := wheelScaledBlock_step b61 h2046
    have b63 : wheelScaledBlock 100000000 1984 63 = 762534 := wheelScaledBlock_step b62 h2047
    have b64 : wheelScaledBlock 100000000 1984 64 = 762534 := wheelScaledBlock_step b63 h2048
    exact b64

end Subcubic.Wheel210.Finite
