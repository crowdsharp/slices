import Subcubic.UpsilonPrefixPart08

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_10 :
    upsilonUpperBlock 100000000 1600 32 = 1663754856 ∧
    upsilonUpperBlock 100000000 1632 32 = 2377416691 ∧
    upsilonUpperBlock 100000000 1664 12 = 535413161 ∧
    upsilonUpperBlock 100000000 1676 20 = 1361726416 ∧
    upsilonUpperBlock 100000000 1696 32 = 1559578656 ∧
    upsilonUpperBlock 100000000 1728 32 = 2057488275 ∧
    upsilonUpperBlock 100000000 1760 32 = 2153338364 ∧
    upsilonUpperBlock 100000000 1792 32 = 1653889725 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1601 : upsilonUpperTerm 100000000 1601 = 100125001 := by
      rw [upsilonUpperTerm_of_factors _ _ [1601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1602 : upsilonUpperTerm 100000000 1602 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1603 : upsilonUpperTerm 100000000 1603 = 134502924 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1604 : upsilonUpperTerm 100000000 1604 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1605 : upsilonUpperTerm 100000000 1605 = 305660378 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1606 : upsilonUpperTerm 100000000 1606 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1607 : upsilonUpperTerm 100000000 1607 = 100124534 := by
      rw [upsilonUpperTerm_of_factors _ _ [1607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1608 : upsilonUpperTerm 100000000 1608 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1609 : upsilonUpperTerm 100000000 1609 = 100124379 := by
      rw [upsilonUpperTerm_of_factors _ _ [1609] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1610 : upsilonUpperTerm 100000000 1610 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1611 : upsilonUpperTerm 100000000 1611 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1612 : upsilonUpperTerm 100000000 1612 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1613 : upsilonUpperTerm 100000000 1613 = 100124070 := by
      rw [upsilonUpperTerm_of_factors _ _ [1613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1614 : upsilonUpperTerm 100000000 1614 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1615 : upsilonUpperTerm 100000000 1615 = 187500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1616 : upsilonUpperTerm 100000000 1616 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1617 : upsilonUpperTerm 100000000 1617 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1618 : upsilonUpperTerm 100000000 1618 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1619 : upsilonUpperTerm 100000000 1619 = 100123610 := by
      rw [upsilonUpperTerm_of_factors _ _ [1619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1620 : upsilonUpperTerm 100000000 1620 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1621 : upsilonUpperTerm 100000000 1621 = 100123457 := by
      rw [upsilonUpperTerm_of_factors _ _ [1621] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1622 : upsilonUpperTerm 100000000 1622 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1623 : upsilonUpperTerm 100000000 1623 = 200740741 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1624 : upsilonUpperTerm 100000000 1624 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1625 : upsilonUpperTerm 100000000 1625 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1626 : upsilonUpperTerm 100000000 1626 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1627 : upsilonUpperTerm 100000000 1627 = 100123002 := by
      rw [upsilonUpperTerm_of_factors _ _ [1627] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1628 : upsilonUpperTerm 100000000 1628 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1629 : upsilonUpperTerm 100000000 1629 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1630 : upsilonUpperTerm 100000000 1630 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1631 : upsilonUpperTerm 100000000 1631 = 134482759 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1632 : upsilonUpperTerm 100000000 1632 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1600 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1600 1 = 100125001 := upsilonUpperBlock_step b0 h1601
    have b2 : upsilonUpperBlock 100000000 1600 2 = 100125001 := upsilonUpperBlock_step b1 h1602
    have b3 : upsilonUpperBlock 100000000 1600 3 = 234627925 := upsilonUpperBlock_step b2 h1603
    have b4 : upsilonUpperBlock 100000000 1600 4 = 234627925 := upsilonUpperBlock_step b3 h1604
    have b5 : upsilonUpperBlock 100000000 1600 5 = 540288303 := upsilonUpperBlock_step b4 h1605
    have b6 : upsilonUpperBlock 100000000 1600 6 = 540288303 := upsilonUpperBlock_step b5 h1606
    have b7 : upsilonUpperBlock 100000000 1600 7 = 640412837 := upsilonUpperBlock_step b6 h1607
    have b8 : upsilonUpperBlock 100000000 1600 8 = 640412837 := upsilonUpperBlock_step b7 h1608
    have b9 : upsilonUpperBlock 100000000 1600 9 = 740537216 := upsilonUpperBlock_step b8 h1609
    have b10 : upsilonUpperBlock 100000000 1600 10 = 740537216 := upsilonUpperBlock_step b9 h1610
    have b11 : upsilonUpperBlock 100000000 1600 11 = 740537216 := upsilonUpperBlock_step b10 h1611
    have b12 : upsilonUpperBlock 100000000 1600 12 = 740537216 := upsilonUpperBlock_step b11 h1612
    have b13 : upsilonUpperBlock 100000000 1600 13 = 840661286 := upsilonUpperBlock_step b12 h1613
    have b14 : upsilonUpperBlock 100000000 1600 14 = 840661286 := upsilonUpperBlock_step b13 h1614
    have b15 : upsilonUpperBlock 100000000 1600 15 = 1028161287 := upsilonUpperBlock_step b14 h1615
    have b16 : upsilonUpperBlock 100000000 1600 16 = 1028161287 := upsilonUpperBlock_step b15 h1616
    have b17 : upsilonUpperBlock 100000000 1600 17 = 1028161287 := upsilonUpperBlock_step b16 h1617
    have b18 : upsilonUpperBlock 100000000 1600 18 = 1028161287 := upsilonUpperBlock_step b17 h1618
    have b19 : upsilonUpperBlock 100000000 1600 19 = 1128284897 := upsilonUpperBlock_step b18 h1619
    have b20 : upsilonUpperBlock 100000000 1600 20 = 1128284897 := upsilonUpperBlock_step b19 h1620
    have b21 : upsilonUpperBlock 100000000 1600 21 = 1228408354 := upsilonUpperBlock_step b20 h1621
    have b22 : upsilonUpperBlock 100000000 1600 22 = 1228408354 := upsilonUpperBlock_step b21 h1622
    have b23 : upsilonUpperBlock 100000000 1600 23 = 1429149095 := upsilonUpperBlock_step b22 h1623
    have b24 : upsilonUpperBlock 100000000 1600 24 = 1429149095 := upsilonUpperBlock_step b23 h1624
    have b25 : upsilonUpperBlock 100000000 1600 25 = 1429149095 := upsilonUpperBlock_step b24 h1625
    have b26 : upsilonUpperBlock 100000000 1600 26 = 1429149095 := upsilonUpperBlock_step b25 h1626
    have b27 : upsilonUpperBlock 100000000 1600 27 = 1529272097 := upsilonUpperBlock_step b26 h1627
    have b28 : upsilonUpperBlock 100000000 1600 28 = 1529272097 := upsilonUpperBlock_step b27 h1628
    have b29 : upsilonUpperBlock 100000000 1600 29 = 1529272097 := upsilonUpperBlock_step b28 h1629
    have b30 : upsilonUpperBlock 100000000 1600 30 = 1529272097 := upsilonUpperBlock_step b29 h1630
    have b31 : upsilonUpperBlock 100000000 1600 31 = 1663754856 := upsilonUpperBlock_step b30 h1631
    have b32 : upsilonUpperBlock 100000000 1600 32 = 1663754856 := upsilonUpperBlock_step b31 h1632
    exact b32
  ·
    have h1633 : upsilonUpperTerm 100000000 1633 = 112207793 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1634 : upsilonUpperTerm 100000000 1634 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1635 : upsilonUpperTerm 100000000 1635 = 305555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1636 : upsilonUpperTerm 100000000 1636 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1637 : upsilonUpperTerm 100000000 1637 = 100122250 := by
      rw [upsilonUpperTerm_of_factors _ _ [1637] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1638 : upsilonUpperTerm 100000000 1638 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1639 : upsilonUpperTerm 100000000 1639 = 121621622 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1640 : upsilonUpperTerm 100000000 1640 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1641 : upsilonUpperTerm 100000000 1641 = 200732601 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1642 : upsilonUpperTerm 100000000 1642 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1643 : upsilonUpperTerm 100000000 1643 = 110769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1644 : upsilonUpperTerm 100000000 1644 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1645 : upsilonUpperTerm 100000000 1645 = 208695653 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1646 : upsilonUpperTerm 100000000 1646 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1647 : upsilonUpperTerm 100000000 1647 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1648 : upsilonUpperTerm 100000000 1648 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1649 : upsilonUpperTerm 100000000 1649 = 114843751 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1650 : upsilonUpperTerm 100000000 1650 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1651 : upsilonUpperTerm 100000000 1651 = 118518519 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1652 : upsilonUpperTerm 100000000 1652 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1653 : upsilonUpperTerm 100000000 1653 = 238095239 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1654 : upsilonUpperTerm 100000000 1654 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1655 : upsilonUpperTerm 100000000 1655 = 150909091 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1656 : upsilonUpperTerm 100000000 1656 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1657 : upsilonUpperTerm 100000000 1657 = 100120773 := by
      rw [upsilonUpperTerm_of_factors _ _ [1657] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1658 : upsilonUpperTerm 100000000 1658 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1659 : upsilonUpperTerm 100000000 1659 = 273504274 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1660 : upsilonUpperTerm 100000000 1660 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1661 : upsilonUpperTerm 100000000 1661 = 121600001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1662 : upsilonUpperTerm 100000000 1662 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1663 : upsilonUpperTerm 100000000 1663 = 100120337 := by
      rw [upsilonUpperTerm_of_factors _ _ [1663] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1664 : upsilonUpperTerm 100000000 1664 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1632 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1632 1 = 112207793 := upsilonUpperBlock_step b0 h1633
    have b2 : upsilonUpperBlock 100000000 1632 2 = 112207793 := upsilonUpperBlock_step b1 h1634
    have b3 : upsilonUpperBlock 100000000 1632 3 = 417763349 := upsilonUpperBlock_step b2 h1635
    have b4 : upsilonUpperBlock 100000000 1632 4 = 417763349 := upsilonUpperBlock_step b3 h1636
    have b5 : upsilonUpperBlock 100000000 1632 5 = 517885599 := upsilonUpperBlock_step b4 h1637
    have b6 : upsilonUpperBlock 100000000 1632 6 = 517885599 := upsilonUpperBlock_step b5 h1638
    have b7 : upsilonUpperBlock 100000000 1632 7 = 639507221 := upsilonUpperBlock_step b6 h1639
    have b8 : upsilonUpperBlock 100000000 1632 8 = 639507221 := upsilonUpperBlock_step b7 h1640
    have b9 : upsilonUpperBlock 100000000 1632 9 = 840239822 := upsilonUpperBlock_step b8 h1641
    have b10 : upsilonUpperBlock 100000000 1632 10 = 840239822 := upsilonUpperBlock_step b9 h1642
    have b11 : upsilonUpperBlock 100000000 1632 11 = 951009053 := upsilonUpperBlock_step b10 h1643
    have b12 : upsilonUpperBlock 100000000 1632 12 = 951009053 := upsilonUpperBlock_step b11 h1644
    have b13 : upsilonUpperBlock 100000000 1632 13 = 1159704706 := upsilonUpperBlock_step b12 h1645
    have b14 : upsilonUpperBlock 100000000 1632 14 = 1159704706 := upsilonUpperBlock_step b13 h1646
    have b15 : upsilonUpperBlock 100000000 1632 15 = 1159704706 := upsilonUpperBlock_step b14 h1647
    have b16 : upsilonUpperBlock 100000000 1632 16 = 1159704706 := upsilonUpperBlock_step b15 h1648
    have b17 : upsilonUpperBlock 100000000 1632 17 = 1274548457 := upsilonUpperBlock_step b16 h1649
    have b18 : upsilonUpperBlock 100000000 1632 18 = 1274548457 := upsilonUpperBlock_step b17 h1650
    have b19 : upsilonUpperBlock 100000000 1632 19 = 1393066976 := upsilonUpperBlock_step b18 h1651
    have b20 : upsilonUpperBlock 100000000 1632 20 = 1393066976 := upsilonUpperBlock_step b19 h1652
    have b21 : upsilonUpperBlock 100000000 1632 21 = 1631162215 := upsilonUpperBlock_step b20 h1653
    have b22 : upsilonUpperBlock 100000000 1632 22 = 1631162215 := upsilonUpperBlock_step b21 h1654
    have b23 : upsilonUpperBlock 100000000 1632 23 = 1782071306 := upsilonUpperBlock_step b22 h1655
    have b24 : upsilonUpperBlock 100000000 1632 24 = 1782071306 := upsilonUpperBlock_step b23 h1656
    have b25 : upsilonUpperBlock 100000000 1632 25 = 1882192079 := upsilonUpperBlock_step b24 h1657
    have b26 : upsilonUpperBlock 100000000 1632 26 = 1882192079 := upsilonUpperBlock_step b25 h1658
    have b27 : upsilonUpperBlock 100000000 1632 27 = 2155696353 := upsilonUpperBlock_step b26 h1659
    have b28 : upsilonUpperBlock 100000000 1632 28 = 2155696353 := upsilonUpperBlock_step b27 h1660
    have b29 : upsilonUpperBlock 100000000 1632 29 = 2277296354 := upsilonUpperBlock_step b28 h1661
    have b30 : upsilonUpperBlock 100000000 1632 30 = 2277296354 := upsilonUpperBlock_step b29 h1662
    have b31 : upsilonUpperBlock 100000000 1632 31 = 2377416691 := upsilonUpperBlock_step b30 h1663
    have b32 : upsilonUpperBlock 100000000 1632 32 = 2377416691 := upsilonUpperBlock_step b31 h1664
    exact b32
  ·
    have h1665 : upsilonUpperTerm 100000000 1665 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1666 : upsilonUpperTerm 100000000 1666 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1667 : upsilonUpperTerm 100000000 1667 = 100120049 := by
      rw [upsilonUpperTerm_of_factors _ _ [1667] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1668 : upsilonUpperTerm 100000000 1668 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1669 : upsilonUpperTerm 100000000 1669 = 100119905 := by
      rw [upsilonUpperTerm_of_factors _ _ [1669] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1670 : upsilonUpperTerm 100000000 1670 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1671 : upsilonUpperTerm 100000000 1671 = 200719425 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1672 : upsilonUpperTerm 100000000 1672 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1673 : upsilonUpperTerm 100000000 1673 = 134453782 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1674 : upsilonUpperTerm 100000000 1674 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1675 : upsilonUpperTerm 100000000 1675 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1676 : upsilonUpperTerm 100000000 1676 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1664 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1664 1 = 0 := upsilonUpperBlock_step b0 h1665
    have b2 : upsilonUpperBlock 100000000 1664 2 = 0 := upsilonUpperBlock_step b1 h1666
    have b3 : upsilonUpperBlock 100000000 1664 3 = 100120049 := upsilonUpperBlock_step b2 h1667
    have b4 : upsilonUpperBlock 100000000 1664 4 = 100120049 := upsilonUpperBlock_step b3 h1668
    have b5 : upsilonUpperBlock 100000000 1664 5 = 200239954 := upsilonUpperBlock_step b4 h1669
    have b6 : upsilonUpperBlock 100000000 1664 6 = 200239954 := upsilonUpperBlock_step b5 h1670
    have b7 : upsilonUpperBlock 100000000 1664 7 = 400959379 := upsilonUpperBlock_step b6 h1671
    have b8 : upsilonUpperBlock 100000000 1664 8 = 400959379 := upsilonUpperBlock_step b7 h1672
    have b9 : upsilonUpperBlock 100000000 1664 9 = 535413161 := upsilonUpperBlock_step b8 h1673
    have b10 : upsilonUpperBlock 100000000 1664 10 = 535413161 := upsilonUpperBlock_step b9 h1674
    have b11 : upsilonUpperBlock 100000000 1664 11 = 535413161 := upsilonUpperBlock_step b10 h1675
    have b12 : upsilonUpperBlock 100000000 1664 12 = 535413161 := upsilonUpperBlock_step b11 h1676
    exact b12
  ·
    have h1677 : upsilonUpperTerm 100000000 1677 = 244444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1678 : upsilonUpperTerm 100000000 1678 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1679 : upsilonUpperTerm 100000000 1679 = 112121213 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1680 : upsilonUpperTerm 100000000 1680 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1681 : upsilonUpperTerm 100000000 1681 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1682 : upsilonUpperTerm 100000000 1682 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1683 : upsilonUpperTerm 100000000 1683 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1684 : upsilonUpperTerm 100000000 1684 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1685 : upsilonUpperTerm 100000000 1685 = 150892858 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1686 : upsilonUpperTerm 100000000 1686 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1687 : upsilonUpperTerm 100000000 1687 = 134444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1688 : upsilonUpperTerm 100000000 1688 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1689 : upsilonUpperTerm 100000000 1689 = 200711744 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1690 : upsilonUpperTerm 100000000 1690 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1691 : upsilonUpperTerm 100000000 1691 = 113636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1692 : upsilonUpperTerm 100000000 1692 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1693 : upsilonUpperTerm 100000000 1693 = 100118204 := by
      rw [upsilonUpperTerm_of_factors _ _ [1693] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1694 : upsilonUpperTerm 100000000 1694 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1695 : upsilonUpperTerm 100000000 1695 = 305357143 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1696 : upsilonUpperTerm 100000000 1696 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1676 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1676 1 = 244444445 := upsilonUpperBlock_step b0 h1677
    have b2 : upsilonUpperBlock 100000000 1676 2 = 244444445 := upsilonUpperBlock_step b1 h1678
    have b3 : upsilonUpperBlock 100000000 1676 3 = 356565658 := upsilonUpperBlock_step b2 h1679
    have b4 : upsilonUpperBlock 100000000 1676 4 = 356565658 := upsilonUpperBlock_step b3 h1680
    have b5 : upsilonUpperBlock 100000000 1676 5 = 356565658 := upsilonUpperBlock_step b4 h1681
    have b6 : upsilonUpperBlock 100000000 1676 6 = 356565658 := upsilonUpperBlock_step b5 h1682
    have b7 : upsilonUpperBlock 100000000 1676 7 = 356565658 := upsilonUpperBlock_step b6 h1683
    have b8 : upsilonUpperBlock 100000000 1676 8 = 356565658 := upsilonUpperBlock_step b7 h1684
    have b9 : upsilonUpperBlock 100000000 1676 9 = 507458516 := upsilonUpperBlock_step b8 h1685
    have b10 : upsilonUpperBlock 100000000 1676 10 = 507458516 := upsilonUpperBlock_step b9 h1686
    have b11 : upsilonUpperBlock 100000000 1676 11 = 641902961 := upsilonUpperBlock_step b10 h1687
    have b12 : upsilonUpperBlock 100000000 1676 12 = 641902961 := upsilonUpperBlock_step b11 h1688
    have b13 : upsilonUpperBlock 100000000 1676 13 = 842614705 := upsilonUpperBlock_step b12 h1689
    have b14 : upsilonUpperBlock 100000000 1676 14 = 842614705 := upsilonUpperBlock_step b13 h1690
    have b15 : upsilonUpperBlock 100000000 1676 15 = 956251069 := upsilonUpperBlock_step b14 h1691
    have b16 : upsilonUpperBlock 100000000 1676 16 = 956251069 := upsilonUpperBlock_step b15 h1692
    have b17 : upsilonUpperBlock 100000000 1676 17 = 1056369273 := upsilonUpperBlock_step b16 h1693
    have b18 : upsilonUpperBlock 100000000 1676 18 = 1056369273 := upsilonUpperBlock_step b17 h1694
    have b19 : upsilonUpperBlock 100000000 1676 19 = 1361726416 := upsilonUpperBlock_step b18 h1695
    have b20 : upsilonUpperBlock 100000000 1676 20 = 1361726416 := upsilonUpperBlock_step b19 h1696
    exact b20
  ·
    have h1697 : upsilonUpperTerm 100000000 1697 = 100117925 := by
      rw [upsilonUpperTerm_of_factors _ _ [1697] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1698 : upsilonUpperTerm 100000000 1698 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1699 : upsilonUpperTerm 100000000 1699 = 100117786 := by
      rw [upsilonUpperTerm_of_factors _ _ [1699] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1700 : upsilonUpperTerm 100000000 1700 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1701 : upsilonUpperTerm 100000000 1701 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1702 : upsilonUpperTerm 100000000 1702 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1703 : upsilonUpperTerm 100000000 1703 = 118461539 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1704 : upsilonUpperTerm 100000000 1704 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1705 : upsilonUpperTerm 100000000 1705 = 192000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1706 : upsilonUpperTerm 100000000 1706 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1707 : upsilonUpperTerm 100000000 1707 = 200704226 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1708 : upsilonUpperTerm 100000000 1708 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1709 : upsilonUpperTerm 100000000 1709 = 100117097 := by
      rw [upsilonUpperTerm_of_factors _ _ [1709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1710 : upsilonUpperTerm 100000000 1710 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1711 : upsilonUpperTerm 100000000 1711 = 110837439 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1712 : upsilonUpperTerm 100000000 1712 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1713 : upsilonUpperTerm 100000000 1713 = 200701755 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1714 : upsilonUpperTerm 100000000 1714 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1715 : upsilonUpperTerm 100000000 1715 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1716 : upsilonUpperTerm 100000000 1716 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1717 : upsilonUpperTerm 100000000 1717 = 114750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1718 : upsilonUpperTerm 100000000 1718 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1719 : upsilonUpperTerm 100000000 1719 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1720 : upsilonUpperTerm 100000000 1720 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1721 : upsilonUpperTerm 100000000 1721 = 100116280 := by
      rw [upsilonUpperTerm_of_factors _ _ [1721] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1722 : upsilonUpperTerm 100000000 1722 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1723 : upsilonUpperTerm 100000000 1723 = 100116145 := by
      rw [upsilonUpperTerm_of_factors _ _ [1723] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1724 : upsilonUpperTerm 100000000 1724 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1725 : upsilonUpperTerm 100000000 1725 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1726 : upsilonUpperTerm 100000000 1726 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1727 : upsilonUpperTerm 100000000 1727 = 121538462 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1728 : upsilonUpperTerm 100000000 1728 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1696 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1696 1 = 100117925 := upsilonUpperBlock_step b0 h1697
    have b2 : upsilonUpperBlock 100000000 1696 2 = 100117925 := upsilonUpperBlock_step b1 h1698
    have b3 : upsilonUpperBlock 100000000 1696 3 = 200235711 := upsilonUpperBlock_step b2 h1699
    have b4 : upsilonUpperBlock 100000000 1696 4 = 200235711 := upsilonUpperBlock_step b3 h1700
    have b5 : upsilonUpperBlock 100000000 1696 5 = 200235711 := upsilonUpperBlock_step b4 h1701
    have b6 : upsilonUpperBlock 100000000 1696 6 = 200235711 := upsilonUpperBlock_step b5 h1702
    have b7 : upsilonUpperBlock 100000000 1696 7 = 318697250 := upsilonUpperBlock_step b6 h1703
    have b8 : upsilonUpperBlock 100000000 1696 8 = 318697250 := upsilonUpperBlock_step b7 h1704
    have b9 : upsilonUpperBlock 100000000 1696 9 = 510697251 := upsilonUpperBlock_step b8 h1705
    have b10 : upsilonUpperBlock 100000000 1696 10 = 510697251 := upsilonUpperBlock_step b9 h1706
    have b11 : upsilonUpperBlock 100000000 1696 11 = 711401477 := upsilonUpperBlock_step b10 h1707
    have b12 : upsilonUpperBlock 100000000 1696 12 = 711401477 := upsilonUpperBlock_step b11 h1708
    have b13 : upsilonUpperBlock 100000000 1696 13 = 811518574 := upsilonUpperBlock_step b12 h1709
    have b14 : upsilonUpperBlock 100000000 1696 14 = 811518574 := upsilonUpperBlock_step b13 h1710
    have b15 : upsilonUpperBlock 100000000 1696 15 = 922356013 := upsilonUpperBlock_step b14 h1711
    have b16 : upsilonUpperBlock 100000000 1696 16 = 922356013 := upsilonUpperBlock_step b15 h1712
    have b17 : upsilonUpperBlock 100000000 1696 17 = 1123057768 := upsilonUpperBlock_step b16 h1713
    have b18 : upsilonUpperBlock 100000000 1696 18 = 1123057768 := upsilonUpperBlock_step b17 h1714
    have b19 : upsilonUpperBlock 100000000 1696 19 = 1123057768 := upsilonUpperBlock_step b18 h1715
    have b20 : upsilonUpperBlock 100000000 1696 20 = 1123057768 := upsilonUpperBlock_step b19 h1716
    have b21 : upsilonUpperBlock 100000000 1696 21 = 1237807769 := upsilonUpperBlock_step b20 h1717
    have b22 : upsilonUpperBlock 100000000 1696 22 = 1237807769 := upsilonUpperBlock_step b21 h1718
    have b23 : upsilonUpperBlock 100000000 1696 23 = 1237807769 := upsilonUpperBlock_step b22 h1719
    have b24 : upsilonUpperBlock 100000000 1696 24 = 1237807769 := upsilonUpperBlock_step b23 h1720
    have b25 : upsilonUpperBlock 100000000 1696 25 = 1337924049 := upsilonUpperBlock_step b24 h1721
    have b26 : upsilonUpperBlock 100000000 1696 26 = 1337924049 := upsilonUpperBlock_step b25 h1722
    have b27 : upsilonUpperBlock 100000000 1696 27 = 1438040194 := upsilonUpperBlock_step b26 h1723
    have b28 : upsilonUpperBlock 100000000 1696 28 = 1438040194 := upsilonUpperBlock_step b27 h1724
    have b29 : upsilonUpperBlock 100000000 1696 29 = 1438040194 := upsilonUpperBlock_step b28 h1725
    have b30 : upsilonUpperBlock 100000000 1696 30 = 1438040194 := upsilonUpperBlock_step b29 h1726
    have b31 : upsilonUpperBlock 100000000 1696 31 = 1559578656 := upsilonUpperBlock_step b30 h1727
    have b32 : upsilonUpperBlock 100000000 1696 32 = 1559578656 := upsilonUpperBlock_step b31 h1728
    exact b32
  ·
    have h1729 : upsilonUpperTerm 100000000 1729 = 172839507 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1730 : upsilonUpperTerm 100000000 1730 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1731 : upsilonUpperTerm 100000000 1731 = 200694445 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1732 : upsilonUpperTerm 100000000 1732 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1733 : upsilonUpperTerm 100000000 1733 = 100115474 := by
      rw [upsilonUpperTerm_of_factors _ _ [1733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1734 : upsilonUpperTerm 100000000 1734 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1735 : upsilonUpperTerm 100000000 1735 = 150867053 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1736 : upsilonUpperTerm 100000000 1736 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1737 : upsilonUpperTerm 100000000 1737 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1738 : upsilonUpperTerm 100000000 1738 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1739 : upsilonUpperTerm 100000000 1739 = 110144928 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1740 : upsilonUpperTerm 100000000 1740 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1741 : upsilonUpperTerm 100000000 1741 = 100114943 := by
      rw [upsilonUpperTerm_of_factors _ _ [1741] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1742 : upsilonUpperTerm 100000000 1742 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1743 : upsilonUpperTerm 100000000 1743 = 273170732 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1744 : upsilonUpperTerm 100000000 1744 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1745 : upsilonUpperTerm 100000000 1745 = 150862069 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1746 : upsilonUpperTerm 100000000 1746 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1747 : upsilonUpperTerm 100000000 1747 = 100114548 := by
      rw [upsilonUpperTerm_of_factors _ _ [1747] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1748 : upsilonUpperTerm 100000000 1748 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1749 : upsilonUpperTerm 100000000 1749 = 249230770 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1750 : upsilonUpperTerm 100000000 1750 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1751 : upsilonUpperTerm 100000000 1751 = 114705883 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1752 : upsilonUpperTerm 100000000 1752 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1753 : upsilonUpperTerm 100000000 1753 = 100114156 := by
      rw [upsilonUpperTerm_of_factors _ _ [1753] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1754 : upsilonUpperTerm 100000000 1754 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1755 : upsilonUpperTerm 100000000 1755 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1756 : upsilonUpperTerm 100000000 1756 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1757 : upsilonUpperTerm 100000000 1757 = 134400001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1758 : upsilonUpperTerm 100000000 1758 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1759 : upsilonUpperTerm 100000000 1759 = 100113766 := by
      rw [upsilonUpperTerm_of_factors _ _ [1759] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1760 : upsilonUpperTerm 100000000 1760 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1728 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1728 1 = 172839507 := upsilonUpperBlock_step b0 h1729
    have b2 : upsilonUpperBlock 100000000 1728 2 = 172839507 := upsilonUpperBlock_step b1 h1730
    have b3 : upsilonUpperBlock 100000000 1728 3 = 373533952 := upsilonUpperBlock_step b2 h1731
    have b4 : upsilonUpperBlock 100000000 1728 4 = 373533952 := upsilonUpperBlock_step b3 h1732
    have b5 : upsilonUpperBlock 100000000 1728 5 = 473649426 := upsilonUpperBlock_step b4 h1733
    have b6 : upsilonUpperBlock 100000000 1728 6 = 473649426 := upsilonUpperBlock_step b5 h1734
    have b7 : upsilonUpperBlock 100000000 1728 7 = 624516479 := upsilonUpperBlock_step b6 h1735
    have b8 : upsilonUpperBlock 100000000 1728 8 = 624516479 := upsilonUpperBlock_step b7 h1736
    have b9 : upsilonUpperBlock 100000000 1728 9 = 624516479 := upsilonUpperBlock_step b8 h1737
    have b10 : upsilonUpperBlock 100000000 1728 10 = 624516479 := upsilonUpperBlock_step b9 h1738
    have b11 : upsilonUpperBlock 100000000 1728 11 = 734661407 := upsilonUpperBlock_step b10 h1739
    have b12 : upsilonUpperBlock 100000000 1728 12 = 734661407 := upsilonUpperBlock_step b11 h1740
    have b13 : upsilonUpperBlock 100000000 1728 13 = 834776350 := upsilonUpperBlock_step b12 h1741
    have b14 : upsilonUpperBlock 100000000 1728 14 = 834776350 := upsilonUpperBlock_step b13 h1742
    have b15 : upsilonUpperBlock 100000000 1728 15 = 1107947082 := upsilonUpperBlock_step b14 h1743
    have b16 : upsilonUpperBlock 100000000 1728 16 = 1107947082 := upsilonUpperBlock_step b15 h1744
    have b17 : upsilonUpperBlock 100000000 1728 17 = 1258809151 := upsilonUpperBlock_step b16 h1745
    have b18 : upsilonUpperBlock 100000000 1728 18 = 1258809151 := upsilonUpperBlock_step b17 h1746
    have b19 : upsilonUpperBlock 100000000 1728 19 = 1358923699 := upsilonUpperBlock_step b18 h1747
    have b20 : upsilonUpperBlock 100000000 1728 20 = 1358923699 := upsilonUpperBlock_step b19 h1748
    have b21 : upsilonUpperBlock 100000000 1728 21 = 1608154469 := upsilonUpperBlock_step b20 h1749
    have b22 : upsilonUpperBlock 100000000 1728 22 = 1608154469 := upsilonUpperBlock_step b21 h1750
    have b23 : upsilonUpperBlock 100000000 1728 23 = 1722860352 := upsilonUpperBlock_step b22 h1751
    have b24 : upsilonUpperBlock 100000000 1728 24 = 1722860352 := upsilonUpperBlock_step b23 h1752
    have b25 : upsilonUpperBlock 100000000 1728 25 = 1822974508 := upsilonUpperBlock_step b24 h1753
    have b26 : upsilonUpperBlock 100000000 1728 26 = 1822974508 := upsilonUpperBlock_step b25 h1754
    have b27 : upsilonUpperBlock 100000000 1728 27 = 1822974508 := upsilonUpperBlock_step b26 h1755
    have b28 : upsilonUpperBlock 100000000 1728 28 = 1822974508 := upsilonUpperBlock_step b27 h1756
    have b29 : upsilonUpperBlock 100000000 1728 29 = 1957374509 := upsilonUpperBlock_step b28 h1757
    have b30 : upsilonUpperBlock 100000000 1728 30 = 1957374509 := upsilonUpperBlock_step b29 h1758
    have b31 : upsilonUpperBlock 100000000 1728 31 = 2057488275 := upsilonUpperBlock_step b30 h1759
    have b32 : upsilonUpperBlock 100000000 1728 32 = 2057488275 := upsilonUpperBlock_step b31 h1760
    exact b32
  ·
    have h1761 : upsilonUpperTerm 100000000 1761 = 200682594 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1762 : upsilonUpperTerm 100000000 1762 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1763 : upsilonUpperTerm 100000000 1763 = 110000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1764 : upsilonUpperTerm 100000000 1764 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1765 : upsilonUpperTerm 100000000 1765 = 150852273 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1766 : upsilonUpperTerm 100000000 1766 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1767 : upsilonUpperTerm 100000000 1767 = 237037038 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1768 : upsilonUpperTerm 100000000 1768 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1769 : upsilonUpperTerm 100000000 1769 = 110714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1770 : upsilonUpperTerm 100000000 1770 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1771 : upsilonUpperTerm 100000000 1771 = 174545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1772 : upsilonUpperTerm 100000000 1772 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1773 : upsilonUpperTerm 100000000 1773 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1774 : upsilonUpperTerm 100000000 1774 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1775 : upsilonUpperTerm 100000000 1775 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1776 : upsilonUpperTerm 100000000 1776 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1777 : upsilonUpperTerm 100000000 1777 = 100112613 := by
      rw [upsilonUpperTerm_of_factors _ _ [1777] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1778 : upsilonUpperTerm 100000000 1778 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1779 : upsilonUpperTerm 100000000 1779 = 200675676 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1780 : upsilonUpperTerm 100000000 1780 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1781 : upsilonUpperTerm 100000000 1781 = 118382353 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1782 : upsilonUpperTerm 100000000 1782 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1783 : upsilonUpperTerm 100000000 1783 = 100112234 := by
      rw [upsilonUpperTerm_of_factors _ _ [1783] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1784 : upsilonUpperTerm 100000000 1784 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1785 : upsilonUpperTerm 100000000 1785 = 450000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1786 : upsilonUpperTerm 100000000 1786 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1787 : upsilonUpperTerm 100000000 1787 = 100111983 := by
      rw [upsilonUpperTerm_of_factors _ _ [1787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1788 : upsilonUpperTerm 100000000 1788 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1789 : upsilonUpperTerm 100000000 1789 = 100111857 := by
      rw [upsilonUpperTerm_of_factors _ _ [1789] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1790 : upsilonUpperTerm 100000000 1790 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1791 : upsilonUpperTerm 100000000 1791 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1792 : upsilonUpperTerm 100000000 1792 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1760 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1760 1 = 200682594 := upsilonUpperBlock_step b0 h1761
    have b2 : upsilonUpperBlock 100000000 1760 2 = 200682594 := upsilonUpperBlock_step b1 h1762
    have b3 : upsilonUpperBlock 100000000 1760 3 = 310682595 := upsilonUpperBlock_step b2 h1763
    have b4 : upsilonUpperBlock 100000000 1760 4 = 310682595 := upsilonUpperBlock_step b3 h1764
    have b5 : upsilonUpperBlock 100000000 1760 5 = 461534868 := upsilonUpperBlock_step b4 h1765
    have b6 : upsilonUpperBlock 100000000 1760 6 = 461534868 := upsilonUpperBlock_step b5 h1766
    have b7 : upsilonUpperBlock 100000000 1760 7 = 698571906 := upsilonUpperBlock_step b6 h1767
    have b8 : upsilonUpperBlock 100000000 1760 8 = 698571906 := upsilonUpperBlock_step b7 h1768
    have b9 : upsilonUpperBlock 100000000 1760 9 = 809286192 := upsilonUpperBlock_step b8 h1769
    have b10 : upsilonUpperBlock 100000000 1760 10 = 809286192 := upsilonUpperBlock_step b9 h1770
    have b11 : upsilonUpperBlock 100000000 1760 11 = 983831647 := upsilonUpperBlock_step b10 h1771
    have b12 : upsilonUpperBlock 100000000 1760 12 = 983831647 := upsilonUpperBlock_step b11 h1772
    have b13 : upsilonUpperBlock 100000000 1760 13 = 983831647 := upsilonUpperBlock_step b12 h1773
    have b14 : upsilonUpperBlock 100000000 1760 14 = 983831647 := upsilonUpperBlock_step b13 h1774
    have b15 : upsilonUpperBlock 100000000 1760 15 = 983831647 := upsilonUpperBlock_step b14 h1775
    have b16 : upsilonUpperBlock 100000000 1760 16 = 983831647 := upsilonUpperBlock_step b15 h1776
    have b17 : upsilonUpperBlock 100000000 1760 17 = 1083944260 := upsilonUpperBlock_step b16 h1777
    have b18 : upsilonUpperBlock 100000000 1760 18 = 1083944260 := upsilonUpperBlock_step b17 h1778
    have b19 : upsilonUpperBlock 100000000 1760 19 = 1284619936 := upsilonUpperBlock_step b18 h1779
    have b20 : upsilonUpperBlock 100000000 1760 20 = 1284619936 := upsilonUpperBlock_step b19 h1780
    have b21 : upsilonUpperBlock 100000000 1760 21 = 1403002289 := upsilonUpperBlock_step b20 h1781
    have b22 : upsilonUpperBlock 100000000 1760 22 = 1403002289 := upsilonUpperBlock_step b21 h1782
    have b23 : upsilonUpperBlock 100000000 1760 23 = 1503114523 := upsilonUpperBlock_step b22 h1783
    have b24 : upsilonUpperBlock 100000000 1760 24 = 1503114523 := upsilonUpperBlock_step b23 h1784
    have b25 : upsilonUpperBlock 100000000 1760 25 = 1953114524 := upsilonUpperBlock_step b24 h1785
    have b26 : upsilonUpperBlock 100000000 1760 26 = 1953114524 := upsilonUpperBlock_step b25 h1786
    have b27 : upsilonUpperBlock 100000000 1760 27 = 2053226507 := upsilonUpperBlock_step b26 h1787
    have b28 : upsilonUpperBlock 100000000 1760 28 = 2053226507 := upsilonUpperBlock_step b27 h1788
    have b29 : upsilonUpperBlock 100000000 1760 29 = 2153338364 := upsilonUpperBlock_step b28 h1789
    have b30 : upsilonUpperBlock 100000000 1760 30 = 2153338364 := upsilonUpperBlock_step b29 h1790
    have b31 : upsilonUpperBlock 100000000 1760 31 = 2153338364 := upsilonUpperBlock_step b30 h1791
    have b32 : upsilonUpperBlock 100000000 1760 32 = 2153338364 := upsilonUpperBlock_step b31 h1792
    exact b32
  ·
    have h1793 : upsilonUpperTerm 100000000 1793 = 121481482 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1794 : upsilonUpperTerm 100000000 1794 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1795 : upsilonUpperTerm 100000000 1795 = 150837989 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1796 : upsilonUpperTerm 100000000 1796 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1797 : upsilonUpperTerm 100000000 1797 = 200668897 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1798 : upsilonUpperTerm 100000000 1798 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1799 : upsilonUpperTerm 100000000 1799 = 134375001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1800 : upsilonUpperTerm 100000000 1800 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1801 : upsilonUpperTerm 100000000 1801 = 100111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [1801] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1802 : upsilonUpperTerm 100000000 1802 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1803 : upsilonUpperTerm 100000000 1803 = 200666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1804 : upsilonUpperTerm 100000000 1804 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1805 : upsilonUpperTerm 100000000 1805 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1806 : upsilonUpperTerm 100000000 1806 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1807 : upsilonUpperTerm 100000000 1807 = 118357488 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1808 : upsilonUpperTerm 100000000 1808 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1809 : upsilonUpperTerm 100000000 1809 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1810 : upsilonUpperTerm 100000000 1810 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1811 : upsilonUpperTerm 100000000 1811 = 100110498 := by
      rw [upsilonUpperTerm_of_factors _ _ [1811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1812 : upsilonUpperTerm 100000000 1812 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1813 : upsilonUpperTerm 100000000 1813 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1814 : upsilonUpperTerm 100000000 1814 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1815 : upsilonUpperTerm 100000000 1815 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1816 : upsilonUpperTerm 100000000 1816 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1817 : upsilonUpperTerm 100000000 1817 = 111888112 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1818 : upsilonUpperTerm 100000000 1818 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1819 : upsilonUpperTerm 100000000 1819 = 114622642 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1820 : upsilonUpperTerm 100000000 1820 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1821 : upsilonUpperTerm 100000000 1821 = 200660067 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1822 : upsilonUpperTerm 100000000 1822 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1823 : upsilonUpperTerm 100000000 1823 = 100109770 := by
      rw [upsilonUpperTerm_of_factors _ _ [1823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1824 : upsilonUpperTerm 100000000 1824 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1792 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1792 1 = 121481482 := upsilonUpperBlock_step b0 h1793
    have b2 : upsilonUpperBlock 100000000 1792 2 = 121481482 := upsilonUpperBlock_step b1 h1794
    have b3 : upsilonUpperBlock 100000000 1792 3 = 272319471 := upsilonUpperBlock_step b2 h1795
    have b4 : upsilonUpperBlock 100000000 1792 4 = 272319471 := upsilonUpperBlock_step b3 h1796
    have b5 : upsilonUpperBlock 100000000 1792 5 = 472988368 := upsilonUpperBlock_step b4 h1797
    have b6 : upsilonUpperBlock 100000000 1792 6 = 472988368 := upsilonUpperBlock_step b5 h1798
    have b7 : upsilonUpperBlock 100000000 1792 7 = 607363369 := upsilonUpperBlock_step b6 h1799
    have b8 : upsilonUpperBlock 100000000 1792 8 = 607363369 := upsilonUpperBlock_step b7 h1800
    have b9 : upsilonUpperBlock 100000000 1792 9 = 707474481 := upsilonUpperBlock_step b8 h1801
    have b10 : upsilonUpperBlock 100000000 1792 10 = 707474481 := upsilonUpperBlock_step b9 h1802
    have b11 : upsilonUpperBlock 100000000 1792 11 = 908141148 := upsilonUpperBlock_step b10 h1803
    have b12 : upsilonUpperBlock 100000000 1792 12 = 908141148 := upsilonUpperBlock_step b11 h1804
    have b13 : upsilonUpperBlock 100000000 1792 13 = 908141148 := upsilonUpperBlock_step b12 h1805
    have b14 : upsilonUpperBlock 100000000 1792 14 = 908141148 := upsilonUpperBlock_step b13 h1806
    have b15 : upsilonUpperBlock 100000000 1792 15 = 1026498636 := upsilonUpperBlock_step b14 h1807
    have b16 : upsilonUpperBlock 100000000 1792 16 = 1026498636 := upsilonUpperBlock_step b15 h1808
    have b17 : upsilonUpperBlock 100000000 1792 17 = 1026498636 := upsilonUpperBlock_step b16 h1809
    have b18 : upsilonUpperBlock 100000000 1792 18 = 1026498636 := upsilonUpperBlock_step b17 h1810
    have b19 : upsilonUpperBlock 100000000 1792 19 = 1126609134 := upsilonUpperBlock_step b18 h1811
    have b20 : upsilonUpperBlock 100000000 1792 20 = 1126609134 := upsilonUpperBlock_step b19 h1812
    have b21 : upsilonUpperBlock 100000000 1792 21 = 1126609134 := upsilonUpperBlock_step b20 h1813
    have b22 : upsilonUpperBlock 100000000 1792 22 = 1126609134 := upsilonUpperBlock_step b21 h1814
    have b23 : upsilonUpperBlock 100000000 1792 23 = 1126609134 := upsilonUpperBlock_step b22 h1815
    have b24 : upsilonUpperBlock 100000000 1792 24 = 1126609134 := upsilonUpperBlock_step b23 h1816
    have b25 : upsilonUpperBlock 100000000 1792 25 = 1238497246 := upsilonUpperBlock_step b24 h1817
    have b26 : upsilonUpperBlock 100000000 1792 26 = 1238497246 := upsilonUpperBlock_step b25 h1818
    have b27 : upsilonUpperBlock 100000000 1792 27 = 1353119888 := upsilonUpperBlock_step b26 h1819
    have b28 : upsilonUpperBlock 100000000 1792 28 = 1353119888 := upsilonUpperBlock_step b27 h1820
    have b29 : upsilonUpperBlock 100000000 1792 29 = 1553779955 := upsilonUpperBlock_step b28 h1821
    have b30 : upsilonUpperBlock 100000000 1792 30 = 1553779955 := upsilonUpperBlock_step b29 h1822
    have b31 : upsilonUpperBlock 100000000 1792 31 = 1653889725 := upsilonUpperBlock_step b30 h1823
    have b32 : upsilonUpperBlock 100000000 1792 32 = 1653889725 := upsilonUpperBlock_step b31 h1824
    exact b32

end Subcubic.UpsilonFinite
