/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGrid
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! ### BWPracNumeric048 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_80_0 : checkGrid 17600 17827 165 1000 720 557481 = true := BW.Grid.check (by decide +kernel)
theorem cut_80_1 : checkGrid 17600 17827 170 1000 720 563029 = true := BW.Grid.check (by decide +kernel)
theorem cut_81_0 : checkGrid 17827 18159 165 1000 720 570606 = true := BW.Grid.check (by decide +kernel)
theorem cut_82_0 : checkGrid 18159 18601 160 2000 360 592758 = true := BW.Grid.check (by decide +kernel)
theorem cut_83_0 : checkGrid 18601 19462 150 3000 240 629695 = true := BW.Grid.check (by decide +kernel)
theorem cut_84_0 : checkGrid 19462 20982 140 6000 120 722786 = true := BW.Grid.check (by decide +kernel)
theorem cut_85_0 : checkGrid 20982 24174 120 6000 120 865863 = true := BW.Grid.check (by decide +kernel)
theorem cut_86_0 : checkGrid 24174 30877 90 6000 120 1238861 = true := BW.Grid.check (by decide +kernel)
theorem cut_87_0 : checkGrid 30877 44953 55 6000 120 2357621 = true := BW.Grid.check (by decide +kernel)
theorem cut_88_0 : checkGrid 44953 62749 25 6000 120 4206815 = true := BW.Grid.check (by decide +kernel)
theorem cut_89_0 : checkGrid 62749 76970 15 6000 120 5641606 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric049 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_90_0 : checkGrid 76970 86671 10 6000 120 6427281 = true := BW.Grid.check (by decide +kernel)
theorem cut_91_0 : checkGrid 86671 93051 5 6000 120 6835940 = true := BW.Grid.check (by decide +kernel)
theorem cut_92_0 : checkGrid 93051 97227 5 6000 120 7087092 = true := BW.Grid.check (by decide +kernel)
theorem cut_93_0 : checkGrid 97227 99967 5 6000 120 7238494 = true := BW.Grid.check (by decide +kernel)
theorem cut_94_0 : checkGrid 99967 101770 5 6000 120 7332746 = true := BW.Grid.check (by decide +kernel)
theorem cut_95_0 : checkGrid 101770 104767 5 3000 240 7363503 = true := BW.Grid.check (by decide +kernel)
theorem cut_96_0 : checkGrid 104767 106774 5 3000 240 7459362 = true := BW.Grid.check (by decide +kernel)
theorem cut_97_0 : checkGrid 106774 108123 5 3000 240 7521601 = true := BW.Grid.check (by decide +kernel)
theorem cut_98_0 : checkGrid 108123 109658 5 2000 360 7551951 = true := BW.Grid.check (by decide +kernel)
theorem cut_99_0 : checkGrid 109658 110699 5 2000 360 7597740 = true := BW.Grid.check (by decide +kernel)
theorem cut_100_0 : checkGrid 110699 111723 5 1500 480 7622637 = true := BW.Grid.check (by decide +kernel)
theorem cut_101_0 : checkGrid 111723 112613 5 1200 600 7649032 = true := BW.Grid.check (by decide +kernel)
theorem cut_102_0 : checkGrid 112613 113349 5 1000 720 7672084 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric050 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_103_0 : checkGrid 113349 113852 5 1000 720 7692664 = true := BW.Grid.check (by decide +kernel)
theorem cut_104_0 : checkGrid 113852 114456 5 600 1200 7702517 = true := BW.Grid.check (by decide +kernel)
theorem cut_105_0 : checkGrid 114456 114808 5 600 1200 7702537 = true := BW.Grid.check (by decide +kernel)
theorem cut_106_0 : checkGrid 114808 115200 5 400 1800 7715409 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end
