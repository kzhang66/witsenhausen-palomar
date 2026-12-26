/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGrid
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! ### BWPracNumeric016 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_33_2 : checkGrid 11711 11876 275 1000 720 570103 = true := BW.Grid.check (by decide +kernel)
theorem cut_34_0 : checkGrid 11876 12034 185 1000 720 391805 = true := BW.Grid.check (by decide +kernel)
theorem cut_34_1 : checkGrid 11876 12034 200 1000 720 409429 = true := BW.Grid.check (by decide +kernel)
theorem cut_34_2 : checkGrid 11876 12034 275 1000 720 574957 = true := BW.Grid.check (by decide +kernel)
theorem cut_35_0 : checkGrid 12034 12187 185 1000 720 396026 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric017 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_35_1 : checkGrid 12034 12187 200 1000 720 413705 = true := BW.Grid.check (by decide +kernel)
theorem cut_35_2 : checkGrid 12034 12187 275 1000 720 579743 = true := BW.Grid.check (by decide +kernel)
theorem cut_36_0 : checkGrid 12187 12383 185 750 960 400010 = true := BW.Grid.check (by decide +kernel)
theorem cut_36_1 : checkGrid 12187 12383 205 750 960 424188 = true := BW.Grid.check (by decide +kernel)
theorem cut_36_2 : checkGrid 12187 12383 285 750 960 629821 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric018 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_37_0 : checkGrid 12383 12571 185 750 960 405286 = true := BW.Grid.check (by decide +kernel)
theorem cut_37_1 : checkGrid 12383 12571 205 750 960 429560 = true := BW.Grid.check (by decide +kernel)
theorem cut_37_2 : checkGrid 12383 12571 285 750 960 636080 = true := BW.Grid.check (by decide +kernel)
theorem cut_38_0 : checkGrid 12571 12752 185 750 960 410429 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric019 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_38_1 : checkGrid 12571 12752 205 750 960 434798 = true := BW.Grid.check (by decide +kernel)
theorem cut_38_2 : checkGrid 12571 12752 285 750 960 642204 = true := BW.Grid.check (by decide +kernel)
theorem cut_39_0 : checkGrid 12752 12926 180 750 960 410020 = true := BW.Grid.check (by decide +kernel)
theorem cut_39_1 : checkGrid 12752 12926 195 750 960 427038 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric020 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_39_2 : checkGrid 12752 12926 265 750 960 564185 = true := BW.Grid.check (by decide +kernel)
theorem cut_40_0 : checkGrid 12926 13095 180 750 960 414914 = true := BW.Grid.check (by decide +kernel)
theorem cut_40_1 : checkGrid 12926 13095 195 750 960 432000 = true := BW.Grid.check (by decide +kernel)
theorem cut_40_2 : checkGrid 12926 13095 265 750 960 569650 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric021 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_41_0 : checkGrid 13095 13257 180 750 960 419633 = true := BW.Grid.check (by decide +kernel)
theorem cut_41_1 : checkGrid 13095 13257 195 750 960 436784 = true := BW.Grid.check (by decide +kernel)
theorem cut_41_2 : checkGrid 13095 13257 265 750 960 574916 = true := BW.Grid.check (by decide +kernel)
theorem cut_42_0 : checkGrid 13257 13413 180 750 960 424224 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric022 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_42_1 : checkGrid 13257 13413 195 750 960 441440 = true := BW.Grid.check (by decide +kernel)
theorem cut_42_2 : checkGrid 13257 13413 265 750 960 580051 = true := BW.Grid.check (by decide +kernel)
theorem cut_43_0 : checkGrid 13413 13564 180 750 960 428713 = true := BW.Grid.check (by decide +kernel)
theorem cut_43_1 : checkGrid 13413 13564 195 750 960 445993 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric023 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_43_2 : checkGrid 13413 13564 270 750 960 602636 = true := BW.Grid.check (by decide +kernel)
theorem cut_44_0 : checkGrid 13564 13710 180 750 960 433088 = true := BW.Grid.check (by decide +kernel)
theorem cut_44_1 : checkGrid 13564 13710 195 750 960 450431 = true := BW.Grid.check (by decide +kernel)
theorem cut_44_2 : checkGrid 13564 13710 270 750 960 607615 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric024 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_45_0 : checkGrid 13710 13851 180 750 960 437345 = true := BW.Grid.check (by decide +kernel)
theorem cut_45_1 : checkGrid 13710 13851 195 750 960 454749 = true := BW.Grid.check (by decide +kernel)
theorem cut_45_2 : checkGrid 13710 13851 270 750 960 612465 = true := BW.Grid.check (by decide +kernel)
theorem cut_46_0 : checkGrid 13851 13987 180 750 960 441480 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric025 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_46_1 : checkGrid 13851 13987 195 750 960 458945 = true := BW.Grid.check (by decide +kernel)
theorem cut_46_2 : checkGrid 13851 13987 270 750 960 617181 = true := BW.Grid.check (by decide +kernel)
theorem cut_47_0 : checkGrid 13987 14118 180 750 960 445490 = true := BW.Grid.check (by decide +kernel)
theorem cut_47_1 : checkGrid 13987 14118 195 750 960 463014 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric026 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_47_2 : checkGrid 13987 14118 270 750 960 621760 = true := BW.Grid.check (by decide +kernel)
theorem cut_48_0 : checkGrid 14118 14245 180 750 960 449411 = true := BW.Grid.check (by decide +kernel)
theorem cut_48_1 : checkGrid 14118 14245 195 750 960 466994 = true := BW.Grid.check (by decide +kernel)
theorem cut_48_2 : checkGrid 14118 14245 270 750 960 626248 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric027 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_49_0 : checkGrid 14245 14368 180 750 960 453232 = true := BW.Grid.check (by decide +kernel)
theorem cut_49_1 : checkGrid 14245 14368 195 750 960 470873 = true := BW.Grid.check (by decide +kernel)
theorem cut_49_2 : checkGrid 14245 14368 275 750 960 650831 = true := BW.Grid.check (by decide +kernel)
theorem cut_50_0 : checkGrid 14368 14487 180 750 960 456951 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric028 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_50_1 : checkGrid 14368 14487 195 750 960 474648 = true := BW.Grid.check (by decide +kernel)
theorem cut_50_2 : checkGrid 14368 14487 275 750 960 655173 = true := BW.Grid.check (by decide +kernel)
theorem cut_51_0 : checkGrid 14487 14631 180 600 1200 460476 = true := BW.Grid.check (by decide +kernel)
theorem cut_51_1 : checkGrid 14487 14631 200 600 1200 484689 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric029 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_51_2 : checkGrid 14487 14631 285 600 1200 708746 = true := BW.Grid.check (by decide +kernel)
theorem cut_52_0 : checkGrid 14631 14770 180 600 1200 464868 = true := BW.Grid.check (by decide +kernel)
theorem cut_52_1 : checkGrid 14631 14770 195 600 1200 482647 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric030 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_52_2 : checkGrid 14631 14770 275 600 1200 663821 = true := BW.Grid.check (by decide +kernel)
theorem cut_53_0 : checkGrid 14770 14901 180 500 1440 468162 = true := BW.Grid.check (by decide +kernel)
theorem cut_53_1 : checkGrid 14770 14901 225 500 1440 531037 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric031 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_54_0 : checkGrid 14901 15028 180 500 1440 472226 = true := BW.Grid.check (by decide +kernel)
theorem cut_54_1 : checkGrid 14901 15028 225 500 1440 535315 = true := BW.Grid.check (by decide +kernel)
theorem cut_55_0 : checkGrid 15028 15135 180 600 1200 476388 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end
