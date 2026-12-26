/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGrid
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! ### BWPracNumeric032 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_55_1 : checkGrid 15028 15135 220 600 1200 531097 = true := BW.Grid.check (by decide +kernel)
theorem cut_56_0 : checkGrid 15135 15239 180 600 1200 479758 = true := BW.Grid.check (by decide +kernel)
theorem cut_56_1 : checkGrid 15135 15239 220 600 1200 534625 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric033 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_57_0 : checkGrid 15239 15339 180 600 1200 483006 = true := BW.Grid.check (by decide +kernel)
theorem cut_57_1 : checkGrid 15239 15339 215 600 1200 529783 = true := BW.Grid.check (by decide +kernel)
theorem cut_58_0 : checkGrid 15339 15436 180 600 1200 486178 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric034 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_58_1 : checkGrid 15339 15436 215 600 1200 533083 = true := BW.Grid.check (by decide +kernel)
theorem cut_59_0 : checkGrid 15436 15531 180 600 1200 489307 = true := BW.Grid.check (by decide +kernel)
theorem cut_59_1 : checkGrid 15436 15531 215 600 1200 536340 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric035 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_60_0 : checkGrid 15531 15639 180 500 1440 492127 = true := BW.Grid.check (by decide +kernel)
theorem cut_60_1 : checkGrid 15531 15639 210 500 1440 531378 = true := BW.Grid.check (by decide +kernel)
theorem cut_61_0 : checkGrid 15639 15762 175 400 1800 489941 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric036 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_61_1 : checkGrid 15639 15762 210 400 1800 534781 = true := BW.Grid.check (by decide +kernel)
theorem cut_62_0 : checkGrid 15762 15847 175 600 1200 494213 = true := BW.Grid.check (by decide +kernel)
theorem cut_62_1 : checkGrid 15762 15847 205 600 1200 531900 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric037 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_63_0 : checkGrid 15847 15947 175 500 1440 496812 = true := BW.Grid.check (by decide +kernel)
theorem cut_63_1 : checkGrid 15847 15947 205 500 1440 534529 = true := BW.Grid.check (by decide +kernel)
theorem cut_64_0 : checkGrid 15947 16044 175 500 1440 500053 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric038 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_64_1 : checkGrid 15947 16044 205 500 1440 537879 = true := BW.Grid.check (by decide +kernel)
theorem cut_65_0 : checkGrid 16044 16138 175 500 1440 503206 = true := BW.Grid.check (by decide +kernel)
theorem cut_65_1 : checkGrid 16044 16138 200 500 1440 534021 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric039 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_66_0 : checkGrid 16138 16230 175 500 1440 506313 = true := BW.Grid.check (by decide +kernel)
theorem cut_66_1 : checkGrid 16138 16230 200 500 1440 537214 = true := BW.Grid.check (by decide +kernel)
theorem cut_67_0 : checkGrid 16230 16318 175 500 1440 509278 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric040 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_67_1 : checkGrid 16230 16318 195 500 1440 533461 = true := BW.Grid.check (by decide +kernel)
theorem cut_68_0 : checkGrid 16318 16404 175 500 1440 512204 = true := BW.Grid.check (by decide +kernel)
theorem cut_68_1 : checkGrid 16318 16404 195 500 1440 536451 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric041 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_69_0 : checkGrid 16404 16488 175 500 1440 515072 = true := BW.Grid.check (by decide +kernel)
theorem cut_69_1 : checkGrid 16404 16488 195 500 1440 539382 = true := BW.Grid.check (by decide +kernel)
theorem cut_70_0 : checkGrid 16488 16583 175 500 1440 518444 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric042 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_70_1 : checkGrid 16488 16583 190 500 1440 536309 = true := BW.Grid.check (by decide +kernel)
theorem cut_71_0 : checkGrid 16583 16695 175 400 1800 521548 = true := BW.Grid.check (by decide +kernel)
theorem cut_71_1 : checkGrid 16583 16695 190 400 1800 539439 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric043 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_72_0 : checkGrid 16695 16784 175 500 1440 525367 = true := BW.Grid.check (by decide +kernel)
theorem cut_72_1 : checkGrid 16695 16784 185 500 1440 537079 = true := BW.Grid.check (by decide +kernel)
theorem cut_73_0 : checkGrid 16784 16869 175 500 1440 528299 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric044 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_73_1 : checkGrid 16784 16869 185 500 1440 540041 = true := BW.Grid.check (by decide +kernel)
theorem cut_74_0 : checkGrid 16869 16972 175 400 1800 531128 = true := BW.Grid.check (by decide +kernel)
theorem cut_74_1 : checkGrid 16869 16972 185 400 1800 542886 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric045 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_75_0 : checkGrid 16972 17079 175 400 1800 534926 = true := BW.Grid.check (by decide +kernel)
theorem cut_75_1 : checkGrid 16972 17079 180 400 1800 540696 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric046 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_76_0 : checkGrid 17079 17175 175 500 1440 539170 = true := BW.Grid.check (by decide +kernel)
theorem cut_76_1 : checkGrid 17079 17175 180 500 1440 544972 = true := BW.Grid.check (by decide +kernel)
theorem cut_77_0 : checkGrid 17175 17285 175 400 1800 542243 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric047 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_78_0 : checkGrid 17285 17417 170 600 1200 543464 = true := BW.Grid.check (by decide +kernel)
theorem cut_78_1 : checkGrid 17285 17417 175 600 1200 549090 = true := BW.Grid.check (by decide +kernel)
theorem cut_79_0 : checkGrid 17417 17600 170 600 1200 550481 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end
