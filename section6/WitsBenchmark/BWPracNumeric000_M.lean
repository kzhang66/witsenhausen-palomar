/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGrid
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! ### BWPracNumeric000 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_0_0 : checkGrid 0 1179 195 1500 480 235283 = true := BW.Grid.check (by decide +kernel)
theorem cut_0_1 : checkGrid 0 1179 215 1500 480 261353 = true := BW.Grid.check (by decide +kernel)
theorem cut_0_2 : checkGrid 0 1179 300 1500 480 535546 = true := BW.Grid.check (by decide +kernel)
theorem cut_1_0 : checkGrid 1179 2057 195 1500 480 237226 = true := BW.Grid.check (by decide +kernel)
theorem cut_1_1 : checkGrid 1179 2057 215 1500 480 262990 = true := BW.Grid.check (by decide +kernel)
theorem cut_1_2 : checkGrid 1179 2057 300 1500 480 532626 = true := BW.Grid.check (by decide +kernel)
theorem cut_2_0 : checkGrid 2057 2779 195 1500 480 240906 = true := BW.Grid.check (by decide +kernel)
theorem cut_2_1 : checkGrid 2057 2779 215 1500 480 266524 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric001 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_2_2 : checkGrid 2057 2779 300 1500 480 534375 = true := BW.Grid.check (by decide +kernel)
theorem cut_3_0 : checkGrid 2779 3402 195 1500 480 245385 = true := BW.Grid.check (by decide +kernel)
theorem cut_3_1 : checkGrid 2779 3402 210 1500 480 263979 = true := BW.Grid.check (by decide +kernel)
theorem cut_3_2 : checkGrid 2779 3402 295 1500 480 504251 = true := BW.Grid.check (by decide +kernel)
theorem cut_4_0 : checkGrid 3402 3953 195 1500 480 250268 = true := BW.Grid.check (by decide +kernel)
theorem cut_4_1 : checkGrid 3402 3953 210 1500 480 268827 = true := BW.Grid.check (by decide +kernel)
theorem cut_4_2 : checkGrid 3402 3953 295 1500 480 508848 = true := BW.Grid.check (by decide +kernel)
theorem cut_5_0 : checkGrid 3953 4449 195 1500 480 255378 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric002 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_5_1 : checkGrid 3953 4449 210 1500 480 273918 = true := BW.Grid.check (by decide +kernel)
theorem cut_5_2 : checkGrid 3953 4449 295 1500 480 513973 = true := BW.Grid.check (by decide +kernel)
theorem cut_6_0 : checkGrid 4449 4901 195 1500 480 260605 = true := BW.Grid.check (by decide +kernel)
theorem cut_6_1 : checkGrid 4449 4901 210 1500 480 279138 = true := BW.Grid.check (by decide +kernel)
theorem cut_6_2 : checkGrid 4449 4901 295 1500 480 519416 = true := BW.Grid.check (by decide +kernel)
theorem cut_7_0 : checkGrid 4901 5317 195 1500 480 265887 = true := BW.Grid.check (by decide +kernel)
theorem cut_7_1 : checkGrid 4901 5317 210 1500 480 284420 = true := BW.Grid.check (by decide +kernel)
theorem cut_7_2 : checkGrid 4901 5317 295 1500 480 525060 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric003 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_8_0 : checkGrid 5317 5702 195 1500 480 271162 = true := BW.Grid.check (by decide +kernel)
theorem cut_8_1 : checkGrid 5317 5702 210 1500 480 289703 = true := BW.Grid.check (by decide +kernel)
theorem cut_8_2 : checkGrid 5317 5702 295 1500 480 530794 = true := BW.Grid.check (by decide +kernel)
theorem cut_9_0 : checkGrid 5702 6060 195 1500 480 276398 = true := BW.Grid.check (by decide +kernel)
theorem cut_9_1 : checkGrid 5702 6060 210 1500 480 294951 = true := BW.Grid.check (by decide +kernel)
theorem cut_9_2 : checkGrid 5702 6060 295 1500 480 536563 = true := BW.Grid.check (by decide +kernel)
theorem cut_10_0 : checkGrid 6060 6393 195 1500 480 281539 = true := BW.Grid.check (by decide +kernel)
theorem cut_10_1 : checkGrid 6060 6393 215 1500 480 307038 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric004 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_10_2 : checkGrid 6060 6393 300 1500 480 577488 = true := BW.Grid.check (by decide +kernel)
theorem cut_11_0 : checkGrid 6393 6705 190 1500 480 281049 = true := BW.Grid.check (by decide +kernel)
theorem cut_11_1 : checkGrid 6393 6705 205 1500 480 298652 = true := BW.Grid.check (by decide +kernel)
theorem cut_11_2 : checkGrid 6393 6705 285 1500 480 492210 = true := BW.Grid.check (by decide +kernel)
theorem cut_12_0 : checkGrid 6705 6998 190 1500 480 286010 = true := BW.Grid.check (by decide +kernel)
theorem cut_12_1 : checkGrid 6705 6998 205 1500 480 303635 = true := BW.Grid.check (by decide +kernel)
theorem cut_12_2 : checkGrid 6705 6998 285 1500 480 497560 = true := BW.Grid.check (by decide +kernel)
theorem cut_13_0 : checkGrid 6998 7274 190 1500 480 290867 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric005 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_13_1 : checkGrid 6998 7274 205 1500 480 308517 = true := BW.Grid.check (by decide +kernel)
theorem cut_13_2 : checkGrid 6998 7274 285 1500 480 502831 = true := BW.Grid.check (by decide +kernel)
theorem cut_14_0 : checkGrid 7274 7602 190 1200 600 295569 = true := BW.Grid.check (by decide +kernel)
theorem cut_14_1 : checkGrid 7274 7602 205 1200 600 313152 = true := BW.Grid.check (by decide +kernel)
theorem cut_14_2 : checkGrid 7274 7602 285 1200 600 506534 = true := BW.Grid.check (by decide +kernel)
theorem cut_15_0 : checkGrid 7602 7911 190 1200 600 301411 = true := BW.Grid.check (by decide +kernel)
theorem cut_15_1 : checkGrid 7602 7911 205 1200 600 319030 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric006 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_15_2 : checkGrid 7602 7911 285 1200 600 512929 = true := BW.Grid.check (by decide +kernel)
theorem cut_16_0 : checkGrid 7911 8204 190 1200 600 307155 = true := BW.Grid.check (by decide +kernel)
theorem cut_16_1 : checkGrid 7911 8204 205 1200 600 324814 = true := BW.Grid.check (by decide +kernel)
theorem cut_16_2 : checkGrid 7911 8204 285 1200 600 519268 = true := BW.Grid.check (by decide +kernel)
theorem cut_17_0 : checkGrid 8204 8482 190 1200 600 312776 = true := BW.Grid.check (by decide +kernel)
theorem cut_17_1 : checkGrid 8204 8482 205 1200 600 330477 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric007 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_17_2 : checkGrid 8204 8482 285 1200 600 525500 = true := BW.Grid.check (by decide +kernel)
theorem cut_18_0 : checkGrid 8482 8746 190 1200 600 318268 = true := BW.Grid.check (by decide +kernel)
theorem cut_18_1 : checkGrid 8482 8746 205 1200 600 336012 = true := BW.Grid.check (by decide +kernel)
theorem cut_18_2 : checkGrid 8482 8746 285 1200 600 531616 = true := BW.Grid.check (by decide +kernel)
theorem cut_19_0 : checkGrid 8746 8997 190 1200 600 323627 = true := BW.Grid.check (by decide +kernel)
theorem cut_19_1 : checkGrid 8746 8997 205 1200 600 341416 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric008 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_19_2 : checkGrid 8746 8997 285 1200 600 537610 = true := BW.Grid.check (by decide +kernel)
theorem cut_20_0 : checkGrid 8997 9236 190 1200 600 328854 = true := BW.Grid.check (by decide +kernel)
theorem cut_20_1 : checkGrid 8997 9236 205 1200 600 346688 = true := BW.Grid.check (by decide +kernel)
theorem cut_20_2 : checkGrid 8997 9236 285 1200 600 543482 = true := BW.Grid.check (by decide +kernel)
theorem cut_21_0 : checkGrid 9236 9464 190 1200 600 333952 = true := BW.Grid.check (by decide +kernel)
theorem cut_21_1 : checkGrid 9236 9464 205 1200 600 351834 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric009 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_21_2 : checkGrid 9236 9464 280 1200 600 525852 = true := BW.Grid.check (by decide +kernel)
theorem cut_22_0 : checkGrid 9464 9681 190 1200 600 338899 = true := BW.Grid.check (by decide +kernel)
theorem cut_22_1 : checkGrid 9464 9681 210 1200 600 363483 = true := BW.Grid.check (by decide +kernel)
theorem cut_22_2 : checkGrid 9464 9681 290 1200 600 581997 = true := BW.Grid.check (by decide +kernel)
theorem cut_23_0 : checkGrid 9681 9888 190 1200 600 343709 = true := BW.Grid.check (by decide +kernel)
theorem cut_23_1 : checkGrid 9681 9888 210 1200 600 368357 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric010 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_23_2 : checkGrid 9681 9888 290 1200 600 587614 = true := BW.Grid.check (by decide +kernel)
theorem cut_24_0 : checkGrid 9888 10126 185 1000 720 342911 = true := BW.Grid.check (by decide +kernel)
theorem cut_24_1 : checkGrid 9888 10126 200 1000 720 359965 = true := BW.Grid.check (by decide +kernel)
theorem cut_24_2 : checkGrid 9888 10126 275 1000 720 520288 = true := BW.Grid.check (by decide +kernel)
theorem cut_25_0 : checkGrid 10126 10354 185 1000 720 348389 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric011 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_25_1 : checkGrid 10126 10354 200 1000 720 365501 = true := BW.Grid.check (by decide +kernel)
theorem cut_25_2 : checkGrid 10126 10354 275 1000 720 526347 = true := BW.Grid.check (by decide +kernel)
theorem cut_26_0 : checkGrid 10354 10573 185 1000 720 353750 = true := BW.Grid.check (by decide +kernel)
theorem cut_26_1 : checkGrid 10354 10573 200 1000 720 370920 = true := BW.Grid.check (by decide +kernel)
theorem cut_26_2 : checkGrid 10354 10573 275 1000 720 532297 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric012 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_27_0 : checkGrid 10573 10782 185 1000 720 358942 = true := BW.Grid.check (by decide +kernel)
theorem cut_27_1 : checkGrid 10573 10782 200 1000 720 376168 = true := BW.Grid.check (by decide +kernel)
theorem cut_27_2 : checkGrid 10573 10782 275 1000 720 538063 = true := BW.Grid.check (by decide +kernel)
theorem cut_28_0 : checkGrid 10782 10983 185 1000 720 364024 = true := BW.Grid.check (by decide +kernel)
theorem cut_28_1 : checkGrid 10782 10983 200 1000 720 381308 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric013 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_28_2 : checkGrid 10782 10983 275 1000 720 543734 = true := BW.Grid.check (by decide +kernel)
theorem cut_29_0 : checkGrid 10983 11175 185 1000 720 368939 = true := BW.Grid.check (by decide +kernel)
theorem cut_29_1 : checkGrid 10983 11175 200 1000 720 386280 = true := BW.Grid.check (by decide +kernel)
theorem cut_29_2 : checkGrid 10983 11175 275 1000 720 549221 = true := BW.Grid.check (by decide +kernel)
theorem cut_30_0 : checkGrid 11175 11361 185 1000 720 373786 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric014 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_30_1 : checkGrid 11175 11361 200 1000 720 391185 = true := BW.Grid.check (by decide +kernel)
theorem cut_30_2 : checkGrid 11175 11361 275 1000 720 554665 = true := BW.Grid.check (by decide +kernel)
theorem cut_31_0 : checkGrid 11361 11539 185 1000 720 378467 = true := BW.Grid.check (by decide +kernel)
theorem cut_31_1 : checkGrid 11361 11539 200 1000 720 395923 = true := BW.Grid.check (by decide +kernel)
theorem cut_31_2 : checkGrid 11361 11539 275 1000 720 559917 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric015 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_32_0 : checkGrid 11539 11711 185 1000 720 383059 = true := BW.Grid.check (by decide +kernel)
theorem cut_32_1 : checkGrid 11539 11711 200 1000 720 400572 = true := BW.Grid.check (by decide +kernel)
theorem cut_32_2 : checkGrid 11539 11711 275 1000 720 565092 = true := BW.Grid.check (by decide +kernel)
theorem cut_33_0 : checkGrid 11711 11876 185 1000 720 387505 = true := BW.Grid.check (by decide +kernel)
theorem cut_33_1 : checkGrid 11711 11876 200 1000 720 405074 = true := BW.Grid.check (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end
