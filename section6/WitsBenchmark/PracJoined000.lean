/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric000_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_0 : Window 0 1179 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 131) 25396826 0 26046754 0 cut_0_0 (by decide +kernel)) (Window.risk (check_window (l := 131) (u := 405) 26046754 0 27519780 0 cut_0_1 (by decide +kernel)) (check_window (l := 405) (u := 1600) 27519780 0 36529681 0 cut_0_2 (by decide +kernel))))

theorem strip_1 : Window 1179 2057 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 25388802 0 26027719 0 cut_1_0 (by decide +kernel)) (Window.risk (check_window (l := 129) (u := 410) 26027719 0 27537104 0 cut_1_1 (by decide +kernel)) (check_window (l := 410) (u := 1600) 27537104 0 36495400 0 cut_1_2 (by decide +kernel))))

theorem strip_2 : Window 2057 2779 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 25372448 0 26004597 0 cut_2_0 (by decide +kernel)) (Window.risk (check_window (l := 128) (u := 418) 26004597 0 27559874 0 cut_2_1 (by decide +kernel)) (check_window (l := 418) (u := 1600) 27559874 0 36425925 0 cut_2_2 (by decide +kernel))))

theorem strip_3 : Window 2779 3402 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25352436 0 25977479 0 cut_3_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 318) 25977479 0 26977402 0 cut_3_1 (by decide +kernel)) (check_window (l := 318) (u := 1600) 26977402 0 36341618 0 cut_3_2 (by decide +kernel))))

theorem strip_4 : Window 3402 3953 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25330475 0 25953282 0 cut_4_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 328) 25953282 0 27003517 0 cut_4_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 27003517 0 36249973 0 cut_4_2 (by decide +kernel))))

theorem strip_5 : Window 3953 4449 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25307486 0 25927962 0 cut_5_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 338) 25927962 0 27028091 0 cut_5_1 (by decide +kernel)) (check_window (l := 338) (u := 1600) 27028091 0 36154991 0 cut_5_2 (by decide +kernel))))

theorem strip_6 : Window 4449 4901 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25283974 0 25902077 0 cut_6_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 348) 25902077 0 27051755 0 cut_6_1 (by decide +kernel)) (check_window (l := 348) (u := 1600) 27051755 0 36058841 0 cut_6_2 (by decide +kernel))))

theorem strip_7 : Window 4901 5317 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25260264 0 25875985 0 cut_7_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 359) 25875985 0 27080346 0 cut_7_1 (by decide +kernel)) (check_window (l := 359) (u := 1600) 27080346 0 35962860 0 cut_7_2 (by decide +kernel))))

theorem strip_8 : Window 5317 5702 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25236549 0 25849898 0 cut_8_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 369) 25849898 0 27103259 0 cut_8_1 (by decide +kernel)) (check_window (l := 369) (u := 1600) 27103259 0 35867827 0 cut_8_2 (by decide +kernel))))

theorem strip_9 : Window 5702 6060 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25213013 0 25824019 0 cut_9_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 380) 25824019 0 27131588 0 cut_9_1 (by decide +kernel)) (check_window (l := 380) (u := 1600) 27131588 0 35774439 0 cut_9_2 (by decide +kernel))))

theorem strip_10 : Window 6060 6393 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 25189781 0 25808298 0 cut_10_0 (by decide +kernel)) (Window.risk (check_window (l := 129) (u := 502) 25808298 0 27775093 0 cut_10_1 (by decide +kernel)) (check_window (l := 502) (u := 1600) 27775093 0 35683140 0 cut_10_2 (by decide +kernel))))

theorem strip_11 : Window 6393 6705 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25167025 0 25734442 0 cut_11_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 286) 25734442 0 26573937 0 cut_11_1 (by decide +kernel)) (check_window (l := 286) (u := 1600) 26573937 0 35594548 0 cut_11_2 (by decide +kernel))))

theorem strip_12 : Window 6705 6998 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25144719 0 25710090 0 cut_12_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 296) 25710090 0 26598053 0 cut_12_1 (by decide +kernel)) (check_window (l := 296) (u := 1600) 26598053 0 35508489 0 cut_12_2 (by decide +kernel))))

theorem strip_13 : Window 6998 7274 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25122918 0 25686297 0 cut_13_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 305) 25686297 0 26617415 0 cut_13_1 (by decide +kernel)) (check_window (l := 305) (u := 1600) 26617415 0 35425107 0 cut_13_2 (by decide +kernel))))

theorem strip_14 : Window 7274 7602 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25101637 0 25667901 0 cut_14_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 316) 25667901 0 26647601 0 cut_14_1 (by decide +kernel)) (check_window (l := 316) (u := 1600) 26647601 0 35344399 0 cut_14_2 (by decide +kernel))))

theorem interval_0 : Window 0 7602 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_0 (Window.distance strip_1 strip_2)) (Window.distance (Window.distance strip_3 strip_4) (Window.distance strip_5 strip_6))) (Window.distance (Window.distance (Window.distance strip_7 strip_8) (Window.distance strip_9 strip_10)) (Window.distance (Window.distance strip_11 strip_12) (Window.distance strip_13 strip_14))))

end Wits.Gaussian.Local.Low.GridBound
