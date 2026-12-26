/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric000_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_15 : Window 7602 7911 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25075425 0 25639292 0 cut_15_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 328) 25639292 0 26676491 0 cut_15_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 26676491 0 35245889 0 cut_15_2 (by decide +kernel))))

theorem strip_16 : Window 7911 8204 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25049830 0 25611370 0 cut_16_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 339) 25611370 0 26700707 0 cut_16_1 (by decide +kernel)) (check_window (l := 339) (u := 1600) 26700707 0 35150644 0 cut_16_2 (by decide +kernel))))

theorem strip_17 : Window 8204 8482 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 25024770 0 25588802 0 cut_17_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 350) 25588802 0 26725338 0 cut_17_1 (by decide +kernel)) (check_window (l := 350) (u := 1600) 26725338 0 35058264 0 cut_17_2 (by decide +kernel))))

theorem strip_18 : Window 8482 8746 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 25000293 0 25562101 0 cut_18_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 361) 25562101 0 26750461 0 cut_18_1 (by decide +kernel)) (check_window (l := 361) (u := 1600) 26750461 0 34968856 0 cut_18_2 (by decide +kernel))))

theorem strip_19 : Window 8746 8997 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24976431 0 25536080 0 cut_19_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 372) 25536080 0 26776130 0 cut_19_1 (by decide +kernel)) (check_window (l := 372) (u := 1600) 26776130 0 34882454 0 cut_19_2 (by decide +kernel))))

theorem strip_20 : Window 8997 9236 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24953196 0 25515457 0 cut_20_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 383) 25515457 0 26802377 0 cut_20_1 (by decide +kernel)) (check_window (l := 383) (u := 1600) 26802377 0 34799027 0 cut_20_2 (by decide +kernel))))

theorem strip_21 : Window 9236 9464 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24930583 0 25490798 0 cut_21_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 393) 25490798 0 26824049 0 cut_21_1 (by decide +kernel)) (check_window (l := 393) (u := 1600) 26824049 0 34718492 0 cut_21_2 (by decide +kernel))))

theorem strip_22 : Window 9464 9681 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24908575 0 25476155 0 cut_22_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 523) 25476155 0 27478710 0 cut_22_1 (by decide +kernel)) (check_window (l := 523) (u := 1600) 27478710 0 34640718 0 cut_22_2 (by decide +kernel))))

theorem strip_23 : Window 9681 9888 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24887240 0 25452871 0 cut_23_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 533) 25452871 0 27501243 0 cut_23_1 (by decide +kernel)) (check_window (l := 533) (u := 1600) 27501243 0 34565883 0 cut_23_2 (by decide +kernel))))

theorem strip_24 : Window 9888 10126 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24866540 0 25393197 0 cut_24_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 301) 25393197 0 26277629 0 cut_24_1 (by decide +kernel)) (check_window (l := 301) (u := 1600) 26277629 0 34493796 0 cut_24_2 (by decide +kernel))))

theorem strip_25 : Window 10126 10354 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24842328 0 25366941 0 cut_25_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 312) 25366941 0 26301823 0 cut_25_1 (by decide +kernel)) (check_window (l := 312) (u := 1600) 26301823 0 34410112 0 cut_25_2 (by decide +kernel))))

theorem strip_26 : Window 10354 10573 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24818728 0 25341356 0 cut_26_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 322) 25341356 0 26321613 0 cut_26_1 (by decide +kernel)) (check_window (l := 322) (u := 1600) 26321613 0 34329187 0 cut_26_2 (by decide +kernel))))

theorem strip_27 : Window 10573 10782 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24795691 0 25320968 0 cut_27_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 333) 25320968 0 26346813 0 cut_27_1 (by decide +kernel)) (check_window (l := 333) (u := 1600) 26346813 0 34250798 0 cut_27_2 (by decide +kernel))))

theorem strip_28 : Window 10782 10983 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24773377 0 25296777 0 cut_28_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 343) 25296777 0 26367783 0 cut_28_1 (by decide +kernel)) (check_window (l := 343) (u := 1600) 26367783 0 34175424 0 cut_28_2 (by decide +kernel))))

theorem strip_29 : Window 10983 11175 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24751618 0 25277741 0 cut_29_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 353) 25277741 0 26389255 0 cut_29_1 (by decide +kernel)) (check_window (l := 353) (u := 1600) 26389255 0 34102445 0 cut_29_2 (by decide +kernel))))

theorem interval_15 : Window 7602 11175 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_15 (Window.distance strip_16 strip_17)) (Window.distance (Window.distance strip_18 strip_19) (Window.distance strip_20 strip_21))) (Window.distance (Window.distance (Window.distance strip_22 strip_23) (Window.distance strip_24 strip_25)) (Window.distance (Window.distance strip_26 strip_27) (Window.distance strip_28 strip_29))))

end Wits.Gaussian.Local.Low.GridBound
