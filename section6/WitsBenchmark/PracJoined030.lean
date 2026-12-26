/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric000_M
public import WitsBenchmark.BWPracNumeric016_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_30 : Window 11175 11361 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24730565 0 25250386 0 cut_30_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 363) 25250386 0 26411433 0 cut_30_1 (by decide +kernel)) (check_window (l := 363) (u := 1600) 26411433 0 34032312 0 cut_30_2 (by decide +kernel))))

theorem strip_31 : Window 11361 11539 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24709925 0 25232544 0 cut_31_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 373) 25232544 0 26433953 0 cut_31_1 (by decide +kernel)) (check_window (l := 373) (u := 1600) 26433953 0 33963998 0 cut_31_2 (by decide +kernel))))

theorem strip_32 : Window 11539 11711 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24689949 0 25210899 0 cut_32_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 382) 25210899 0 26452239 0 cut_32_1 (by decide +kernel)) (check_window (l := 382) (u := 1600) 26452239 0 33898301 0 cut_32_2 (by decide +kernel))))

theorem strip_33 : Window 11711 11876 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24670443 0 25194255 0 cut_33_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 391) 25194255 0 26470969 0 cut_33_1 (by decide +kernel)) (check_window (l := 391) (u := 1600) 26470969 0 33834537 0 cut_33_2 (by decide +kernel))))

theorem strip_34 : Window 11876 12034 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24651545 0 25178249 0 cut_34_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 400) 25178249 0 26490333 0 cut_34_1 (by decide +kernel)) (check_window (l := 400) (u := 1600) 26490333 0 33773122 0 cut_34_2 (by decide +kernel))))

theorem strip_35 : Window 12034 12187 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24633282 0 25158449 0 cut_35_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 409) 25158449 0 26510378 0 cut_35_1 (by decide +kernel)) (check_window (l := 409) (u := 1600) 26510378 0 33714100 0 cut_35_2 (by decide +kernel))))

theorem strip_36 : Window 12187 12383 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24615444 0 25148013 0 cut_36_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 546) 25148013 0 27171711 0 cut_36_1 (by decide +kernel)) (check_window (l := 546) (u := 1600) 27171711 0 33656759 0 cut_36_2 (by decide +kernel))))

theorem strip_37 : Window 12383 12571 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24592374 0 25131853 0 cut_37_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 558) 25131853 0 27199364 0 cut_37_1 (by decide +kernel)) (check_window (l := 558) (u := 1600) 27199364 0 33432933 33432933 cut_37_2 (by decide +kernel))))

theorem strip_38 : Window 12571 12752 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 125) 24570021 0 25111996 0 cut_38_0 (by decide +kernel)) (Window.risk (check_window (l := 125) (u := 569) 25111996 0 27222694 0 cut_38_1 (by decide +kernel)) (check_window (l := 569) (u := 1600) 27222694 0 32932941 32932941 cut_38_2 (by decide +kernel))))

theorem strip_39 : Window 12752 12926 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24548295 0 25048789 0 cut_39_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 319) 25048789 0 25970144 0 cut_39_1 (by decide +kernel)) (check_window (l := 319) (u := 1600) 25970144 0 32465496 32465496 cut_39_2 (by decide +kernel))))

theorem strip_40 : Window 12926 13095 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 115) 24527224 0 25021660 0 cut_40_0 (by decide +kernel)) (Window.risk (check_window (l := 115) (u := 328) 25021660 0 25986150 0 cut_40_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 25986150 0 32028470 32028470 cut_40_2 (by decide +kernel))))

theorem strip_41 : Window 13095 13257 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24506587 0 25003763 0 cut_41_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 339) 25003763 0 26011883 0 cut_41_1 (by decide +kernel)) (check_window (l := 339) (u := 1600) 26011883 0 31615121 31615121 cut_41_2 (by decide +kernel))))

theorem strip_42 : Window 13257 13413 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24486650 0 24986598 0 cut_42_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 348) 24986598 0 26028954 0 cut_42_1 (by decide +kernel)) (check_window (l := 348) (u := 1600) 26028954 0 31228785 31228785 cut_42_2 (by decide +kernel))))

theorem strip_43 : Window 13413 13564 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24467309 0 24965719 0 cut_43_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 357) 24965719 0 26046616 0 cut_43_1 (by decide +kernel)) (check_window (l := 357) (u := 1600) 26046616 0 30865579 30865579 cut_43_2 (by decide +kernel))))

theorem strip_44 : Window 13564 13710 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24448458 0 24945373 0 cut_44_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 366) 24945373 0 26064745 0 cut_44_1 (by decide +kernel)) (check_window (l := 366) (u := 1600) 26064745 0 30521970 30521970 cut_44_2 (by decide +kernel))))

theorem interval_30 : Window 11175 13710 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_30 (Window.distance strip_31 strip_32)) (Window.distance (Window.distance strip_33 strip_34) (Window.distance strip_35 strip_36))) (Window.distance (Window.distance (Window.distance strip_37 strip_38) (Window.distance strip_39 strip_40)) (Window.distance (Window.distance strip_41 strip_42) (Window.distance strip_43 strip_44))))

end Wits.Gaussian.Local.Low.GridBound
