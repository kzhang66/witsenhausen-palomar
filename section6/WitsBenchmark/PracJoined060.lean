/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric032_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_60 : Window 15531 15639 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 150) 24192153 0 24806751 0 cut_60_0 (by decide +kernel)) (check_window (l := 150) (u := 1600) 24806751 0 26656365 26656365 cut_60_1 (by decide +kernel)))

theorem strip_61 : Window 15639 15762 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24177551 0 24703267 0 cut_61_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24703267 0 26472281 26472281 cut_61_1 (by decide +kernel)))

theorem strip_62 : Window 15762 15847 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 126) 24160859 0 24672768 0 cut_62_0 (by decide +kernel)) (check_window (l := 126) (u := 1600) 24672768 0 26265703 26265703 cut_62_1 (by decide +kernel)))

theorem strip_63 : Window 15847 15947 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24149287 0 24668517 0 cut_63_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24668517 0 26124819 26124819 cut_63_1 (by decide +kernel)))

theorem strip_64 : Window 15947 16044 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24135634 0 24653740 0 cut_64_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24653740 0 25960996 25960996 cut_64_1 (by decide +kernel)))

theorem strip_65 : Window 16044 16138 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24122351 0 24643480 0 cut_65_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24643480 0 25804039 25804039 cut_65_1 (by decide +kernel)))

theorem strip_66 : Window 16138 16230 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24109443 0 24625400 0 cut_66_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24625400 0 25653737 25653737 cut_66_1 (by decide +kernel)))

theorem strip_67 : Window 16230 16318 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 130) 24096774 0 24619890 0 cut_67_0 (by decide +kernel)) (check_window (l := 130) (u := 1600) 24619890 0 25508318 25508318 cut_67_1 (by decide +kernel)))

theorem strip_68 : Window 16318 16404 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24084625 0 24602643 0 cut_68_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24602643 0 25370757 25370757 cut_68_1 (by decide +kernel)))

theorem strip_69 : Window 16404 16488 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24072722 0 24589764 0 cut_69_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24589764 0 25237747 25237747 cut_69_1 (by decide +kernel)))

theorem strip_70 : Window 16488 16583 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24061068 0 24540539 0 cut_70_0 (by decide +kernel)) (check_window (l := 120) (u := 1600) 24540539 0 25109171 25109171 cut_70_1 (by decide +kernel)))

theorem strip_71 : Window 16583 16695 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24047856 0 24530381 0 cut_71_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24530381 0 24965326 24965326 cut_71_1 (by decide +kernel)))

theorem strip_72 : Window 16695 16784 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24032236 0 24505480 0 cut_72_0 (by decide +kernel)) (check_window (l := 119) (u := 1600) 24505480 0 24797844 24797844 cut_72_1 (by decide +kernel)))

theorem strip_73 : Window 16784 16869 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24019789 0 24500176 0 cut_73_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24500176 0 24666349 24666349 cut_73_1 (by decide +kernel)))

theorem strip_74 : Window 16869 16972 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24007875 0 24487358 0 cut_74_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24487358 0 24542060 24542060 cut_74_1 (by decide +kernel)))

theorem interval_60 : Window 15531 16972 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_60 (Window.distance strip_61 strip_62)) (Window.distance (Window.distance strip_63 strip_64) (Window.distance strip_65 strip_66))) (Window.distance (Window.distance (Window.distance strip_67 strip_68) (Window.distance strip_69 strip_70)) (Window.distance (Window.distance strip_71 strip_72) (Window.distance strip_73 strip_74))))

end Wits.Gaussian.Local.Low.GridBound
