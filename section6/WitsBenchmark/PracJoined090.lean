/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric048_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_90 : Window 76970 86671 0 1600 :=
  (check_window (l := 0) (u := 1600) 5378719 5378719 5378719 5378719 cut_90_0 (by decide +kernel))

theorem strip_91 : Window 86671 93051 0 1600 :=
  (check_window (l := 0) (u := 1600) 4776685 4776685 4776685 4776685 cut_91_0 (by decide +kernel))

theorem strip_92 : Window 93051 97227 0 1600 :=
  (check_window (l := 0) (u := 1600) 4449174 4449174 4449174 4449174 cut_92_0 (by decide +kernel))

theorem strip_93 : Window 97227 99967 0 1600 :=
  (check_window (l := 0) (u := 1600) 4258077 4258077 4258077 4258077 cut_93_0 (by decide +kernel))

theorem strip_94 : Window 99967 101770 0 1600 :=
  (check_window (l := 0) (u := 1600) 4141367 4141367 4141367 4141367 cut_94_0 (by decide +kernel))

theorem strip_95 : Window 101770 104767 0 1600 :=
  (check_window (l := 0) (u := 1600) 4067997 4067997 4067997 4067997 cut_95_0 (by decide +kernel))

theorem strip_96 : Window 104767 106774 0 1600 :=
  (check_window (l := 0) (u := 1600) 3951626 3951626 3951626 3951626 cut_96_0 (by decide +kernel))

theorem strip_97 : Window 106774 108123 0 1600 :=
  (check_window (l := 0) (u := 1600) 3877349 3877349 3877349 3877349 cut_97_0 (by decide +kernel))

theorem strip_98 : Window 108123 109658 0 1600 :=
  (check_window (l := 0) (u := 1600) 3828973 3828973 3828973 3828973 cut_98_0 (by decide +kernel))

theorem strip_99 : Window 109658 110699 0 1600 :=
  (check_window (l := 0) (u := 1600) 3775375 3775375 3775375 3775375 cut_99_0 (by decide +kernel))

theorem strip_100 : Window 110699 111723 0 1600 :=
  (check_window (l := 0) (u := 1600) 3739872 3739872 3739872 3739872 cut_100_0 (by decide +kernel))

theorem strip_101 : Window 111723 112613 0 1600 :=
  (check_window (l := 0) (u := 1600) 3705594 3705594 3705594 3705594 cut_101_0 (by decide +kernel))

theorem strip_102 : Window 112613 113349 0 1600 :=
  (check_window (l := 0) (u := 1600) 3676308 3676308 3676308 3676308 cut_102_0 (by decide +kernel))

theorem strip_103 : Window 113349 113852 0 1600 :=
  (check_window (l := 0) (u := 1600) 3652437 3652437 3652437 3652437 cut_103_0 (by decide +kernel))

theorem strip_104 : Window 113852 114456 0 1600 :=
  (check_window (l := 0) (u := 1600) 3636300 3636300 3636300 3636300 cut_104_0 (by decide +kernel))

theorem interval_90 : Window 76970 114456 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_90 (Window.distance strip_91 strip_92)) (Window.distance (Window.distance strip_93 strip_94) (Window.distance strip_95 strip_96))) (Window.distance (Window.distance (Window.distance strip_97 strip_98) (Window.distance strip_99 strip_100)) (Window.distance (Window.distance strip_101 strip_102) (Window.distance strip_103 strip_104))))

end Wits.Gaussian.Local.Low.GridBound
