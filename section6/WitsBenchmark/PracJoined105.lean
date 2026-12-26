/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric048_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_105 : Window 114456 114808 0 1600 :=
  (check_window (l := 0) (u := 1600) 3617111 3617111 3617111 3617111 cut_105_0 (by decide +kernel))

theorem strip_106 : Window 114808 115200 0 1600 :=
  (check_window (l := 0) (u := 1600) 3606021 3606021 3606021 3606021 cut_106_0 (by decide +kernel))

theorem interval_105 : Window 114456 115200 0 1600 :=
  (Window.distance strip_105 strip_106)

end Wits.Gaussian.Local.Low.GridBound
