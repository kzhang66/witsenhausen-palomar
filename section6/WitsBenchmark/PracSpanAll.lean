/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracJoined000
public import WitsBenchmark.PracJoined015
public import WitsBenchmark.PracJoined030
public import WitsBenchmark.PracJoined045
public import WitsBenchmark.PracJoined060
public import WitsBenchmark.PracJoined075
public import WitsBenchmark.PracJoined090
public import WitsBenchmark.PracJoined105

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem all_windows : Window 0 115200 0 1600 :=
  (Window.distance (Window.distance (Window.distance interval_0 interval_15) (Window.distance interval_30 interval_45)) (Window.distance (Window.distance interval_60 interval_75) (Window.distance interval_90 interval_105)))

end Wits.Gaussian.Local.Low.GridBound
