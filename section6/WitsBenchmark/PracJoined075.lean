/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric032_M
public import WitsBenchmark.BWPracNumeric048_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_75 : Window 16972 17079 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 115) 23993403 0 24393119 24393119 cut_75_0 (by decide +kernel)) (check_window (l := 115) (u := 1600) 24393119 24393119 24393119 24393119 cut_75_1 (by decide +kernel)))

theorem strip_76 : Window 17079 17175 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 23978329 0 24240296 24240296 cut_76_0 (by decide +kernel)) (check_window (l := 116) (u := 1600) 24240296 24240296 24240296 24240296 cut_76_1 (by decide +kernel)))

theorem strip_77 : Window 17175 17285 0 1600 :=
  (check_window (l := 0) (u := 1600) 23964769 0 24104804 24104804 cut_77_0 (by decide +kernel))

theorem strip_78 : Window 17285 17417 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 114) 23949193 0 23951403 23951403 cut_78_0 (by decide +kernel)) (check_window (l := 114) (u := 1600) 23951403 23951403 23951403 23951403 cut_78_1 (by decide +kernel)))

theorem strip_79 : Window 17417 17600 0 1600 :=
  (check_window (l := 0) (u := 1600) 23769881 23769881 23769881 23769881 cut_79_0 (by decide +kernel))

theorem strip_80 : Window 17600 17827 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 111) 23522728 23522728 23522728 23522728 cut_80_0 (by decide +kernel)) (check_window (l := 111) (u := 1600) 23522728 23522728 23522728 23522728 cut_80_1 (by decide +kernel)))

theorem strip_81 : Window 17827 18159 0 1600 :=
  (check_window (l := 0) (u := 1600) 23223201 23223201 23223201 23223201 cut_81_0 (by decide +kernel))

theorem strip_82 : Window 18159 18601 0 1600 :=
  (check_window (l := 0) (u := 1600) 22798613 22798613 22798613 22798613 cut_82_0 (by decide +kernel))

theorem strip_83 : Window 18601 19462 0 1600 :=
  (check_window (l := 0) (u := 1600) 22256868 22256868 22256868 22256868 cut_83_0 (by decide +kernel))

theorem strip_84 : Window 19462 20982 0 1600 :=
  (check_window (l := 0) (u := 1600) 21272223 21272223 21272223 21272223 cut_84_0 (by decide +kernel))

theorem strip_85 : Window 20982 24174 0 1600 :=
  (check_window (l := 0) (u := 1600) 19731199 19731199 19731199 19731199 cut_85_0 (by decide +kernel))

theorem strip_86 : Window 24174 30877 0 1600 :=
  (check_window (l := 0) (u := 1600) 17125838 17125838 17125838 17125838 cut_86_0 (by decide +kernel))

theorem strip_87 : Window 30877 44953 0 1600 :=
  (check_window (l := 0) (u := 1600) 13408039 13408039 13408039 13408039 cut_87_0 (by decide +kernel))

theorem strip_88 : Window 44953 62749 0 1600 :=
  (check_window (l := 0) (u := 1600) 9209619 9209619 9209619 9209619 cut_88_0 (by decide +kernel))

theorem strip_89 : Window 62749 76970 0 1600 :=
  (check_window (l := 0) (u := 1600) 6597715 6597715 6597715 6597715 cut_89_0 (by decide +kernel))

theorem interval_75 : Window 16972 76970 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_75 (Window.distance strip_76 strip_77)) (Window.distance (Window.distance strip_78 strip_79) (Window.distance strip_80 strip_81))) (Window.distance (Window.distance (Window.distance strip_82 strip_83) (Window.distance strip_84 strip_85)) (Window.distance (Window.distance strip_86 strip_87) (Window.distance strip_88 strip_89))))

end Wits.Gaussian.Local.Low.GridBound
