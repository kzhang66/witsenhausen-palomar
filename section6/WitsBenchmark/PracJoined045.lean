/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPracNumeric016_M
public import WitsBenchmark.BWPracNumeric032_M
public import WitsBenchmark.PracPriceCut

@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_45 : Window 13710 13851 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24430112 0 24925577 0 cut_45_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 375) 24925577 0 26083367 0 cut_45_1 (by decide +kernel)) (check_window (l := 375) (u := 1600) 26083367 0 30196937 30196937 cut_45_2 (by decide +kernel))))

theorem strip_46 : Window 13851 13987 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24412284 0 24910644 0 cut_46_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 384) 24910644 0 26102511 0 cut_46_1 (by decide +kernel)) (check_window (l := 384) (u := 1600) 26102511 0 29889539 29889539 cut_46_2 (by decide +kernel))))

theorem strip_47 : Window 13987 14118 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24394987 0 24891978 0 cut_47_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 392) 24891978 0 26117537 0 cut_47_1 (by decide +kernel)) (check_window (l := 392) (u := 1600) 26117537 0 29598914 29598914 cut_47_2 (by decide +kernel))))

theorem strip_48 : Window 14118 14245 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24378234 0 24873902 0 cut_48_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 400) 24873902 0 26133141 0 cut_48_1 (by decide +kernel)) (check_window (l := 400) (u := 1600) 26133141 0 29324267 29324267 cut_48_2 (by decide +kernel))))

theorem strip_49 : Window 14245 14368 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24361908 0 24860556 0 cut_49_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 408) 24860556 0 26149179 0 cut_49_1 (by decide +kernel)) (check_window (l := 408) (u := 1600) 26149179 0 29062830 29062830 cut_49_2 (by decide +kernel))))

theorem strip_50 : Window 14368 14487 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24346018 0 24843406 0 cut_50_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 416) 24843406 0 26165671 0 cut_50_1 (by decide +kernel)) (check_window (l := 416) (u := 1600) 26165671 0 28814032 28814032 cut_50_2 (by decide +kernel))))

theorem strip_51 : Window 14487 14631 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24330572 0 24835231 0 cut_51_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 561) 24835231 0 26833831 0 cut_51_1 (by decide +kernel)) (check_window (l := 561) (u := 1600) 26833831 0 28577346 28577346 cut_51_2 (by decide +kernel))))

theorem strip_52 : Window 14631 14770 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24311786 0 24814940 0 cut_52_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 434) 24814940 0 26204377 0 cut_52_1 (by decide +kernel)) (check_window (l := 434) (u := 1600) 26204377 0 28296084 28296084 cut_52_2 (by decide +kernel))))

theorem strip_53 : Window 14770 14901 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 141) 24293557 0 24879929 0 cut_53_0 (by decide +kernel)) (check_window (l := 141) (u := 1600) 24879929 0 28029791 28029791 cut_53_1 (by decide +kernel)))

theorem strip_54 : Window 14901 15028 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 142) 24276292 0 24865285 0 cut_54_0 (by decide +kernel)) (check_window (l := 142) (u := 1600) 24865285 0 27783371 27783371 cut_54_1 (by decide +kernel)))

theorem strip_55 : Window 15028 15135 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 140) 24259477 0 24838446 0 cut_55_0 (by decide +kernel)) (check_window (l := 140) (u := 1600) 24838446 0 27548576 27548576 cut_55_1 (by decide +kernel)))

theorem strip_56 : Window 15135 15239 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 141) 24245252 0 24827121 0 cut_56_0 (by decide +kernel)) (check_window (l := 141) (u := 1600) 24827121 0 27353816 27353816 cut_56_1 (by decide +kernel)))

theorem strip_57 : Window 15239 15339 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 142) 24231375 0 24816161 0 cut_57_0 (by decide +kernel)) (check_window (l := 142) (u := 1600) 24816161 0 27167137 27167137 cut_57_1 (by decide +kernel)))

theorem strip_58 : Window 15339 15436 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 143) 24217985 0 24805720 0 cut_58_0 (by decide +kernel)) (check_window (l := 143) (u := 1600) 24805720 0 26990026 26990026 cut_58_1 (by decide +kernel)))

theorem strip_59 : Window 15436 15531 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 144) 24204955 0 24795657 0 cut_59_0 (by decide +kernel)) (check_window (l := 144) (u := 1600) 24795657 0 26820420 26820420 cut_59_1 (by decide +kernel)))

theorem interval_45 : Window 13710 15531 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_45 (Window.distance strip_46 strip_47)) (Window.distance (Window.distance strip_48 strip_49) (Window.distance strip_50 strip_51))) (Window.distance (Window.distance (Window.distance strip_52 strip_53) (Window.distance strip_54 strip_55)) (Window.distance (Window.distance strip_56 strip_57) (Window.distance strip_58 strip_59))))

end Wits.Gaussian.Local.Low.GridBound
