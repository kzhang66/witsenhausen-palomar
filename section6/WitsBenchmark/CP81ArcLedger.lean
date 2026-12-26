/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcGroup096
public import WitsBenchmark.CP81ArcGroup120
public import WitsBenchmark.CP81ArcGroup144
public import WitsBenchmark.CP81ArcGroup168
public import WitsBenchmark.CP81ArcGroup192
public import WitsBenchmark.CP81ArcGroup216
public import WitsBenchmark.CP81ArcGroup240
public import WitsBenchmark.CP81ArcGroup264
public import WitsBenchmark.CP81ArcGroup288
public import WitsBenchmark.CP81ArcGroup312
public import WitsBenchmark.CP81ArcGroup336
public import WitsBenchmark.CP81ArcGroup360
public import WitsBenchmark.CP81ArcGroup384
public import WitsBenchmark.CP81ArcGroup408
public import WitsBenchmark.CP81ArcGroup432
public import WitsBenchmark.CP81ArcGroup456
public import WitsBenchmark.CP81ArcGroup480
public import WitsBenchmark.CP81ArcGroup504
public import WitsBenchmark.CP81ArcGroup528
public import WitsBenchmark.CP81ArcGroup552

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Twin.Finish
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false

noncomputable def total := slide7 massDummy 925 + ((((slide7 mass0 2105 + (slide7 mass12 2113 + slide7 mass24 2132)) + ((slide7 mass36 2149 + slide7 mass48 3213) + (slide7 mass60 3219 + slide7 mass72 3231))) + ((slide7 mass84 3243 + (slide7 lump96 4231 + slide7 lump120 4248)) + ((slide7 lump144 5186 + slide7 lump168 5203) + (slide7 lump192 6097 + slide7 lump216 6113)))) + (((slide7 lump240 6984 + (slide7 lump264 7000 + slide7 lump288 7870)) + ((slide7 lump312 7887 + slide7 lump336 8781) + (slide7 lump360 8797 + slide7 lump384 9736))) + ((slide7 lump408 9752 + (slide7 lump432 10752 + slide7 lump456 10769)) + ((slide7 lump480 11843 + slide7 lump504 11861) + (slide7 lump528 13019 + slide7 lump552 13026)))))

theorem ledger : ledger7 cooling H K rows total ∧ ∀ p ∈ back, passes7 cooling H K p := by
  have assembled := (both (both (both (both (ticket pair0) (both (ticket pair12) (ticket pair24))) (both (both (ticket pair36) (ticket pair48)) (both (ticket pair60) (ticket pair72)))) (both (both (ticket pair84) (both completeGroup96 completeGroup120)) (both (both completeGroup144 completeGroup168) (both completeGroup192 completeGroup216)))) (both (both (both completeGroup240 (both completeGroup264 completeGroup288)) (both (both completeGroup312 completeGroup336) (both completeGroup360 completeGroup384))) (both (both completeGroup408 (both completeGroup432 completeGroup456)) (both (both completeGroup480 completeGroup504) (both completeGroup528 completeGroup552)))))
  have h1 := ledger7_append (acc7_ledger one) assembled.1
  have h2 := assembled.2
  have hr : rows = [dummy] ++ front := by rw [rows,List.singleton_append]
  simp only [List.map_append,List.append_assoc] at h1 h2
  constructor
  · rw [hr]
    unfold front total
    simp only [List.map_append,List.append_assoc]
    exact h1
  · unfold back
    simp only [List.map_append,List.append_assoc]
    exact h2


end Wits.Gaussian.V14.Phase.Twin.Finish
