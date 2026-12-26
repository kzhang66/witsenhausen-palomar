/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoInv_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}

theorem deg08 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040)) _ (by norm_num) deg07 hz
  intro z
  convert ((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg09 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-(cos z)) _ (by norm_num) deg08 hz
  intro z
  convert ((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin z)) using 1
  ring

theorem deg10 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800))
    (d:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-(sin z)) _ (by norm_num) deg09 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800))) using 1
  ring

theorem deg11 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800)) _ (by norm_num) deg10 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800))) using 1
  ring

theorem deg12 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800)) _ (by norm_num) deg11 hz
  intro z
  convert ((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg13 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-(cos z)) _ (by norm_num) deg12 hz
  intro z
  convert ((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (Real.hasDerivAt_sin z)) using 1
  ring

theorem deg14 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200))
    (d:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-(sin z)) _ (by norm_num) deg13 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200))) using 1
  ring


end Wits.Gaussian.V14.Geo
