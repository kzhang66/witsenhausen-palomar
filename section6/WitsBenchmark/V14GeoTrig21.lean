/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTrig14

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}

theorem deg15 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200)) _ (by norm_num) deg14 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000))) using 1
  ring

theorem deg16 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000)) _ (by norm_num) deg15 hz
  intro z
  convert ((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg17 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z)) _ (by norm_num) deg16 hz
  intro z
  convert ((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (Real.hasDerivAt_sin z)) using 1
  ring

theorem deg18 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000))
    (d:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z)) _ (by norm_num) deg17 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (((hasDerivAt_id' z).pow 18).div_const 6402373705728000))) using 1
  ring

theorem deg19 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000)) _ (by norm_num) deg18 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (((hasDerivAt_id' z).pow 19).div_const 121645100408832000))) using 1
  ring

theorem deg20 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000)) _ (by norm_num) deg19 hz
  intro z
  convert ((((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (((hasDerivAt_id' z).pow 18).div_const 6402373705728000)).add (((hasDerivAt_id' z).pow 20).div_const 2432902008176640000)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg21 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000+z^21/51090942171709440000-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000+z^21/51090942171709440000-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z)) _ (by norm_num) deg20 hz
  intro z
  convert ((((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (((hasDerivAt_id' z).pow 19).div_const 121645100408832000)).add (((hasDerivAt_id' z).pow 21).div_const 51090942171709440000)).sub (Real.hasDerivAt_sin z)) using 1
  ring


end Wits.Gaussian.V14.Geo
