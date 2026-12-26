/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum085_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_415 : rateOK 582 21115344422539952128 1706 4 221 68458344989476740371990321108871 := Fast.rate_ok (by decide +kernel)
theorem pay583 : paidTo 583 := nextLine pay582 ⟨receipt computed_415 (by decide +kernel), receipt computed_415 (by decide +kernel), receipt computed_415 (by decide +kernel)⟩
theorem computed_416 : rateOK 583 21115344422539952128 1762 4 191 67238203102905677380617600679847 := Fast.rate_ok (by decide +kernel)
theorem pay584 : paidTo 584 := nextLine pay583 ⟨receipt computed_416 (by decide +kernel), receipt computed_416 (by decide +kernel), receipt computed_416 (by decide +kernel)⟩
theorem computed_417 : rateOK 584 21115344422539952128 1786 4 178 66055010173775609208877527199366 := Fast.rate_ok (by decide +kernel)
theorem pay585 : paidTo 585 := nextLine pay584 ⟨receipt computed_417 (by decide +kernel), receipt computed_417 (by decide +kernel), receipt computed_417 (by decide +kernel)⟩
theorem computed_418 : rateOK 585 21115344422539952128 1806 4 168 64873615048981690542761946313537 := Fast.rate_ok (by decide +kernel)
theorem pay586 : paidTo 586 := nextLine pay585 ⟨receipt computed_418 (by decide +kernel), receipt computed_418 (by decide +kernel), receipt computed_418 (by decide +kernel)⟩
theorem computed_419 : rateOK 586 21115344422539952128 1822 4 161 63723240529827307314391558431988 := Fast.rate_ok (by decide +kernel)
theorem pay587 : paidTo 587 := nextLine pay586 ⟨receipt computed_419 (by decide +kernel), receipt computed_419 (by decide +kernel), receipt computed_419 (by decide +kernel)⟩
theorem computed_420 : rateOK 587 21115344422539952128 1834 4 155 62583776036191737433294040300075 := Fast.rate_ok (by decide +kernel)
theorem pay588 : paidTo 588 := nextLine pay587 ⟨receipt computed_420 (by decide +kernel), receipt computed_420 (by decide +kernel), receipt computed_420 (by decide +kernel)⟩
theorem computed_421 : rateOK 588 21115344422539952128 1846 4 149 61432950614497172119497155107084 := Fast.rate_ok (by decide +kernel)
theorem pay589 : paidTo 589 := nextLine pay588 ⟨receipt computed_421 (by decide +kernel), receipt computed_421 (by decide +kernel), receipt computed_421 (by decide +kernel)⟩
theorem computed_422 : rateOK 589 21115344422539952128 1854 4 145 60339257870389724689250807363333 := Fast.rate_ok (by decide +kernel)
theorem pay590 : paidTo 590 := nextLine pay589 ⟨receipt computed_422 (by decide +kernel), receipt computed_422 (by decide +kernel), receipt computed_422 (by decide +kernel)⟩
theorem computed_423 : rateOK 590 21115344422539952128 1862 4 141 59246117839307891001603792878619 := Fast.rate_ok (by decide +kernel)
theorem pay591 : paidTo 591 := nextLine pay590 ⟨receipt computed_423 (by decide +kernel), receipt computed_423 (by decide +kernel), receipt computed_423 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
