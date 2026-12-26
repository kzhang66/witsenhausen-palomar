/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum003_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_246 : rateOK 440 1648721270700090112 1690 8 86 78541177912691891715045148605643 := Fast.rate_ok (by decide +kernel)
theorem pay441 : paidTo 441 := nextLine pay440 ⟨receipt computed_246 (by decide +kernel), receipt computed_246 (by decide +kernel), receipt computed_246 (by decide +kernel)⟩
theorem computed_247 : rateOK 441 1648721270700090112 1682 8 89 77769292441090460843834206353122 := Fast.rate_ok (by decide +kernel)
theorem pay442 : paidTo 442 := nextLine pay441 ⟨receipt computed_247 (by decide +kernel), receipt computed_247 (by decide +kernel), receipt computed_247 (by decide +kernel)⟩
theorem computed_248 : rateOK 442 1648721270700090112 1666 8 92 76967331444914249929094785115378 := Fast.rate_ok (by decide +kernel)
theorem pay443 : paidTo 443 := nextLine pay442 ⟨receipt computed_248 (by decide +kernel), receipt computed_248 (by decide +kernel), receipt computed_248 (by decide +kernel)⟩
theorem computed_249 : rateOK 443 1733253017867354880 1650 8 97 78080285862775398148544937590655 := Fast.rate_ok (by decide +kernel)
theorem pay444 : paidTo 444 := nextLine pay443 ⟨receipt computed_249 (by decide +kernel), receipt computed_249 (by decide +kernel), receipt computed_249 (by decide +kernel)⟩
theorem computed_250 : rateOK 444 1733253017867354880 1634 8 102 77261218389845728156274508796251 := Fast.rate_ok (by decide +kernel)
theorem pay445 : paidTo 445 := nextLine pay444 ⟨receipt computed_250 (by decide +kernel), receipt computed_250 (by decide +kernel), receipt computed_250 (by decide +kernel)⟩
theorem computed_251 : rateOK 445 1733253017867354880 1594 8 111 76476529655536697147174405496904 := Fast.rate_ok (by decide +kernel)
theorem pay446 : paidTo 446 := nextLine pay445 ⟨receipt computed_251 (by decide +kernel), receipt computed_251 (by decide +kernel), receipt computed_251 (by decide +kernel)⟩
theorem computed_252 : rateOK 446 1733253017867354880 1506 8 134 75689466886910212098715492195186 := Fast.rate_ok (by decide +kernel)
theorem pay447 : paidTo 447 := nextLine pay446 ⟨receipt computed_252 (by decide +kernel), receipt computed_252 (by decide +kernel), receipt computed_252 (by decide +kernel)⟩
theorem computed_253 : rateOK 447 1822118800390466304 1706 4 167 153501868326830178785776205007156 := Fast.rate_ok (by decide +kernel)
theorem pay448 : paidTo 448 := nextLine pay447 ⟨receipt computed_253 (by decide +kernel), receipt computed_253 (by decide +kernel), receipt computed_253 (by decide +kernel)⟩
theorem computed_254 : rateOK 448 1822118800390466304 1698 4 171 151883581713183542563453406971201 := Fast.rate_ok (by decide +kernel)
theorem pay449 : paidTo 449 := nextLine pay448 ⟨receipt computed_254 (by decide +kernel), receipt computed_254 (by decide +kernel), receipt computed_254 (by decide +kernel)⟩
theorem computed_255 : rateOK 449 1822118800390466304 1690 4 176 150305663952941001310172081624044 := Fast.rate_ok (by decide +kernel)
theorem pay450 : paidTo 450 := nextLine pay449 ⟨receipt computed_255 (by decide +kernel), receipt computed_255 (by decide +kernel), receipt computed_255 (by decide +kernel)⟩
theorem computed_256 : rateOK 450 1822118800390466304 1682 4 181 148689408484663167001277367967643 := Fast.rate_ok (by decide +kernel)
theorem pay451 : paidTo 451 := nextLine pay450 ⟨receipt computed_256 (by decide +kernel), receipt computed_256 (by decide +kernel), receipt computed_256 (by decide +kernel)⟩
theorem computed_257 : rateOK 451 1822118800390466304 1670 4 187 147088766482301435645273768069379 := Fast.rate_ok (by decide +kernel)
theorem pay452 : paidTo 452 := nextLine pay451 ⟨receipt computed_257 (by decide +kernel), receipt computed_257 (by decide +kernel), receipt computed_257 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
