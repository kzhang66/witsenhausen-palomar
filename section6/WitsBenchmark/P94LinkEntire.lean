/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94LinkRead
public import WitsBenchmark.P94AllVouchers

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters}

theorem linked_columns (j : ℕ) (hl : 86 ≤ j) (hu : j < 167) : ClosedColumn j :=
  close_voucher hu (Isolated.all_vouchers j hl hu)

theorem linked_payment (hp : p.σ=5) : PaidRange p 86 167 :=
  by_columns hp linked_columns

theorem linked_entire (hp : p.σ=5) : Opening.Entire p :=
  (entire_iff_paid p).mpr (linked_payment hp)
end Wits.Gaussian.V14.P1B94
end
