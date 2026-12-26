/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94LinkMapped

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem read_amount {i j u : ℕ} {p : Parameters} (hp : p.σ = 5) (hi : i < 74) (hu : j < 167)
    (h : Debit.Amount i j u) : Geo.Opening.testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 :=
  read_using_map hp hi hu h

theorem close_voucher {j : ℕ} (hu : j < 167) (h : Isolated.Voucher j) : ClosedColumn j := by
  obtain ⟨A,f,ha,hf⟩ := book_ready h
  refine ⟨restore A,f,ha,?_⟩
  intro p hp i hi hl
  exact read_amount hp hi hu (hf i hi hl)
end Wits.Gaussian.V14.P1B94
end
