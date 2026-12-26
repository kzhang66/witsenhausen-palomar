/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94LinkMap

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

open Identical
theorem read_using_map {i j u : ℕ} {p : Parameters} (hp : p.σ = 5) (hi : i < 74) (hu : j < 167)
    (h : Debit.Amount i j u) : Geo.Opening.testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  have h73 : i ≤ 73 := by omega
  have h166 : j ≤ 166 := by omega
  simp only [Debit.Amount, Debit.Point, Debit_RangePrice_mark, Debit_Wide_settled,
    Debit_Peak_settled, Debit_Drop_settled, Debit_Weighted_first, Debit_Weighted_second,
    Debit_RangePrice_first, Debit_RangePrice_second, Debit_dCode, Debit_rCode, Debit_sCode,
    Debit_vCode, Debit_settled] at h
  split at h
  · rcases h with ⟨hm,hx⟩ | ⟨hm,hx⟩
    · exact FrontObs.Wide.lower_columns_weighted (i:=i) (j:=j) (u:=u) hp h73 hm h166 hx
    · exact FrontObs.Peak.upper_debit_weighted (i:=i) (j:=j) (u:=u) hp h73 h166 hm hx
  split at h
  · exact FrontObs.Drop.upper_debit_weighted (i:=i) (j:=j) (u:=u) hp h73 h166 h
  split at h
  · exact FrontObs.RangePrice.upper_debit_range (i:=i) (j:=j) (u:=u) hp h73 h166 h
  exact FrontObs.upper_debit (i:=i) (j:=j) hp h73 (by omega) h166
    (FrontObs.rCode i j) (FrontObs.sCode i j) (FrontObs.dCode j) (FrontObs.vCode i j)
    u rfl rfl rfl rfl h

end Wits.Gaussian.V14.P1B94
end
