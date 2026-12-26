/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP51Zone
public import WitsBenchmark.V14NewRapidRows60Grid
public import WitsBenchmark.V14CP49Uniform

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem cap (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s) (hS : s < 60)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have hd := (FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn).le
  rcases le_or_gt j 180 with hj|hj
  · exact Rows60.gate_cap hn.gate hj hd
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have ht := Calc.Ray.Late.mid_zone s hs hS j (by omega) (by omega)
  apply lt_of_not_ge
  intro hx
  have he := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at he
  have hd' : ((i-j:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    apply le_max_of_le_left
    apply le_max_of_le_left
    rw [Nat.cast_sub hd]
    unfold floorD node
    linarith
  have hu : 0.04*(Calc.pt 5100)^2 ≤ minPrice i j k := by
    unfold minPrice
    apply le_max_of_le_right
    have hg := pow_le_pow_left₀ (by positivity) hd' 2
    unfold floorV minEffort Calc.pt
    linarith only [he,hg]
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hh := (full_bill hp (by omega) hr ht hu).trans_le hy
  linarith only [hh,hn.trial,hn.nonneg]


theorem marks {f : ℝ → ℝ} (hi : IncomingData T f r a) (ha : 11.8 < a) :
    Marked.ThreeBounds f a :=
  ⟨fun h => by linarith only [h,ha,le_abs_self a],
   fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
