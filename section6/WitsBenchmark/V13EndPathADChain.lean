/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADPriceControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_raw_diff (ht : |θ-pinned| < 0.004) :
    HasDerivAt phaseCost (∑ i, referenceW (paidRate θ i)) θ := by
  have ha := HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (payable t i))
    (fun i _ => phase_average_diff (f:=fun t => payable t i) (g:=fun t => paidRate t i)
      ht (fun _ h => pay_regular h.le i) (fun _ h _ hx => paidRate_diff h hx i)
      (fun _ h _ hx => pay_uniform h.le hx i))
  apply ha.congr_of_eventuallyEq
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
  exact phaseCost_formula (hh t hp)

def spaceRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*rowG (fitted0 θ) θ i x*argZ θ i x -
    2*0.04*(cellSeries θ i x-argX θ i x)*(phaseLength θ i/2)
def fluxPhase (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argV θ i x * sourcePdf (argX θ i x) * nominalPrice θ i x
def fluxSlope (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*nominalPrice θ i x + argV θ i x*sourcePdf (argX θ i x)*spaceRate θ i x

theorem space_price_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (nominalPrice θ i) (spaceRate θ i x) x := by
  have hd := row_deriv (phase_receiver_cont ht) (by norm_num : (0:ℝ) ≤ 45)
    (fun y => (wide_fit ht y).trans (le_add_of_nonneg_left (by positivity)))
    0.04 (argX θ i x) (cellSeries θ i x)
  have hu := argZ_diff θ i x
  have hx := argX_space θ i x
  have he := ((hd.comp x hu).fun_sub (((hu.sub_const (argX θ i x)).fun_pow 2).const_mul (0.04:ℝ))).fun_add
    (((hu.fun_sub hx).fun_pow 2).const_mul (0.04:ℝ))
  convert he using 1
  · funext z
    simp only [Function.comp_apply,nominalPrice,rowPrice]
    ring
  unfold spaceRate rowG argX
  ring

theorem flux_phase_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fluxPhase θ i) (fluxSlope θ i x) x :=
  (rateW_divergence θ i x).mul (space_price_diff ht i x)

end Wits.Gaussian.V13.FixedPath
