/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.PracPocketPattern

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo Real
theorem tail_ratio (hp : p.σ = 5) (hd : 0 < d) :
    StrictAnti (fun x => Geo.tail p (x+d)/Geo.tail p x) := by
  let f := fun x => log (Geo.tail p (x+d))-log (Geo.tail p x)
  have hv : StrictAnti f := by
    apply strictAnti_of_deriv_neg
    intro r
    have had : HasDerivAt (fun x => x+d) (1:ℝ) r := (hasDerivAt_id' r).add_const d
    have hx := (log_diff hp ((fun x : ℝ => x+d) r)).comp r had
    have he : HasDerivAt f (-hazard p (r+d)*1 - -hazard p r) r :=
      hx.sub (log_diff hp r)
    rw [he.deriv]
    linarith only [hazard_mono hp (show r < r+d by linarith)]
  intro a b hab
  have h := hv hab
  unfold f at h
  rw [← Real.log_div (tpos p (b+d)).ne' (tpos p b).ne',
    ← Real.log_div (tpos p (a+d)).ne' (tpos p a).ne'] at h
  exact (Real.log_lt_log_iff (div_pos (tpos p _) (tpos p _))
    (div_pos (tpos p _) (tpos p _))).mp h

theorem ratio_to_share {A B C D : ℝ} (ha : 0 < A) (_hb : 0 < B) (hc : 0 < C) (_hd : 0 < D)
    (hm : B < A) (hn : D < C) (hr : D/C ≤ B/A) :
    D/(C-D) ≤ B/(A-B) := by
  rw [div_le_div_iff₀ (sub_pos.mpr hn) (sub_pos.mpr hm)]
  rw [div_le_div_iff₀ hc ha] at hr
  linarith only [hr]
end Wits.Gaussian.V14.PacketEstimate
