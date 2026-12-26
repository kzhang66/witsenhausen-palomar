/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADWeightCaps

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def gap60 (q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  obsInt false q t i x - obsInt true q t i x
def rate60 (q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  obsRate false q t i x - obsRate true q t i x
def bodyGap (t : ℝ) (i : Fin 13) (x : ℝ) := ampBody t i x*gap60 true t i x
def bodyGapRate (t : ℝ) (i : Fin 13) (x : ℝ) :=
  dotBody t i x*gap60 true t i x+ampBody t i x*rate60 true t i x
def seamGap (t : ℝ) (k : Fin 12) :=
  ampSeam t k*(gap60 false t k.castSucc 1-gap60 false t k.succ (-1))
def seamGapRate (t : ℝ) (k : Fin 12) :=
  dotSeam t k*(gap60 false t k.castSucc 1-gap60 false t k.succ (-1))+
  ampSeam t k*(rate60 false t k.castSucc 1-rate60 false t k.succ (-1))

theorem gap60_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    HasDerivAt (fun t => gap60 q t i x) (rate60 q θ i x) θ :=
  (obs_integral_diff ht hx false q i).sub (obs_integral_diff ht hx true q i)

theorem bodyGap_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => bodyGap t i x) (bodyGapRate θ i x) θ :=
  (ampBody_diff ht.le i x).mul (gap60_diff ht hx true i)

theorem seamGap_diff (ht : |θ-pinned| < 0.004) (k : Fin 12) :
    HasDerivAt (fun t => seamGap t k) (seamGapRate θ k) θ :=
  (ampSeam_diff θ k).mul
    ((gap60_diff ht (by norm_num) false k.castSucc).sub (gap60_diff ht (by norm_num) false k.succ))

theorem bodyGap_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (bodyGap θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (bodyGapRate θ i) (Icc (-1:ℝ) 1) := by
  have ⟨ho,hd⟩ := obs_continuousOn ht false true i
  have ⟨ho',hd'⟩ := obs_continuousOn ht true true i
  have ⟨ha,hb⟩ := ampBody_cont θ i
  exact ⟨ha.continuousOn.mul (ho.sub ho'),(hb.continuousOn.mul (ho.sub ho')).add
    (ha.continuousOn.mul (hd.sub hd'))⟩

end Wits.Gaussian.V13.FixedPath
