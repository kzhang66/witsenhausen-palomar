/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDenPair_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)

def dc (g k L : ℝ) := (g^2-k^2)*L/2
def endpoint (g k V : ℝ) := (g/k)^3*exp (-V)
def ratioMin (a b k L : ℝ) := min ((a/k)^3) (endpoint b k (dc b k L))

theorem endpoint_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (L : ℝ) :
    0 ≤ ratioMin a b k L := by
  unfold ratioMin endpoint;exact le_min (by positivity) (by positivity)

theorem raised_den (hx : 0 < x) (hy : 0 < y)
    (h1 : dc g k (t^2) ≤ v) (h2 : dc g k ((1-t)^2) ≤ v) :
    den g t x y ≤ exp v*den k t x y := by
  have hh (u : ℝ) (hv : dc g k (u^2) ≤ v) :
      exp (g^2*u^2/2) ≤ exp v*exp (k^2*u^2/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold dc at hv;linarith only [hv]
  rw [den,den,mul_add,← mul_div_assoc,← mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (hh t h1) hx.le)
    (div_le_div_of_nonneg_right (hh (1-t) h2) hy.le)

theorem endpoint_core (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hg : 0 < g)
    (h1 : dc g k (t^2) ≤ v) (h2 : dc g k ((1-t)^2) ≤ v) :
    endpoint g k v*core k t x y ≤ core g t x y := by
  have hd := raised_den hx hy h1 h2
  have h3 := den_pos hx hy g t
  have h4 := den_pos hx hy k t
  rw [core_formula hx hy,core_formula hx hy]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left
    (mul_pos norm_pos (pow_pos hg 3)).le h3 hd)
  unfold endpoint
  rw [Real.exp_neg];field_simp

theorem core_min (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hg : g ∈ Icc a b) (t : ℝ) :
    min (core a t x y) (core b t x y) ≤ core g t x y := by
  have hp := ha.trans_le hg.1
  have hb := hp.trans_le hg.2
  rcases le_total 0 (slope g t x y) with hh|hh
  · refine (min_le_left _ _).trans ?_
    have hu := support_log hx hy hp ha t
    have hv : log (core a t x y) ≤ log (core g t x y) := by
      linarith only [hu,mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hg.1)]
    exact (Real.log_le_log_iff (core_pos hx hy ha t) (core_pos hx hy hp t)).mp hv
  refine (min_le_right _ _).trans ?_
  have hu := support_log hx hy hp hb t
  have hv : log (core b t x y) ≤ log (core g t x y) := by
    linarith only [hu,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hg.2)]
  exact (Real.log_le_log_iff (core_pos hx hy hb t) (core_pos hx hy hp t)).mp hv

end Wits.Gaussian.Local.Charge
