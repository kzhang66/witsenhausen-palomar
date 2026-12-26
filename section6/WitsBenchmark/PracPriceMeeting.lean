/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracJoinedEdge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j l r : ℤ}

theorem GEdge.missing_counts (e : GEdge h a z i j l r) (hij : j-i < 200)
    (hu : l+r < j-i-1) : 65 ≤ l ∧ 65 ≤ r := by
  have ha := (e.missing (d:=i+l+1) hij (by omega) (by omega)).2.1
  have hz := (e.missing (d:=j-r-1) hij (by omega) (by omega)).2.2
  have h1 := abs_lt.mp e.one
  have h2 := abs_lt.mp e.two
  have h3 : (38:ℝ) ≤ l := by exact_mod_cast e.first.1
  have h4 : (38:ℝ) ≤ r := by exact_mod_cast e.second.1
  unfold site at ha hz h1 h2
  push_cast at ha hz
  rw [lt_abs] at ha hz
  have hl : (65:ℝ) ≤ l := by rcases ha with ha|ha <;> linarith only [ha,h1.1,h1.2,h3]
  have hr : (65:ℝ) ≤ r := by rcases hz with hz|hz <;> linarith only [hz,h2.1,h2.2,h4]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

theorem poly_extend (hw : 0 ≤ w) (hs' : s ≤ 3.49) :
    rawG w s ≤ poly w s := by
  rcases lt_or_ge 3.45 s with h|h
  · rw [rawG,min_eq_right h.le]
    exact (g_up hw (by norm_num) h hs').le
  rw [rawG,min_eq_left h]

theorem meet_law (hu : 0 ≤ u) (hv : v ≤ 0.16) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ≤ 3.49) (ht' : t ≤ 3.49) (hd : 4.6 ≤ s+t)
    (he : poly u s ≤ poly v t) : s-t < 0.942 := by
  by_contra! hx
  have h1 := pow_le_pow_left₀ hs hs' 2
  have h2 := pow_le_pow_left₀ ht ht' 2
  have h3 : 0.942*4.6 ≤ s^2-t^2 := by
    linarith only [mul_le_mul hx hd (by norm_num) (by linarith only [hx])]
  have h4 : 0.038425-0.000008*3.49^2 ≤ 0.038425-0.000004*(s^2+t^2) := by
    linarith only [h1,h2]
  have h5 := mul_le_mul h3 h4 (by norm_num) (by linarith only [h3])
  unfold poly at he
  linarith only [h5,he,h2,mul_nonneg hu (by positivity : 0 ≤ 1+0.003*s^2),
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 1+0.003*t^2)]

theorem meet_midpoint (hu : 0 ≤ u ∧ u ≤ 0.16) (hv : 0 ≤ v ∧ v ≤ 0.16)
    (hx : a ≤ x) (hx' : x ≤ z) (hs : x-a ≤ 3.49) (ht : z-x ≤ 3.49)
    (hd : 4.6 ≤ z-a) (he : poly u (x-a) = poly v (z-x)) :
    |x-(a+z)/2| < 0.471 := by
  have h1 := meet_law hu.1 hv.2 (sub_nonneg.mpr hx) (sub_nonneg.mpr hx') hs ht (by linarith) he.le
  have h2 := meet_law hv.1 hu.2 (sub_nonneg.mpr hx') (sub_nonneg.mpr hx) ht hs (by linarith) he.ge
  exact abs_lt.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end Wits.Gaussian.Local.Sites
