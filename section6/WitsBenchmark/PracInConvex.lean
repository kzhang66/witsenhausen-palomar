/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInPayment
public import WitsBenchmark.PracInRayCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w : ℤ}

theorem interval_floor (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : covered A b (localH p T r)) (hj : size b.jump ≤ T r-leftSignal T r)
    (hd : T r-r ∈ band b) (h0 : valid A b c j v = true) (h1 : valid A b d (j+1) w = true)
    (hn : j < 24) (hx : t ∈ shortInterval (coord j)) :
    blend (portion (coord j) t) (price v) (price w) ≤ deriv (deriv (R (p.fit T))) (T r+t)/2 := by
  have hg : 0 < size b.jump := by unfold size;have := hh.1.1;positivity
  obtain ⟨hc,hc'⟩ := valid_budget hd h0
  obtain ⟨he,he'⟩ := valid_budget hd h1
  obtain ⟨hi,hb⟩ := whole_mean ht hk hg hj hc he hx
  have hm := central_integral hh hc he hn hx hi
  have hz := (grid_rectangle (i₀:=0) (by norm_num) (by norm_num) hn).1 t hx
  have hs := far_integral hi (fun _ h => far_whole hc he hh.2.2.1 hz hx _ h)
  have ha := (sub_le_sub_right hm 0.0001).trans (hs.trans hb)
  refine le_trans (blend_le (part_unit hx) hc' he') ?_
  unfold net at ha
  simp only [portion,blend] at ha ⊢
  linarith only [ha]

end Wits.Gaussian.Local.Low.Incoming
