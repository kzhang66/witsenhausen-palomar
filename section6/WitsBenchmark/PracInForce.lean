/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInParts
public import WitsBenchmark.PracTraceSquares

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

def baseCost (t z v : ℝ) :=
  likelihood t z * (((z-t)^2-1)/2*v^2-2*(z-t+t*((z-t)^2-1)/2)*v)

def boundCost (t l η z v : ℝ) :=
  baseCost t z v + l*v^2 + η*(z*v^2-2*v)

theorem evaluated {H : ℝ → ℝ} (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hh : ∀ y, |H y| ≤ 2*|y|+B) (t : ℝ) :
    Avg (fun z => baseCost t z (H z)) (deriv (deriv (R H)) t/2-1) := by
  obtain ⟨hv,hq,hw⟩ := turn_growth hc hb hh (e:=1) (by norm_num) t
  have h0 := avg_bend hv hq hw
  rw [(turn_right_formula hc (forced hc hm hb hh) t 0).2.2,add_zero] at h0
  simp only [turn,one_mul] at h0
  have h1 : Avg (fun z => bend z (-t)) 1 := by
    have ha : Avg (fun z => z^2) 1 := unit_second
    have h2 := ((avg_const 1).plus (Avg.scale (show Avg (fun z => z) 0 from Remote.centered_noise) (2*t))).plus
      ((ha.minus (avg_const 1)).scale (t^2/2))
    refine h2.congr (fun z => ?_) (by ring)
    unfold bend
    ring
  let F := fun z => bend (z-t) (H z-t)-bend (z-t) (-t)
  have he : Avg (fun z => F (t+z)) (deriv (deriv (R H)) t/2-1) := by
    simpa only [F,add_sub_cancel_left] using h0.minus h1
  refine (Avg.tilt (f:=F) (by unfold F bend;fun_prop) he).congr (fun z => ?_) rfl
  unfold F bend baseCost
  ring

theorem weighted {H : ℝ → ℝ} (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hh : ∀ y, |H y| ≤ 2*|y|+B) (t l η : ℝ) :
    Avg (fun z => boundCost t l η z (H z))
      (deriv (deriv (R H)) t/2 - 1 + l*R H 0 + η*deriv (R H) 0) := by
  have h0 := ((evaluated hc hm hb hh t).plus ((avg_zero_risk hc hb hh).scale l)).plus
    ((avg_score hc hb hh).scale η)
  exact h0.congr (fun _ => rfl) rfl

theorem actual_cost (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (r t l η : ℝ) :
    Avg (fun z => boundCost t l η z (p.fit T (T r+z)-T r))
      (deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 + l*R (p.fit T) (T r) - 0.08*η*(T r-r)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hq : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨hv,hd,hw⟩ := turn_growth (post_cont _) hq (Remote.canonical_policy ht).recv (e:=1)
    (by norm_num) (T r)
  have hm : Monotone (turn (p.fit T) (T r) 1) := by
    intro x y hy
    simp only [turn,one_mul]
    exact sub_le_sub (post_mono _ (add_le_add le_rfl hy)) le_rfl
  have hf := actual ht
  have h1 := weighted hv hm hd hw t l η
  have h2 := turn_right_formula (post_cont (p.source.map T)) hf (T r)
  rw [(h2 t).2.2,(h2 0).1,(h2 0).2.1,add_zero] at h1
  have he := Wits.stationary ho (hf.diff _).hasDerivAt
  exact h1.congr (fun _ => by simp only [turn,one_mul,fit]) (by unfold fit at he ⊢;linarith only [congrArg (fun x => η*x) he])

end Wits.Gaussian.Local.Low.Incoming
