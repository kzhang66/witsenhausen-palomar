/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.LocalGeometry
public import Wits.Central

@[expose] public section

/- The comparisons in S6-S11. External enclosures for the panels and
   rectangles are hypotheses. All decimals below are exact rationals. -/
open Set
noncomputable section
namespace Wits.Switches
open Wits.Variation
set_option maxHeartbeats 1200000

theorem offset {x l r rl rr bl br : ℝ}
    (he : 0.04*(x-l)^2+rl-bl = 0.04*(x-r)^2+rr-br) :
    0.08*(r-l)*(x-(l+r)/2) = rr-rl+bl-br := by linarith

theorem central_offset {l e : ℝ} (hl : 6.193 ≤ l) (hu : l ≤ 7.222)
    (he : |e| ≤ l/2)
    (hc : 0.958*(l/2+|e|)^2-0.979*(l/2-|e|)^2 ≤ 4) :
    |e| < 0.36 := by
  by_contra! ht
  have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hq := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1.937*l-0.021*(|e|+0.36) by linarith)
  linarith

theorem phase_twelve {I j c t : ℝ}
    (hc : 2*t^2/(3.29462462351828166^2) ≤ 1+c)
    (hj : I+1.17127e-16+2.05e-7*(1+c)-2.602e-16*t ≤ j) :
    I+1.1e-16+2e-7*(1+c) ≤ j := by
  rw [div_le_iff₀ (by norm_num)] at hc
  linarith [sq_nonneg (t-1.5e-7),sq_nonneg t]

theorem phase_thirteen {I s d : ℝ} {j : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ j (d+t*(s-d)) ∧
      DifferentiableAt ℝ (deriv j) (d+t*(s-d)) ∧ 2.0375e-7 ≤ deriv (deriv j) (d+t*(s-d)))
    (he : |deriv j d| ≤ 1e-24) (hi : I-j d ≤ 4.32113e-23) :
    I-4.324e-23+1e-7*(s-d)^2 ≤ j s := by
  have h := phase hd he
  rw [← sq_abs (s-d)]
  linarith [sq_nonneg (|s-d|-1e-24/3.75e-9)]

theorem curvature_from_pairs {F m : ℝ → ℝ} {w : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
      deriv (deriv F) t = 0.08*w^2 + deriv (deriv m) t)
    (hpair : ∀ t ∈ Icc (0:ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      deriv (deriv m) t / 2 = a/4+b/12) :
    ∀ t ∈ Icc (0:ℝ) 1, 0.04*w^2 ≤ deriv (deriv F) t/2 := by
  intro t ht
  linarith [(curved_fit hd hpair t ht).2.2]

def energy (u v w : ℝ) := 0.017*u^2+0.060*v^2+0.007*w^2
theorem residual {J I D j u v w V A z dc ε δ : ℝ}
    (he : V^2 = u^2+v^2)
    (hl : j+0.020*u^2+0.063*v^2+0.008*w^2-5.6*A*V-2*A*w-dc*z*V ≤ D)
    (hu : D ≤ J+δ) (hε : 4920*A^2+(dc*z)^2/0.004 ≤ ε) :
    I-J+energy u v w ≤ I-j+ε+δ := by
  ring_nf at hε
  unfold energy
  linarith [sq_nonneg (0.002*V-2.8*A),sq_nonneg (0.001*w-A),sq_nonneg (0.002*V-dc*z)]

theorem phase_budget :
    (4920:ℝ)*(1e-12)^2+(11316*(5e-11)^2+1.35*1e-11)^2/0.004 ≤ 6e-20 ∧
    (4920:ℝ)*(3e-12)^2+(11316*(5e-11)^2+1.5*3e-12)^2/0.004 ≤ 6e-20 ∧
    (4920:ℝ)*(1e-14)^2+(11316*(5e-11)^2+1.5*1e-14)^2/0.004 ≤ 7e-25 := by
  exact ⟨by norm_num,by norm_num,by norm_num⟩

theorem transfer_end {t u v w : ℝ}
    (hb : 1e-7*t^2+energy u v w ≤ 1.18e-22) :
    |t| < 3.45e-8 ∧ |w| < 1.30e-10 ∧ Real.sqrt (u^2+v^2) < 8.35e-11 ∧
      |w|+2.8*Real.sqrt (u^2+v^2) < 3.65e-10 := by
  unfold energy at hb
  have hs := Real.sq_sqrt (show 0 ≤ u^2+v^2 by positivity)
  have h₁ : |t| < 3.45e-8 := by
    by_contra! h
    linarith [sq_abs t,sq_nonneg u,sq_nonneg v,sq_nonneg w,
      pow_le_pow_left₀ (by norm_num) h 2]
  have h₂ : |w| < 1.30e-10 := by
    by_contra! h
    linarith [sq_abs w,sq_nonneg u,sq_nonneg v,sq_nonneg t,
      pow_le_pow_left₀ (by norm_num) h 2]
  have h₃ : Real.sqrt (u^2+v^2) < 8.35e-11 := by
    by_contra! h
    linarith [sq_nonneg v,sq_nonneg w,sq_nonneg t,pow_le_pow_left₀ (by norm_num) h 2]
  exact ⟨h₁,h₂,h₃,by linarith⟩

theorem terminal_transfer {u e : ℝ}
    (h₁ : 44.5916-1.39*3.45e-8-0.045*0.00189-0.03-0.074*0.5 ≤ u)
    (h₂ : u ≤ 44.5918+1.39*3.45e-8+0.045*(0.5+0.00189)+0.03)
    (h₃ : 0 ≤ e-u) (h₄ : e-u < 0.50) :
    44.49 < u ∧ u < 44.66 ∧ 44.49 < e ∧ e < 45.20 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem no_seventh {r D cost : ℝ} (hr : 48.5 ≤ r) (hs : r ≤ 49.4)
    (hd : 3.195 ≤ D) (hu : D ≤ 4.9)
    (incumbent : cost < 0.9408-0.04*((49.4-44.864)^2-(r-44.864)^2))
    (a : r ≤ 49.25 → 0.895 ≤ cost)
    (b : 49.25 ≤ r → r ≤ 49.35 → 0.927 ≤ cost)
    (c : 49.35 ≤ r → 3.195 ≤ D → D ≤ 4.15 → 0.944 ≤ cost)
    (d : 49.35 ≤ r → 4.15 ≤ D → D ≤ 4.9 → 0.9419-0.0003 ≤ cost) : False := by
  have hx : 0 ≤ r-44.864 := by linarith
  by_cases h : r ≤ 49.25
  · linarith [a h,pow_le_pow_left₀ hx (show r-44.864 ≤ 49.25-44.864 by linarith) 2]
  by_cases ht : r ≤ 49.35
  · linarith [b (by linarith) ht,pow_le_pow_left₀ hx (show r-44.864 ≤ 49.35-44.864 by linarith) 2]
  have hcost : cost < 0.9408 := by
    linarith [pow_le_pow_left₀ hx (show r-44.864 ≤ 49.4-44.864 by linarith) 2]
  rcases le_total D 4.15 with h₁|h₂
  · linarith [c (by linarith) hd h₁]
  · linarith [d (by linarith) h₂ hu]

end Wits.Switches
