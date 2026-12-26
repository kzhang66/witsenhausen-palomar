/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterE22Weights

@[expose] public section

/-! ### V14OuterE22Floor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Lift13
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ : ℝ}

def span : Fin 11 → ℤ := ![40378,31978,24175,16878,9969,3300,9969,16878,24175,31978,40378]
def floorD : Fin 11 → ℤ :=
  ![6759277513,1285584462573633,8221028728143627264,3287787649637062017024,
    134280829792911613755392,788200557181704521908224,134280829792911613755392,
    3287787649637062017024,8221028728143627264,1285584462573633,6759277513]
def exponentD (i : Fin 11) : ℤ := -((span i)^2+99)/100

theorem check_span : ∀ i : Fin 11,
    Outer.lower phaseB 7500 (-10*span i) (minus (cuts (free i)) []) = true ∧
    Outer.lower phaseB 7500 (-10*span i) (minus [] (cuts (free i))) = true := by decide +kernel

theorem check_floor : ∀ i : Fin 11,
    100*exponentD i ≤ -(span i)^2 ∧ 0 ≤ Gap.Lift.e (exponentD i) ∧
    floorD i * 1000000000000000^4 ≤ (unitsH:ℤ)*(Gap.Lift.e (exponentD i))^4 := by decide +kernel

theorem interval (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    |refcut θ (free i)| ≤ (span i:ℝ)/1000 := by
  have h₁ := lower13 (small_argument hθ) (check_span i).1
  have h₂ := lower13 (small_argument hθ) (check_span i).2
  rw [show curve [] (argument θ) = 0 from rfl] at h₁ h₂
  change |curve (cuts (free i)) (argument θ)| ≤ _
  push_cast at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

theorem floor_lower (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    (floorD i:ℝ)/(unitsH:ℝ) ≤ Real.exp (-((refcut θ (free i))^2)/50) := by
  have hk := (Int.cast_le (R:=ℝ)).mpr (check_floor i).1
  have hn := (Int.cast_le (R:=ℝ)).mpr (check_floor i).2.1
  have hc := (Int.cast_le (R:=ℝ)).mpr (check_floor i).2.2
  push_cast at hk hn hc
  have hh := pow_le_pow_left₀ (div_nonneg hn (by norm_num : (0:ℝ) ≤ 1000000000000000))
    (Gap.Lift.down (exponentD i)) 4
  rw [←Real.exp_nat_mul,div_pow] at hh
  push_cast at hh
  refine le_trans ?_ (hh.trans (Real.exp_le_exp.mpr ?_))
  · rw [div_le_div_iff₀ units_positive (by positivity)]
    linarith only [hc]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (interval hθ i) 2
  rw [sq_abs] at hs
  linarith only [hk,hs]

theorem priced (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    massUnit p*(floorD i:ℝ) ≤ dens p (refcut θ (free i)) := by
  have h := dens_change hp 0 (refcut θ (free i))
  rw [zero_add,mul_zero,zero_mul,zero_add] at h
  have hh := mul_le_mul_of_nonneg_right (floor_lower hθ i)
    (show 0 ≤ dens p 0 from gaussianPDFReal_nonneg ..)
  rw [h,massUnit]
  exact le_trans (le_of_eq (by ring)) hh
end Debit.Lift13

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterEnergy -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {θ z d I j w : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ}

def anchorSignal (θ : ℝ) (c : Cut → ℝ) := piecewise cells (argument θ) (refcut θ) c

def total (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (w : ℝ) :=
  1e-7*(θ-phase)^2+Switches.energy (part p θ c false) (part p θ c true) w

theorem budget (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ht : Eligible p c (centers cells (argument θ)) T)
    (hh : Costs p 49.4 (anchorSignal θ c) T j (part p θ c false) (part p θ c true)
      1.5 1e-14 1e-14 (2*charge p z d))
    (hj : I-4.324e-23+1e-7*(θ-phase)^2 ≤ j) :
    I-p.optimum+total p θ c (norm p 49.4 (anchorSignal θ c) T) ≤
      2*charge p z d + 4.394e-23 := by
  have he : I-p.optimum+Switches.energy (part p θ c false) (part p θ c true)
      (norm p 49.4 (anchorSignal θ c) T) ≤ I-j+7e-25+2*charge p z d :=
    compare_local hp (θ:=θ) (hθ.trans (by norm_num)) hc ht hh
  unfold total
  linarith only [he,hj]

theorem drop_term (hi : p.optimum ≤ I)
    (h : I-p.optimum+total p θ c w ≤ 2*charge p z d + 4.394e-23) :
    total p θ c w ≤ 2*charge p z d + 4.394e-23 := by
  linarith only [h,hi]

theorem growth (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (w : ℝ)
    (c : Cut → ℝ) (i : Fin 11) :
    0.06*5.53e-16*(diffcut c θ i)^2 ≤ total p θ c w := by
  unfold total Switches.energy
  linarith only [part_cost hp hθ c i,sq_nonneg (θ-phase),sq_nonneg w]

theorem initial (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (h : total p θ c w ≤ 2*charge p 47 13.6 + 4.394e-23) :
    |θ-phase| < 1.76e-7 ∧ (∀ i : Fin 11, |diffcut c θ i| < 0.00965) ∧ |w| < 6.63e-10 := by
  have hh := h.trans_lt (limit47 hp)
  have hg (i : Fin 11) := (growth hp hθ w c i).trans_lt hh
  unfold total Switches.energy at hh
  have hm : 1e-7*(θ-phase)^2+0.007*w^2 < 3.06e-21 := by
    linarith only [hh,sq_nonneg (part p θ c false),sq_nonneg (part p θ c true)]
  refine ⟨?_,fun i => ?_,?_⟩
  · by_contra! hn
    linarith only [hm,sq_nonneg w,sq_abs (θ-phase),pow_le_pow_left₀ (by norm_num) hn 2]
  · by_contra! hn
    linarith only [hg i,sq_abs (diffcut c θ i),pow_le_pow_left₀ (by norm_num) hn 2]
  by_contra! hn
  linarith only [hm,sq_nonneg (θ-phase),sq_abs w,pow_le_pow_left₀ (by norm_num) hn 2]

def V (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt ((part p θ c false)^2+(part p θ c true)^2)

theorem final (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (h : total p θ c w ≤ 2*charge p 48.5 11.2 + 4.394e-23) :
    |θ-phase| < 3.45e-8 ∧ (∀ i : Fin 11, |diffcut c θ i| < 0.00189) ∧ |w| < 1.30e-10 ∧
    V p θ c < 8.35e-11 ∧ |w|+2.8*V p θ c < 3.65e-10 := by
  have hh := h.trans_lt (limit485 hp)
  have hr := Switches.transfer_end hh.le
  refine ⟨hr.1,fun i => ?_,hr.2⟩
  have hg := (growth hp hθ w c i).trans_lt hh
  by_contra! hn
  linarith only [hg,sq_abs (diffcut c θ i),pow_le_pow_left₀ (by norm_num) hn 2]
end Debit

end Wits.Gaussian.V14.Outer
end
end
