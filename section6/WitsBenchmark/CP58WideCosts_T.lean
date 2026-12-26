/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP55Projection_T
public import WitsBenchmark.V14OuterE22ZMove
public import WitsBenchmark.V14OuterE22ZPhase
public import WitsBenchmark.V14OuterWide13Rates
public import Wits.ResolutionMills
public import WitsBenchmark.V14OuterGapLiftEight_T

@[expose] public section

-- V14OuterE22FarNumbers
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Rows Parameters TableBound
variable {p : Parameters} {z : ℝ}
theorem mills_pair (z : ℝ) :
    z*TableBound.Q z ≤ bell z ∧ z*bell z ≤ (1+z^2)*TableBound.Q z := by
  have hh := Remote.centered_noise.1
  constructor
  · rw [←moment_tail,TableBound.Q,mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hh.integrableOn measurableSet_Ici
      (fun _ hx => hx)
  have he : 0 ≤ ∫ x in Ici z, Resolution.centered (2*z) x +(1+z^2) ∂noise := by
    apply integral_nonneg
    intro x
    change 0 ≤ x^2-1-2*z*x+(1+z^2)
    linarith only [sq_nonneg (x-z)]
  rw [integral_add (Resolution.centered_int _).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at he
  unfold Resolution.centered at he
  have hi : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  rw [integral_sub hi.integrableOn
    (hh.const_mul _).integrableOn,integral_const_mul,moment_tail,Resolution.tail_two] at he
  unfold TableBound.Q
  linarith only [he]


end Debit.Late
end Wits.Gaussian.V14.Outer

end
end
-- V14OuterE22ZBudget
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Rows Parameters
variable {p : Parameters} {x u : ℝ}

theorem tail (hp : p.σ = 5) (hx : x ≤ 40.99)
    (hs : u ≤ scaled x) :
    Q p x ≤ (0.39895/5/(10:ℝ)^24)*(6266570686577501256039096-u)/0.99999 := by
  have hh := (area_bound (x:=49400) (a:=6266570686577501256039092)
    (b:=6266570686577501256039096) (by decide +kernel)).2
  rw [show coord 49400 = 49.4 by norm_num [coord]] at hh
  push_cast at hh
  have hm : massUnit p ≤ 0.39895/5/(10:ℝ)^24 := by
    rw [massUnit,dens_eq hp,unitsH]
    have h := Gap.Lift.normal_high
    norm_num at h ⊢
    linarith only [h]
  have he := mul_le_mul hm (sub_le_sub hh hs)
    (sub_nonneg.mpr (scaled_mono (show x ≤ 49.4 by linarith only [hx]))) (by norm_num)
  rw [←Gap.amount hp (by linarith only [hx])] at he
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p x := measureReal_mono (Ioi_subset_Ioi hx)
  rw [le_div_iff₀ (by norm_num)]
  linarith only [he,h₁,h₂]

theorem gaussian (x : ℝ) (he : u ≤ Real.exp (x^2/2)) (hu : 0 < u) :
    x*TableBound.Q x ≤ 0.39895/u := by
  apply le_trans (Late.mills_pair x).1
  rw [show TableBound.bell x = unitFactor*W x 0 from normalize 0 _,W,zero_sub,neg_sq,
    neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div₀ (by norm_num) Gap.Lift.normal_high.le hu he
theorem n540 : TableBound.Q 5.4 ≤ 3.4396508332e-8 := by
  have hh := exp_floor 29160000 2147883814171392893693 (by decide +kernel)
  rw [show ((29160000:ℤ):ℝ)/2000000 = 5.4^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 5.4 hh (by norm_num)]

theorem n1170 : TableBound.Q 11.7 ≤ 6.4195985481e-32 := by
  have hh := exp_floor 136890000 531159767091945014046533644765671029786662736 (by decide +kernel)
  rw [show ((136890000:ℤ):ℝ)/2000000 = 11.7^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 11.7 hh (by norm_num)]

theorem q31590 (hp : p.σ = 5) : Q p 31.59 ≤ 1.324890284e-10 := by
  have hv := (area_bound (x:=31590) (a:=6266570684917047928328884) (b:=6266570684917047928328889) (by decide +kernel)).1
  rw [show coord 31590 = 31.59 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q39650 (hp : p.σ = 5) : Q p 39.65 ≤ 1.0957626614e-15 := by
  have hv := (area_bound (x:=39650) (a:=6266570686577487523107551) (b:=6266570686577487523107556) (by decide +kernel)).1
  rw [show coord 39650 = 39.65 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q40340 (hp : p.σ = 5) : Q p 40.34 ≤ 3.5730605441e-16 := by
  have hv := (area_bound (x:=40340) (a:=6266570686577496778007713) (b:=6266570686577496778007718) (by decide +kernel)).1
  rw [show coord 40340 = 40.34 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

end Debit.Fill

namespace Debit.Fill
open Parameters
variable {p : Parameters}

def fill (p : Parameters) (z b r g g₀ α A B : ℝ) :=
  Q p z*A + g^2*TableBound.Q (g-α)*Q p r +
    g₀^2*TableBound.Q (g₀-α)+Q p b*B

def wide (p : Parameters) := fill p 39.65 40.34 31.59 7.7 14 2.30 1.60 2.5

theorem thirteen (hp : p.σ = 5) :
    2*wide p+6e-20+1e-19 < 5.928e-15 := by
  rw [wide,fill,show (7.7:ℝ)-2.30=5.4 by norm_num,
    show (14:ℝ)-2.30=11.7 by norm_num,mul_assoc (7.7^2)]
  have h₁ := mul_le_mul n540 (q31590 hp) (Q_pos _ _).le (by norm_num)
  linarith only [q39650 hp,q40340 hp,h₁,n1170]


end Debit.Fill
end Wits.Gaussian.V14.Outer

end
end
-- V14OuterE22ZWideLift
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Wide13 Lift13
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

def refcut (θ : ℝ) (j : Cut) := Wide13.location j (Wide13.argument θ)
def diffcut (c : Cut → ℝ) (θ : ℝ) (j : Fin 11) := c (free j)-refcut θ (free j)
def part (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (side : Bool) :=
  Real.sqrt (∑ i, if extreme i = side then
    dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0)
def V (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt ((part p θ c false)^2+(part p θ c true)^2)
def signal (θ : ℝ) (c : Cut → ℝ) :=
  piecewise Wide13.cells (Wide13.argument θ) (refcut θ) c

theorem check_span : ∀ i : Fin 11,
    Outer.lower phaseB 17 (-10*span i) (minus (cuts (free i)) []) = true ∧
    Outer.lower phaseB 17 (-10*span i) (minus [] (cuts (free i))) = true := by decide +kernel

theorem interval (hθ : |θ-phase| ≤ 0.00026) (i : Fin 11) :
    |refcut θ (free i)| ≤ (span i:ℝ)/1000 := by
  have he : |Wide13.argument θ| ≤ (17:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    norm_num;linarith only [hθ]
  have hh {C : List ℤ} {m : ℤ} (hc : Outer.lower phaseB 17 m C = true) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he hc
  have h₁ := hh (check_span i).1
  have h₂ := hh (check_span i).2
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₁ h₂
  change |curve (cuts (free i)) (argument θ)| ≤ _
  push_cast at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

theorem floor_lower (hθ : |θ-phase| ≤ 0.00026) (i : Fin 11) :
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

theorem priced (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (i : Fin 11) :
    massUnit p*(floorD i:ℝ) ≤ dens p (refcut θ (free i)) := by
  have h := dens_change hp 0 (refcut θ (free i))
  rw [zero_add,mul_zero,zero_mul,zero_add] at h
  have hh := mul_le_mul_of_nonneg_right (floor_lower hθ i)
    (show 0 ≤ dens p 0 from gaussianPDFReal_nonneg ..)
  rw [h,massUnit]
  exact le_trans (le_of_eq (by ring)) hh
theorem price_column (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c)
    (j : Fin 11) :
    (∑ i, weights (laws p c) i * entry i j) ≤ 2.8^2*dens p (refcut θ (free j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priced hp hθ j) (by norm_num))
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (column j) (massUnit_pos p).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (weights_bounds hp hc i).2 (pos_entry i j).le

theorem full_bound (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c) (v : Fin 11 → ℝ) :
    (∑ i, weights (laws p c) i * (Lift.shift v i)^2) ≤
      2.8^2*∑ j, dens p (refcut θ (free j)) * (v j)^2 := by
  refine le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (weighted_square v i) (show 0 ≤ weights (laws p c) i from
      measureReal_nonneg))) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp only [←mul_assoc,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (price_column hp hθ hc j) (sq_nonneg _)

theorem squared (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    (V p θ c)^2 = ∑ j, dens p (refcut θ (free j)) * (diffcut c θ j)^2 := by
  have ht (q : Bool) : 0 ≤ (∑ i : Fin 11, if extreme i = q then
      dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [V,Real.sq_sqrt (by positivity),part,part,Real.sq_sqrt (ht false),
    Real.sq_sqrt (ht true),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hh : extreme j <;> simp

theorem exact_lift (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c) :
    (∑ i, weights (laws p c) i * (shift c (refcut θ) i)^2) ≤ (2.8*V p θ c)^2 := by
  rw [mul_pow,squared]
  exact full_bound hp hθ hc (diffcut c θ)

theorem price_each (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c) (i : Cell) :
    (∫ _ in Ioc (c i.castSucc) (c i.succ), (shift c (refcut θ) i)^2 ∂p.source) ≤
      (2.8*V p θ c)^2 := by
  rw [setIntegral_const,smul_eq_mul]
  have he := exact_lift hp hθ hc
  have hh : ∀ i : Cell, i ∈ Finset.univ →
      0 ≤ weights (laws p c) i * (shift c (refcut θ) i)^2 :=
    fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hw := (Finset.single_le_sum hh (Finset.mem_univ i)).trans he
  rw [weights,laws,cellLaw,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hw
  exact hw
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer


end
end
-- V14OuterE22ZWideLimits
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Late
variable {p : Parameters} {θ w : ℝ} {c : Cut → ℝ}

def effort (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (w : ℝ) :=
  Switches.energy (part p θ c false) (part p θ c true) w

theorem item (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (i : Fin 11) (w : ℝ) :
    0.017*dens p (refcut θ (free i)) * (diffcut c θ i)^2 ≤ effort p θ c w := by
  have hh : dens p (refcut θ (free i)) * (diffcut c θ i)^2 ≤
      ∑ i, dens p (refcut θ (free i)) * (diffcut c θ i)^2 :=
    Finset.single_le_sum (f:=fun i => dens p (refcut θ (free i)) * (diffcut c θ i)^2)
      (fun j _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) (Finset.mem_univ i)
  rw [←squared,V,Real.sq_sqrt (by positivity)] at hh
  unfold effort Switches.energy
  linarith only [hh,sq_nonneg (part p θ c true),sq_nonneg w]


end Debit.Fill.WideLift
end Wits.Gaussian.V14.Outer

end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Fill.WideLift
open V13 Central Parameters Rows Rows.Thirteen
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {θ I j w : ℝ} {c v : Cut → ℝ} {S : ℝ → ℝ}

/-- The trial uses nominal cuts at 1 and 12. Only the ten shared interior
cuts are read from the actual policy in this estimate. -/
def sharedInterior (c v : Cut → ℝ) := ∀ i : Cut, 2 ≤ i.val → i.val ≤ 11 → v i = c i

/-- Both fills enter through the same wide charge. The comparison has no
hypothesis about where the local nominal displacements end up. -/
theorem stage_budget (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hc : Moved c (refcut θ)) (hi : p.optimum ≤ I)
    (hj : I-4.324e-23+1e-7*(θ-phase)^2 ≤ j)
    (hs : Eligible p c (centers Wide13.cells (Wide13.argument θ)) S)
    (hh : Costs p 49.4 (signal θ c) S j (part p θ c false) (part p θ c true)
      1.5 3e-12 3e-12 (2*wide p)) :
    |θ-phase| ≤ 0.00026 ∧ effort p θ c (norm p 49.4 (signal θ c) S) < 5.928e-15 := by
  have ht := compare_wide (I:=I) (θ:=θ) (c:=c) hp hθ hc hs hh
  have he : I-p.optimum+effort p θ c (norm p 49.4 (signal θ c) S) ≤
      I-j+6e-20+2*wide p := ht
  have hb : 1e-7*(θ-phase)^2+effort p θ c (norm p 49.4 (signal θ c) S) < 5.928e-15 :=
    by linarith only [he,hj,hi,thirteen hp]
  obtain ⟨h₁,_,_,h₂⟩ := wide_phase hb
  exact ⟨h₁.le,h₂⟩

theorem inner_price (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (he : effort p θ c w < 5.928e-15) (hd : sharedInterior c v)
    (i : Fin 11) (hl : 2 ≤ i.val) (hr : i.val ≤ 8) :
    |v (free i)-Debit.refcut θ (free i)| < 0.00145 := by
  have hs : ∀ a : Fin 11, 2 ≤ a.val → a.val ≤ 8 → Lift13.span a ≤ 24250 := by decide +kernel
  have hb : |refcut θ (free i)| ≤ 24.25 := by
    have h : (Lift13.span i:ℝ) ≤ 24250 := by exact_mod_cast hs i hl hr
    exact (interval hθ i).trans (by linarith only [h])
  have hv : 2 ≤ (free i).val ∧ (free i).val ≤ 11 := by
    unfold free
    split <;> simp only <;> omega
  rw [hd _ hv.1 hv.2]
  have ha : |c (free i)-refcut θ (free i)| < 0.00075 :=
    move2425 hp hb (item p θ c i w) he
  have ht : |refcut θ (free i)-Debit.refcut θ (free i)| < 0.00070 := by
    rw [abs_sub_comm]
    exact (Debit.Align.change_family hθ _ 0).1
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ha ht).trans_eq (by norm_num))

theorem fifth_nominal (hθ : |θ-phase| ≤ 0.00026) (k : Bool) :
    (if k then refcut θ 11 else -refcut θ 2) ∈ Icc (31.971:ℝ) 31.973 := by
  have he : |Wide13.argument θ| ≤ (17:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    norm_num;linarith only [hθ]
  have lower {C D : List ℤ} {m : ℤ} (hc : Outer.lower phaseB 17 m (minus C D) = true) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he hc
  have hz : curve [] (Wide13.argument θ) = 0 := rfl
  cases k
  · have hl := lower (C:=[]) (D:=Wide13.cuts 2) (m:=319710) (by decide +kernel)
    have hr := lower (C:=Wide13.cuts 2) (D:=[]) (m:=-319730) (by decide +kernel)
    rw [curve_minus,hz] at hl hr
    norm_num only [Int.cast_neg,Int.cast_ofNat] at hl hr
    change -curve (Wide13.cuts 2) (Wide13.argument θ) ∈ _
    constructor <;> linarith only [hl,hr]
  have hl := lower (C:=Wide13.cuts 11) (D:=[]) (m:=319710) (by decide +kernel)
  have hr := lower (C:=[]) (D:=Wide13.cuts 11) (m:=-319730) (by decide +kernel)
  rw [curve_minus,hz] at hl hr
  norm_num only [Int.cast_neg,Int.cast_ofNat] at hl hr
  change curve (Wide13.cuts 11) (Wide13.argument θ) ∈ _
  constructor <;> linarith only [hl,hr]

theorem previous_price (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (he : effort p θ c w < 5.928e-15) (hd : sharedInterior c v) (k : Bool) :
    previous k v ∈ Icc (31.90:ℝ) 32.04 := by
  have h := fifth_nominal hθ k
  cases k
  · change -refcut θ 2 ∈ _ at h
    have hs : |refcut θ (free 1)| ≤ 32 := by
      change |refcut θ 2| ≤ _
      rw [abs_le]
      constructor <;> linarith only [h.1,h.2]
    have hh : |c 2-refcut θ 2| < 0.0615 := move32 hp hs (item p θ c 1 w) he
    change -v 2 ∈ _
    rw [hd 2 (by decide) (by decide)]
    constructor <;> linarith only [h.1,h.2,(abs_lt.mp hh).1,(abs_lt.mp hh).2]
  change refcut θ 11 ∈ _ at h
  have hs : |refcut θ (free 9)| ≤ 32 := by
    change |refcut θ 11| ≤ _
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  have hh : |c 11-refcut θ 11| < 0.0615 := move32 hp hs (item p θ c 9 w) he
  change v 11 ∈ _
  rw [hd 11 (by decide) (by decide)]
  constructor <;> linarith only [h.1,h.2,(abs_lt.mp hh).1,(abs_lt.mp hh).2]

end Wits.Gaussian.V14.Outer.Debit.Fill.WideLift

end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v c : Fin 14 → ℝ}

/-- The hypotheses before the application of wide-family comparison.
The physical tests are evaluated on actual, and reflected actual, cuts.
Neither the final phase estimate nor any local displacement is an input. -/
structure WideSetup (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  preliminary : |θ-pinned| ≤ 0.12
  trial : ∃ (c : Fin 14 → ℝ) (I j : ℝ) (S : ℝ → ℝ),
    Fill.WideLift.sharedInterior c v ∧ Moved c (Fill.WideLift.refcut θ) ∧
    classical.optimum ≤ I ∧ I-4.324e-23+1e-7*(θ-pinned)^2 ≤ j ∧
    Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
    Costs classical 49.4 (Fill.WideLift.signal θ c) S j
      (Fill.WideLift.part classical θ c false) (Fill.WideLift.part classical θ c true)
      1.5 3e-12 3e-12 (2*Fill.wide classical)




end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000
set_option Elab.async false



end Wits.Gaussian.V14.InnerPaper.Near

end
end
