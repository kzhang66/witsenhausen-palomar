/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP65Trials_T
public import WitsBenchmark.CP57Board_T
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open V13.FixedPath Phase Parameters Reference
set_option exponentiation.threshold 3200
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option Elab.async false
open Central V13.Flow
variable {p : Parameters}
theorem density_le_one (hp : p.σ = 5) (x : ℝ) : dens p x ≤ 1 := by
  rw [dens_eq hp]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · linarith only [sq_nonneg x]
  linarith only [Gap.Lift.normal_high]

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
end

-- WarmTangent.lean
section
/-! Exact comparison at the common phase of the wide and local families. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false

def oddBasis : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => -oddBasis k

def speed (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::cs => k * oddBasis k * c + speed (k+1) cs

def debt : Polynomial → Polynomial → ℕ
  | [],_ => 0
  | _::_,[] => 0
  | c::cs,d::ds => (speed 0 c - 40*speed 0 d).natAbs + debt cs ds

def gap (j : Fin 14) := speed 0 (Wide13.cuts j) - 40*speed 0 (Local13.cuts j)

theorem all_joints : (∀ j : Fin 14, (gap j).natAbs ≤ 1000000000) ∧
    gap 0 = 0 ∧ gap 7 = 0 ∧ gap 13 = 0 := by decide +kernel

theorem all_costs : ∀ i : Fin 13,
    (Wide13.cells i).length = (Local13.cells i).length ∧
    debt (Wide13.cells i) (Local13.cells i) ≤ 1600000000 := by decide +kernel

theorem all_slopes : ∀ i : Fin 13, ((Local13.cells i).map (val 0)).length ≤ 11 ∧
    Outer.charge endA 0 ((Local13.cells i).map (val 0)) ≤ endA.scale * scale := by decide +kernel

theorem zero_aux (k : ℕ) : aux k 0 = (oddBasis k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aux,oddBasis]
  | one => simp [aux,oddBasis]
  | more k ih _ => rw [aux,oddBasis,ih];simp

theorem zero_slope (k : ℕ) (c : List ℤ) : slope k c 0 = ordinate (speed k c) := by
  induction c generalizing k with
  | nil => simp [speed,ordinate,slope]
  | cons d ds ih =>
    rw [speed,slope,ih,zero_aux]
    unfold ordinate
    push_cast
    ring

theorem gap_bound (j : Fin 14) :
    |ordinate (speed 0 (Wide13.cuts j)) * (25/4) -
      ordinate (speed 0 (Local13.cuts j)) * 250| ≤ 1e-11 := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (all_joints.1 j)
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  unfold gap at h
  push_cast at h
  unfold ordinate scale
  push_cast
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem gap_vanish {j : Fin 14} (hj : j = 0 ∨ j = 7 ∨ j = 13) :
    ordinate (speed 0 (Wide13.cuts j)) * (25/4) -
      ordinate (speed 0 (Local13.cuts j)) * 250 = 0 := by
  have hg : gap j = 0 := by
    rcases hj with rfl|rfl|rfl
    · exact all_joints.2.1
    · exact all_joints.2.2.1
    · exact all_joints.2.2.2
  have h := congrArg (Int.cast (R:=ℝ)) hg
  unfold gap at h
  push_cast at h
  unfold ordinate scale
  push_cast
  linarith only [h]

def portion (k : ℕ) (C : Polynomial) (z : ℝ) :=
  evaluate z (fun c => ordinate (speed 0 c)) k C

theorem debt_bound (k : ℕ) {C D : Polynomial} (h : C.length = D.length)
    {z : ℝ} (hz : |z| ≤ 1) :
    |portion k C z * (25/4) - portion k D z * 250| ≤
      ((debt C D:ℕ):ℝ) / (scale:ℝ) * (25/4) := by
  unfold portion
  induction C generalizing D k with
  | nil =>
    cases D <;> simp [debt,evaluate] at h ⊢
  | cons c C ih =>
    cases D with
    | nil => simp at h
    | cons d D =>
      rw [debt,Nat.cast_add,add_div,add_mul,evaluate,evaluate,add_mul,add_mul,
        add_sub_add_comm, mul_assoc, mul_assoc (cheb k z) (ordinate (speed 0 d)),←mul_sub]
      apply (abs_add_le _ _).trans
      refine add_le_add ?_ (ih _ (Nat.succ.inj h))
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (cheb_bounded k hz)).trans
      rw [Nat.cast_natAbs,Int.cast_abs]
      unfold ordinate scale
      push_cast
      have hu := le_abs_self ((speed 0 c:ℝ) - 40 * (speed 0 d:ℝ))
      have hl := neg_le_abs ((speed 0 c:ℝ) - 40 * (speed 0 d:ℝ))
      rw [abs_le]
      constructor <;> linarith only [hu,hl]

theorem portion_bound (i : Fin 13) {z : ℝ} (hz : |z| ≤ 1) :
    |portion 0 (Wide13.cells i) z * (25/4) - portion 0 (Local13.cells i) z * 250| ≤ 2e-11 := by
  apply (debt_bound 0 (all_costs i).1 hz).trans
  have h := (Nat.cast_le (α:=ℝ)).mpr (all_costs i).2
  norm_num [scale]
  rw [Nat.cast_ofNat] at h
  linarith only [h]

def spatial (i : Fin 13) (z : ℝ) := slope 0 ((Local13.cells i).map (val 0)) z

theorem spatial_bound (i : Fin 13) {z : ℝ} (hz : |z| ≤ 1) :
    |spatial i z| ≤ 1 := by
  have h : endA.value = 1 := by norm_num [endA,Axis.value]
  apply (slope_bound (a:=endA) (k:=0) (by decide) h.ge (hz.trans h.ge) (all_slopes i).1).trans
  rw [div_le_iff₀ (by norm_num [endA,Axis.scale,scale]),one_mul]
  exact Nat.cast_le.mpr (all_slopes i).2

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmVariable.lean
section
/-! A version of the moving endpoint rule with nonlinear motion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
set_option maxRecDepth 22000
set_option maxHeartbeats 7600000
set_option Elab.async false
set_option autoImplicit false
variable {F G : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {du dv : ℝ}

def side (F : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  ∫ x in (v 0)..v t, F t x

def avg (F : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  ∫ y in (0:ℝ)..1, F t (v 0 + (v t-v 0)*y)

theorem side_eq (F : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    side F v t = (v t-v 0)*avg F v t := by
  unfold side avg
  rw [intervalIntegral.mul_integral_comp_mul_left (f:=fun x => F t (v 0 + x)),
    intervalIntegral.integral_comp_add_left,mul_zero,add_zero,mul_one,show v 0+(v t-v 0)=v t by ring]

theorem side_rate (hf : Continuous (Function.uncurry F)) (hv : Continuous v)
    (hd : HasDerivAt v dv 0) : HasDerivAt (side F v) (dv*F 0 (v 0)) 0 := by
  have hh : Continuous (avg F v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t y => F t (v 0 + (v t-v 0)*y))
      (hf.comp (show Continuous (fun p : ℝ × ℝ =>
        (p.1,v 0 + (v p.1-v 0)*p.2)) by fun_prop)) _ _
  have he : avg F v 0 = F 0 (v 0) := by simp [avg]
  rw [hasDerivAt_iff_tendsto_slope,←he]
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine (hd.mul (hh.continuousAt.tendsto.mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).congr' ?_
  filter_upwards with t
  rw [slope_def_field,slope_def_field,side_eq,side_eq,sub_self,zero_mul,sub_zero]
  ring

theorem variable_rate (hf : Continuous (Function.uncurry F))
    (hg : Continuous (Function.uncurry G))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t)
    (hu : Continuous u) (hv : Continuous v)
    (h₁ : HasDerivAt u du 0) (h₂ : HasDerivAt v dv 0) :
    HasDerivAt (fun t => ∫ x in u t..v t, F t x)
      ((∫ x in (u 0)..v 0, G 0 x) + dv*F 0 (v 0) - du*F 0 (u 0)) 0 := by
  have hb := V13.Flow.fixed_interval hf hg hd 0 (u 0) (v 0)
  apply ((hb.fun_add (side_rate hf hv h₂)).fun_sub (side_rate hf hu h₁)).congr_of_eventuallyEq
  refine .of_forall fun t => ?_
  have hi (a b : ℝ) := (V13.Flow.continuous_slice hf t).intervalIntegrable (μ:=volume) a b
  dsimp only [side]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmPulse.lean
section
/-! Common smooth parametrization near the pin. Its derivative at zero is
one, and all cell widths stay uniformly positive on the full real line. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters
set_option maxRecDepth 29000
set_option maxHeartbeats 14900000
set_option Elab.async false
set_option autoImplicit false

def dial (t : ℝ) := phase + Real.sin (t * 1000) / 1000

theorem center_dial : dial 0 = phase := by simp [dial]

theorem dial_range (t : ℝ) : |dial t-phase| ≤ 0.001 := by
  rw [dial,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000)]
  linarith only [Real.abs_sin_le_one (t * 1000)]

theorem dial_smooth : ContDiff ℝ 1 dial := by
  unfold dial
  simp only [div_eq_mul_inv]
  exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).mul contDiff_const)

theorem dial_rate : HasDerivAt dial 1 0 := by
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' (0:ℝ)).mul_const 1000).sin).div_const 1000).const_add phase)) (Eq.symm ?_)
  norm_num

def count : Bool → Fin 14 → List ℤ
  | false => Local13.cuts
  | true => Wide13.cuts
def series : Bool → Fin 13 → Polynomial
  | false => Local13.cells
  | true => Wide13.cells
def arg : Bool → ℝ → ℝ
  | false => Local13.argument
  | true => Wide13.argument
def unit : Bool → ℝ
  | false => 250
  | true => 25/4
def node (b : Bool) (t : ℝ) (j : Fin 14) := curve (count b j) (arg b (dial t))
def swift (b : Bool) (j : Fin 14) := ordinate (speed 0 (count b j))*unit b

theorem arg_smooth (b : Bool) : ContDiff ℝ 1 (arg b) := by
  cases b <;> simp only [arg,Wide13.argument,Local13.argument,div_eq_mul_inv] <;>
    exact (contDiff_id.sub contDiff_const).mul contDiff_const

theorem arg_center (b : Bool) : arg b (dial 0) = 0 := by
  rw [center_dial]
  cases b
  · exact arguments.2
  exact arguments.1

theorem arg_rate (b : Bool) : HasDerivAt (fun t => arg b (dial t)) (unit b) 0 := by
  have h : HasDerivAt (arg b) (unit b) (dial 0) := by
    cases b
    · exact HasDerivAt.congr_deriv (Local13.rate (dial 0)) (by unfold unit; ring)
    simpa [unit] using! Wide13.rate (dial 0)
  simpa only [mul_one,Function.comp_def] using h.comp 0 dial_rate

theorem smooth_count (C : List ℤ) (k : ℕ) :
    ContDiff ℝ 1 (fun t => evaluate t ordinate k C) := by
  induction C generalizing k with
  | nil => exact contDiff_const
  | cons c C ih => exact ((Common.Shell.cheb_smooth k).mul contDiff_const).add (ih (k+1))

theorem node_smooth (b : Bool) (j : Fin 14) : ContDiff ℝ 1 (fun t => node b t j) :=
  (smooth_count (count b j) 0).comp ((arg_smooth b).comp dial_smooth)

theorem count_rate (b : Bool) (C : List ℤ) :
    HasDerivAt (fun t => evaluate (arg b (dial t)) ordinate 0 C)
      (ordinate (speed 0 C)*unit b) 0 := by
  have h := (evaluate_derivative 0 C (arg b (dial 0))).comp 0 (arg_rate b)
  rw [arg_center,zero_slope] at h
  exact h

theorem node_rate (b : Bool) (j : Fin 14) :
    HasDerivAt (fun t => node b t j) (swift b j) 0 := count_rate b _

theorem node_identity (b : Bool) : node b 0 = refcut phase := by
  unfold node
  rw [center_dial]
  cases b
  · rfl
  exact funext cuts

theorem width (b : Bool) (t : ℝ) (i : Fin 13) :
    6 < node b t i.succ - node b t i.castSucc := by
  cases b
  · exact lt_trans (by norm_num) (Local13.nominal_width
      (small_argument ((dial_range t).trans (by norm_num))) i)
  have h : |Wide13.argument (dial t)| ≤ 0.75 := by
    change |(dial t-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [dial_range t]
  exact lt_trans (by norm_num) (Wide13.nominal_width h i)

def zed (b : Bool) (i : Fin 13) (t x : ℝ) :=
  2*(x-node b t i.castSucc)/(node b t i.succ-node b t i.castSucc)-1
def dz (b : Bool) (i : Fin 13) (x : ℝ) := deriv (fun t => zed b i t x) 0
def coord (i : Fin 13) (x : ℝ) :=
  2*(x-refcut phase i.castSucc)/(refcut phase i.succ-refcut phase i.castSucc)-1

theorem zed_center (b : Bool) (i : Fin 13) (x : ℝ) : zed b i 0 x = coord i x := by
  rw [zed,node_identity,coord]

theorem zed_smooth (b : Bool) (i : Fin 13) : ContDiff ℝ 1 (Function.uncurry (zed b i)) := by
  have hl := (node_smooth b i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (node_smooth b i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  exact ((contDiff_const.mul (contDiff_snd.sub hl)).div (hr.sub hl)
    (fun p => ne_of_gt (lt_trans (by norm_num) (width b p.1 i)))).sub contDiff_const

theorem zed_rate (b : Bool) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => zed b i t x) (dz b i x) 0 := by
  have h : ContDiff ℝ 1 (fun t => zed b i t x) :=
    (zed_smooth b i).comp (contDiff_id.prodMk contDiff_const)
  exact (h.differentiable (by simpa using le_rfl) 0).hasDerivAt

theorem dz_eq (b : Bool) (i : Fin 13) (x : ℝ) :
    dz b i x * (refcut phase i.succ-refcut phase i.castSucc) =
      -(1-coord i x)*swift b i.castSucc - (1+coord i x)*swift b i.succ := by
  have he (t : ℝ) : (zed b i t x + 1) * (node b t i.succ-node b t i.castSucc) =
      2*(x-node b t i.castSucc) := by
    rw [zed,sub_add_cancel,div_mul_cancel₀ _ (ne_of_gt (lt_trans (by norm_num) (width b t i)))]
  have h := ((zed_rate b i x).add_const 1).mul ((node_rate b i.succ).fun_sub (node_rate b i.castSucc))
  have h' := (((node_rate b i.castSucc).const_sub x).const_mul 2)
  have hu := h.unique (h'.congr_of_eventuallyEq (.of_forall he))
  rw [zed_center,node_identity] at hu
  linarith only [hu]

theorem dz_bound (i : Fin 13) (x : ℝ) (hx : |coord i x| ≤ 1) :
    |dz true i x-dz false i x| ≤ 1e-11 := by
  have hh := width false 0 i
  rw [node_identity] at hh
  have h (j : Fin 14) : |swift true j-swift false j| ≤ 1e-11 := gap_bound j
  have h₁ : 0 ≤ 1-coord i x := sub_nonneg.mpr (abs_le.mp hx).2
  have h₂ : 0 ≤ 1+coord i x := by linarith only [(abs_le.mp hx).1]
  apply le_of_mul_le_mul_right _ (lt_trans (by norm_num) hh)
  have ht := abs_add_le ((1-coord i x)*(swift true i.castSucc-swift false i.castSucc))
    ((1+coord i x)*(swift true i.succ-swift false i.succ))
  rw [←abs_of_pos (show 0 < refcut phase i.succ-refcut phase i.castSucc from
      lt_trans (by norm_num) hh),←abs_mul,sub_mul,dz_eq,dz_eq,
    show -(1-coord i x)*swift true i.castSucc - (1+coord i x)*swift true i.succ -
        (-(1-coord i x)*swift false i.castSucc - (1+coord i x)*swift false i.succ) =
      -((1-coord i x)*(swift true i.castSucc-swift false i.castSucc) +
        (1+coord i x)*(swift true i.succ-swift false i.succ)) by ring,abs_neg]
  apply ht.trans
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_pos (lt_trans (by norm_num) hh)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h i.castSucc) h₁)
    (mul_le_mul_of_nonneg_left (h i.succ) h₂)).trans (by linarith only [hh])

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end

-- WarmRowRate.lean
section
/-! Derivatives of the profiles with the physical variable held fixed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

def field (b : Bool) (i : Fin 13) (t x : ℝ) :=
  trial (series b i) (arg b (dial t)) (zed b i t x)
def core (i : Fin 13) (x : ℝ) :=
  Rows.Thirteen.localPoly Local13.cells (Local13.argument phase) (refcut phase) i x
def slopeField (b : Bool) (i : Fin 13) (x : ℝ) :=
  spatial i (coord i x) * dz b i x + portion 0 (series b i) (coord i x) * unit b

theorem field_smooth (b : Bool) (i : Fin 13) :
    ContDiff ℝ 1 (Function.uncurry (field b i)) := by
  have hh := ((arg_smooth b).comp dial_smooth).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  suffices h : ∀ (C : Polynomial) (k : ℕ), ContDiff ℝ 1
      (fun p : ℝ × ℝ => evaluate (zed b i p.1 p.2) (evaluate (arg b (dial p.1)) ordinate 0) k C)
      from h (series b i) 0
  intro C
  induction C with
  | nil => exact fun _ => contDiff_const
  | cons c C ih => exact fun k =>
      (((Common.Shell.cheb_smooth k).comp (zed_smooth b i)).mul
        ((smooth_count c 0).comp hh)).add (ih (k+1))

theorem field_eq (b : Bool) (i : Fin 13) (x : ℝ) : field b i 0 x = core i x := by
  rw [field,zed_center,center_dial]
  cases b
  · rfl
  exact cells i _

theorem tangent (b : Bool) (i : Fin 13) (x : ℝ) (C : Polynomial) (k : ℕ) :
    HasDerivAt (fun t => evaluate (zed b i t x) (evaluate (arg b (dial t)) ordinate 0) k C)
      (slope k (C.map (val 0)) (coord i x) * dz b i x +
       portion k C (coord i x) * unit b) 0 := by
  induction C generalizing k with
  | nil =>
    simp only [List.map_nil,evaluate,slope,portion,zero_mul,add_zero]
    exact hasDerivAt_const _ _
  | cons c C ih =>
    have hd := ((cheb_derivative k (zed b i 0 x)).comp 0 (zed_rate b i x)).mul (count_rate b c)
    have hh := hd.add (ih (k+1))
    simp only [Function.comp_def,zed_center,arg_center,zero_curve] at hh
    simp only [List.map_cons,slope,portion,evaluate]
    convert hh using 1
    unfold portion
    ring

theorem field_rate (b : Bool) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => field b i t x) (slopeField b i x) 0 := by
  have h := tangent b i x (series b i) 0
  have hr : (series b i).map (val 0) = (Local13.cells i).map (val 0) := by
    cases b
    · rfl
    exact match_cells i
  rw [hr] at h
  exact h

theorem coord_bound (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (refcut phase i.castSucc) (refcut phase i.succ)) : |coord i x| ≤ 1 := by
  have hh := width false 0 i
  rw [node_identity] at hh
  have hp := lt_trans (by norm_num : (0:ℝ)<6) hh
  rw [abs_le,coord,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hx.1,hx.2]

theorem field_bound (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (refcut phase i.castSucc) (refcut phase i.succ)) :
    |slopeField true i x-slopeField false i x| ≤ 3e-11 := by
  have hz := coord_bound i hx
  rw [slopeField,slopeField,add_sub_add_comm,←mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (spatial_bound i hz) (dz_bound i x hz) (abs_nonneg _) zero_le_one)
    (portion_bound i hz)).trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmFrozen.lean
section
/-! The nominal receiver is shared by the two families and gives an upper
comparison on both curves through their common phase. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

open Moving Moving.Trial

def frame (b : Bool) (t : ℝ) :=
  fixedState (node b t) (series b) (arg b (dial t)) longSel
def U (b : Bool) (t : ℝ) :=
  assemble (node b t) (fun i => field b i t)
def H := V13.Flow.postAt (frame false 0) (dens classical) 0

theorem frame_order (b : Bool) (t : ℝ) :
    Grid (frame b t) longSel (fun j => node b t (idx longSel j)) 0 := by
  exact Trial.grid (v:=0) long_inj (by intro i; norm_num)
    (fun i => lt_trans (by norm_num) (width b t i)) _ _ _

theorem outer (b : Bool) (t : ℝ) :
    node b t 0 = -49.4 ∧ node b t 13 = 49.4 := by
  cases b
  · exact actual_ends (Local13.argument (dial t))
  exact wide_ends (dial t)

theorem frame_blocks (b : Bool) (t : ℝ) :
    Moving.Partition 49.4 (frame b t) (fun _ => node b t) := by
  have hz (i : Fin 14) : Trial.speed longSel 0 i = 0 := by rw [Trial.speed];split <;> rfl
  refine ⟨fun _ => (outer b t).1,fun _ => (outer b t).2,?_,?_⟩ <;>
    intro s i <;> simp only [V13.Flow.left,V13.Flow.right,V13.Flow.cut,frame,fixedState,
      Trial.state,hz,mul_zero,add_zero]

theorem frame_signal (b : Bool) (t : ℝ) :
    Moving.signal (frame b t) (fun _ => node b t) 0 = U b t := by
  unfold Moving.signal U
  apply congrArg (assemble (node b t))
  funext i y
  simp only [frame,fixedState,Trial.state,V13.Flow.val,zero_mul,add_zero,u,field,zed]

theorem piece (b : Bool) (t : ℝ) :
    Rows.Thirteen.piecewise (series b) (arg b (dial t)) (node b t) (node b t) = U b t := by
  funext x
  simp only [Rows.Thirteen.piecewise,Rows.Thirteen.shift,Lift.shift,sub_self,mul_zero,zero_div,
    Finset.sum_const_zero,add_zero,Rows.Thirteen.localPoly,U,field,zed,assemble]
  rfl

theorem nominal (b : Bool) : U b 0 = anchorSignal phase (refcut phase) := by
  have hh (b : Bool) : U b 0 = assemble (refcut phase) core := by
    have he : (fun i => field b i 0) = core := funext fun i => funext (field_eq b i)
    rw [U,node_identity,he]
  rw [hh,←hh false,←piece]
  unfold node
  rw [center_dial]
  rfl

theorem actual :
    V13.FixedPath.post (Common.restricted classical) (anchorSignal phase (refcut phase)) 0 0 = H := by
  have h := posterior (by norm_num : (0:ℝ)<49.4) (frame_order false 0) (frame_blocks false 0)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [frame_signal,nominal] at h
  exact h

theorem fitted :
    Gaussian.post ((mu classical 49.4).map (anchorSignal phase (refcut phase))) = H := by
  have hm : Measurable (anchorSignal phase (refcut phase)) := Rows.Thirteen.trial_measurable .. 
  rw [←actual]
  funext y
  rw [conditional_expectation hm]
  simp only [V13.FixedPath.post,V13.FixedPath.mass,V13.FixedPath.avg,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,sub_zero,Common.restricted,mu]

theorem ordered (i : Fin 13) :
    V13.Flow.left (frame false 0 i) 0 < V13.Flow.right (frame false 0 i) 0 :=
  (frame_order false 0).ordered 0 (by norm_num) i

theorem positive (x : ℝ) : 0 < dens classical x := gaussianPDFReal_pos _ _ _ classical.Vpos

theorem fit_cont : Continuous H := V13.Flow.posterior_continuous (continuous_dens rfl) positive ordered

theorem fit_bound : ∃ B, ∀ y, |H y| ≤ B := by
  obtain ⟨B,_,hd,hh⟩ := V13.Flow.nearby (frame false 0) (continuous_dens (p:=classical) rfl) ordered
  exact ⟨B,V13.Flow.receiver_bound (continuous_dens rfl) positive (hh _ (Metric.mem_ball_self hd))⟩

theorem admissible (b : Bool) (t : ℝ) : Admissible (mu classical 49.4) (U b t) H := by
  obtain ⟨M,h⟩ := signal_data classical (by norm_num : (0:ℝ)<49.4) (frame b t)
    (fun _ => node b t) 0
  rw [frame_signal] at h
  have hx : ∀ᵐ x ∂mu classical 49.4, |x| ≤ 49.4 := by
    filter_upwards [ae_restrict_mem (μ:=classical.source)
      (measurableSet_Icc (a:=(-49.4:ℝ)) (b:=49.4))] with x ha
    exact abs_le.mpr ha
  obtain ⟨B,hB⟩ := fit_bound
  refine ⟨h.first,fit_cont.measurable,?_,finite_estimation (B:=max M B)
    h.first fit_cont.measurable (h.bounds.mono fun _ hh => hh.1.trans (le_max_left _ _))
    (fun y => (hB y).trans (le_max_right _ _))⟩
  exact V13.FixedPath.average_integrable (effort_data h (by norm_num) hx)
    (F:=fun w => w.1^2) (by fun_prop)

def body (b : Bool) (i : Fin 13) (t x : ℝ) :=
  row 0.04 (R H) x (field b i t x) * dens classical x
def bill (b : Bool) (t : ℝ) :=
  ∑ i : Fin 13, ∫ x in node b t i.castSucc..node b t i.succ, body b i t x
def priced : Bool → ℝ → ℝ
  | true => Fill.WideLift.chargeWide classical
  | false => rowValue classical

theorem frozen (b : Bool) (t : ℝ) :
    J (mu classical 49.4) 0.04 (U b t) H = bill b t := by
  have hs := admissible b t
  rw [finite_J_row hs]
  have hi : Integrable (fun x => row 0.04 (R H) x (U b t x)) (mu classical 49.4) :=
    (hs.effort.const_mul 0.04).add hs.est.integral_prod_left
  have h := Moving.split (frame_order b t) (frame_blocks b t)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) _
    (fun i x => row 0.04 (R H) x (field b i t x)) hi
    (fun _ _ hx => congrArg (row 0.04 (R H) _) (one_cell (frame_order b t)
      (frame_blocks b t) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hx (fun i => field b i t)))
  simp only [←(frame_blocks b t).left,←(frame_blocks b t).right] at h
  exact h

theorem priced_eq (b : Bool) (t : ℝ) :
    priced b (dial t) = fittedJ (mu classical 49.4) 0.04 (U b t) := by
  rw [←piece]
  cases b <;> rfl

theorem touch (b : Bool) : priced b (dial 0) = bill b 0 := by
  rw [priced_eq,←frozen,nominal,fittedJ,fitted]

theorem above (b : Bool) (t : ℝ) : priced b (dial t) ≤ bill b t := by
  rw [priced_eq,←frozen]
  exact finite_refit (Debit.restricted classical (by norm_num : (0:ℝ)<49.4)) (admissible b t) _

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmBillRate.lean
section
/-! Leibniz formula in physical coordinates for the frozen price. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

theorem risk_smooth : ContDiff ℝ 1 (R H) := by
  have he : R H = V13.Flow.rowPrice 0 H 0 := by
    funext v
    rw [translated _ fit_cont.measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hd := V13.Flow.row_gradient (continuous_dens rfl) positive ordered 0 0
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun v => (hd v).differentiableAt,?_⟩
  rw [show deriv (V13.Flow.rowPrice 0 H 0) = fun v => 2*V13.Flow.rowSlope 0 H 0 v from
    funext (fun v => (hd v).deriv)]
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr (fun v => ?_)
  have h := V13.Flow.continuous_slope (continuous_dens rfl) positive ordered 0 0 v
  exact h.comp (f:=fun w : ℝ => ((0:ℝ),w)) (by fun_prop)

theorem body_smooth (b : Bool) (i : Fin 13) : ContDiff ℝ 1 (Function.uncurry (body b i)) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hv := field_smooth b i
  exact ((contDiff_const.mul ((hv.sub contDiff_snd).pow 2)).add
    (risk_smooth.comp hv)).mul (hf.comp contDiff_snd)

def bodyRate (b : Bool) (i : Fin 13) (t x : ℝ) :=
  fderiv ℝ (Function.uncurry (body b i)) (t,x) ((1:ℝ),(0:ℝ))

def kernel (i : Fin 13) (x : ℝ) :=
  V13.Flow.rowPrice 0.04 H x (core i x) * dens classical x
def volumeTerm (b : Bool) (i : Fin 13) :=
  ∫ x in refcut phase i.castSucc..refcut phase i.succ, bodyRate b i 0 x
def edgeTerm (b : Bool) (i : Fin 13) :=
  swift b i.succ * kernel i (refcut phase i.succ) -
    swift b i.castSucc * kernel i (refcut phase i.castSucc)
def totalRate (b : Bool) :=
  (∑ i, volumeTerm b i) + ∑ i, edgeTerm b i

theorem body_derivative (b : Bool) (i : Fin 13) (t x : ℝ) :
    HasDerivAt (fun s => body b i s x) (bodyRate b i t x) t := by
  have h := ((body_smooth b i).differentiable one_ne_zero (t,x)).hasFDerivAt
  exact h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem body_continuous (b : Bool) (i : Fin 13) : Continuous (Function.uncurry (bodyRate b i)) :=
  ((body_smooth b i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const

theorem row_identity (x v : ℝ) : row 0.04 (R H) x v = V13.Flow.rowPrice 0.04 H x v := by
  rw [row,translated _ fit_cont.measurable,V13.Flow.rowPrice]
  simp only [V13.Flow.gauss_eq]

theorem kernel_eq (b : Bool) (i : Fin 13) : body b i 0 = kernel i := by
  funext x
  rw [body,field_eq,row_identity,kernel]

theorem body_eq (b : Bool) (i : Fin 13) (x : ℝ) :
    bodyRate b i 0 x =
      (2 * Common.Shell.originalG classical phase i x * slopeField b i x) * dens classical x := by
  have hd := V13.Flow.row_gradient (continuous_dens rfl) positive ordered 0.04 x (field b i 0 x)
  have hh := (hd.comp 0 (field_rate b i x)).mul_const (dens classical x)
  have he := body_derivative b i 0 x
  simp only [body,row_identity] at he
  rw [Common.Shell.originalG,actual]
  rw [field_eq] at hh
  exact he.unique hh

theorem line_rate (b : Bool) (i : Fin 13) :
    HasDerivAt (fun t => ∫ x in node b t i.castSucc..node b t i.succ, body b i t x)
      (volumeTerm b i + edgeTerm b i) 0 := by
  have h := variable_rate (body_smooth b i).continuous (body_continuous b i)
    (body_derivative b i) (node_smooth b i.castSucc).continuous (node_smooth b i.succ).continuous
    (node_rate b i.castSucc) (node_rate b i.succ)
  simp only [node_identity,kernel_eq,add_sub_assoc] at h
  exact h

theorem bill_rate (b : Bool) : HasDerivAt (bill b) (totalRate b) 0 := by
  have h := HasDerivAt.sum (u:=Finset.univ)
    (A:=fun i t => ∫ x in node b t i.castSucc..node b t i.succ, body b i t x)
      (fun i _ => line_rate b i)
  rw [Finset.sum_add_distrib] at h
  exact h

theorem rate_eq (b : Bool) (h : DifferentiableAt ℝ (priced b) phase) :
    deriv (priced b) phase = totalRate b := by
  have hm : IsLocalMax (fun t => priced b (dial t) - bill b t) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), priced b (dial t) - bill b t ≤ priced b (dial 0) - bill b 0
    rw [touch,sub_self]
    exact .of_forall fun t => sub_nonpos.mpr (above b t)
  have hj := h.hasDerivAt
  rw [←center_dial] at hj
  have hu := hm.hasDerivAt_eq_zero ((hj.comp 0 dial_rate).sub (bill_rate b))
  rw [center_dial,mul_one,sub_eq_zero] at hu
  exact hu

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmIntegrals.lean
section
/-! Change in the interior integral at the pin. Only the nominal, uniform
gradient estimate is used on the original cells. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

def Nominal := Common.Shell.NominalTests classical phase

theorem dens_upper (x : ℝ) : dens classical x ≤ 1 := density_le_one rfl x

theorem interior_point (h : Nominal) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (refcut phase i.castSucc) (refcut phase i.succ)) :
    |bodyRate true i 0 x - bodyRate false i 0 x| ≤ 3e-21 := by
  have he : x ∈ Common.Shell.enlarged phase i :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [body_eq,body_eq,←sub_mul,←mul_sub,abs_mul,abs_mul,abs_mul,abs_of_pos (positive x)]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h.uniform i x he).le
      (abs_nonneg _)) (field_bound i hx) (abs_nonneg _) (by positivity))
    (dens_upper x) (positive x).le (by positivity)).trans (by norm_num)

theorem length_bounds (i : Fin 13) :
    refcut phase i.castSucc < refcut phase i.succ ∧
      refcut phase i.succ-refcut phase i.castSucc ≤ 100 := by
  have hv (k : Fin 13) : refcut phase k.castSucc < refcut phase k.succ := by
    have hh := width false 0 k
    rw [node_identity] at hh
    linarith only [hh]
  have hm : Monotone (refcut phase) := Fin.monotone_iff_le_succ.mpr (fun k => (hv k).le)
  have hl : refcut phase 0 ≤ refcut phase i.castSucc := hm (Fin.zero_le _)
  have hr : refcut phase i.succ ≤ refcut phase 13 := hm (Fin.le_last _)
  have he := outer false 0
  rw [node_identity] at he
  exact ⟨hv i,by linarith only [hl,hr,he.1,he.2]⟩

theorem interior_term (h : Nominal) (i : Fin 13) :
    |volumeTerm true i - volumeTerm false i| ≤ 3e-19 := by
  have hi (b : Bool) := (V13.Flow.continuous_slice (body_continuous b i) 0).intervalIntegrable
    (μ:=volume) (refcut phase i.castSucc) (refcut phase i.succ)
  rw [volumeTerm,volumeTerm,←intervalIntegral.integral_sub (hi true) (hi false),←Real.norm_eq_abs]
  have hp := (length_bounds i).1
  apply le_trans (b:=3e-21*|refcut phase i.succ-refcut phase i.castSucc|)
  · refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Real.norm_eq_abs]
    refine interior_point h i ?_
    rw [←uIcc_of_le hp.le]
    exact uIoc_subset_uIcc hx
  rw [abs_of_pos (sub_pos.mpr hp)]
  linarith only [(length_bounds i).2]

theorem interior_sum (h : Nominal) :
    |(∑ i, volumeTerm true i) - ∑ i, volumeTerm false i| ≤ 4e-18 := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => interior_term h i)).trans
  norm_num

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmSeams.lean
section
/-! The change of moving-boundary terms only involves the eleven free
cuts. Both outer cuts and the pinned cut have the same velocity. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

def delta (j : Fin 14) := swift true j - swift false j
def seam (k : Fin 12) :=
  delta k.succ.castSucc *
  (kernel k.castSucc (refcut phase k.succ.castSucc) -
    kernel k.succ (refcut phase k.succ.castSucc))

theorem delta_zero {j : Fin 14} (hj : j = 0 ∨ j = 7 ∨ j = 13) : delta j = 0 :=
  gap_vanish hj

theorem delta_bound (j : Fin 14) : |delta j| ≤ 1e-11 := gap_bound j

theorem edge_identity :
    (∑ i, edgeTerm true i) - ∑ i, edgeTerm false i = ∑ k, seam k := by
  have he (i : Fin 13) : edgeTerm true i - edgeTerm false i =
      delta i.succ * kernel i (refcut phase i.succ) -
        delta i.castSucc * kernel i (refcut phase i.castSucc) := by
    unfold edgeTerm delta
    ring
  have h0 : delta (0:Fin 13).castSucc = 0 := delta_zero (Or.inl rfl)
  have h1 : delta (Fin.last 12).succ = 0 := delta_zero (Or.inr (Or.inr rfl))
  rw [←Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i : Fin 13 => delta i.castSucc * kernel i (refcut phase i.castSucc)),
    h0,h1,zero_mul,zero_mul,zero_add,add_zero,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [seam,mul_sub];rfl

theorem indices : ∀ k : Fin 12, k.succ.castSucc = (7 : Fin 14) ∨
    ∃ j : Fin 11, k.succ.castSucc = Rows.Thirteen.free j ∧
      k.castSucc = Common.leftCell j ∧ k.succ = Common.rightCell j := by decide +kernel

def jump (j : Fin 11) := Common.difference classical phase (refcut phase) 0 j

theorem jump_identity (j : Fin 11) :
    kernel (Common.leftCell j) (refcut phase (Rows.Thirteen.free j)) -
      kernel (Common.rightCell j) (refcut phase (Rows.Thirteen.free j)) =
      jump j * Common.nodal classical phase j := by
  have hm : Common.moved phase (refcut phase) 0 = refcut phase := by
    funext k
    simp [Common.moved]
  simp only [kernel,jump,Common.difference,Common.nodal,Common.trialCost,Common.receiverAt,
    Common.signalAt,hm,actual,zero_mul,add_zero,sub_mul,core]

theorem jump_bound (h : Nominal) (j : Fin 11) : |jump j * Common.nodal classical phase j| ≤ 1e-14 := by
  let D := Common.nodal classical phase
  have hn (k : Fin 11) : 0 ≤ D k := (positive _).le
  have hd (k : Fin 11) : D k ≤ 1 := dens_upper _
  have hs : D j * (jump j)^2 ≤ (1e-14:ℝ)^2 :=
    (Finset.single_le_sum (f:=fun k => D k*(jump k)^2)
      (fun k _ => mul_nonneg (hn k) (sq_nonneg _)) (Finset.mem_univ j)).trans h.jumps.le
  have hh : (jump j * D j)^2 ≤ (1e-14:ℝ)^2 := by
    rw [show (jump j * D j)^2 = D j * (D j * (jump j)^2) by ring]
    exact (mul_le_of_le_one_left (mul_nonneg (hn j) (sq_nonneg _)) (hd j)).trans hs
  change |jump j * D j| ≤ _
  exact (sq_le_sq.mp hh).trans_eq (abs_of_pos (by norm_num))

theorem seam_bound (h : Nominal) (k : Fin 12) : |seam k| ≤ 1e-25 := by
  unfold seam
  rcases indices k with hs|⟨j,hc,hl,hr⟩
  · rw [delta_zero (Or.inr (Or.inl hs)),zero_mul,abs_zero]
    norm_num
  rw [abs_mul]
  refine (mul_le_mul (delta_bound _) ?_ (abs_nonneg _) (by norm_num)).trans
    (show (1e-11:ℝ)*1e-14 ≤ 1e-25 by norm_num)
  rw [hc,hl,hr,jump_identity]
  exact jump_bound h j

theorem edge_sum (h : Nominal) :
    |(∑ i, edgeTerm true i) - ∑ i, edgeTerm false i| ≤ 2e-24 := by
  rw [edge_identity]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => seam_bound h k)).trans
  norm_num

theorem derivative_bounds (h : Nominal) :
    |totalRate true-totalRate false| ≤ 5e-18 := by
  rw [totalRate,totalRate,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (interior_sum h) (edge_sum h)).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end
-- WarmPriceSlope.lean
section
/-! Compare the actual wide price slope with the verified local price
slope. The nominal tests used here already occur in LocalWindows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Central Parameters Reference
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
set_option Elab.async false
set_option autoImplicit false

open Inward.Reach.Joint V13.FixedPath

theorem local_rate : totalRate false = deriv phaseCost pinned := by
  have h0 : |pinned-pinned| < 0.004 := by norm_num
  have he : priced false =ᶠ[𝓝 pinned] phaseCost := by
    filter_upwards [Metric.ball_mem_nhds pinned (by norm_num : (0:ℝ)<0.003)] with t ht
    rw [Metric.mem_ball,Real.dist_eq] at ht
    exact row_eq ht.le
  have hd : HasDerivAt (priced false) (deriv phaseCost pinned) pinned :=
    (phase_first_variation h0).differentiableAt.hasDerivAt.congr_of_eventuallyEq he
  exact (rate_eq false hd.differentiableAt).symm.trans hd.deriv

end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison

end
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
open Parameters Reference
set_option autoImplicit false
end Wits.Gaussian.V14.Outer.Debit.Align.PhaseComparison
end

