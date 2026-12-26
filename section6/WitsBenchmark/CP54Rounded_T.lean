/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP53Columns_T

@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Round
set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {θ ϕ x y : ℝ}

def decimalPi : ℝ := 3.141592653589793238462643383279502884197169399375105820974944

theorem decimal_pi_cos : |Real.cos (decimalPi/2)| ≤ 1e-56 := by
  have h₁ := cosine_remainder 26 (decimalPi/2) (by norm_num [decimalPi])
  have h₂ : Bernstein.Round.term (2*26) (decimalPi/2) ≤ 4e-57 := by norm_num [decimalPi,Bernstein.Round.term,Nat.factorial]
  have h₃ : |Csum 26 (decimalPi/2)| ≤ 4e-57 := by
    rw [abs_le]
    norm_num [Csum,decimalPi,Bernstein.Round.term,Finset.sum_range_succ,Nat.factorial]
  exact (transport (h₁.trans h₂) h₃).trans (by norm_num)

theorem decimal_pi : |decimalPi-Real.pi| ≤ 4e-56 := by
  let t := decimalPi/2-Real.pi/2
  have ht : |t| ≤ Real.pi/2 := by
    unfold t decimalPi
    exact abs_le.mpr (by constructor <;> linarith only [Real.pi_gt_three])
  have ha : |Real.sin t| ≤ 1e-56 := by
    unfold t
    rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg]
    exact decimal_pi_cos
  have b := (Real.mul_abs_le_abs_sin ht).trans ha
  have e : decimalPi-Real.pi = 2*t := by unfold t;ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at b
  linarith only [b,Real.pi_lt_four]

theorem cos_difference (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((x+y)/2))
    (by norm_num : (0:ℝ) ≤ 2)) (show |Real.sin ((x-y)/2)| ≤ |(x-y)/2| from Real.abs_sin_le_abs)
    (abs_nonneg _) (by norm_num)
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  exact h.trans_eq (by ring)

def roundedCos (n j : ℕ) :=
  max (-1:ℝ) (min 1 (⌊Csum 34 (decimalPi*j/n)*10^55⌋/10^55:ℝ))

theorem rounded_bound (n j : ℕ) : |roundedCos n j| ≤ 1 := by
  rw [abs_le,roundedCos]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem rounded_error {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    |roundedCos n j-Real.cos (node n j)| ≤ 2e-55 := by
  let t : ℝ := decimalPi*j/n
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have ht : 0 ≤ t := by unfold t decimalPi;positivity
  have hu : t ≤ 4 := by
    unfold t
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hj' (by norm_num [decimalPi] : 0 ≤ decimalPi)).trans
      (mul_le_mul_of_nonneg_right (by norm_num [decimalPi]) hp.le)
  have he : |t-node n j| ≤ 4e-56 := by
    rw [show t-node n j = (decimalPi-Real.pi)*(j/n) by unfold node t;ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hj')).trans decimal_pi
  have hr : Bernstein.Round.term (2*34) t ≤ 4e-56 := by
    unfold Bernstein.Round.term
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hu _)
      (Nat.cast_nonneg _)).trans (by norm_num [Nat.factorial])
  have hc := (cosine_remainder 34 t ht).trans hr
  have hs := (cos_difference t (node n j)).trans he
  let u := Csum 34 t
  have hf : |(⌊u*10^55⌋/10^55:ℝ)-u| ≤ 1e-55 := by
    have hd : (0:ℝ)<10^55 := by positivity
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor
    · rw [add_mul,show -1e-55*(10^55:ℝ)=-1 by norm_num,add_comm,←sub_eq_add_neg]
      exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
    · rw [add_mul]
      exact (Int.floor_le _).trans (le_add_of_nonneg_left (by positivity))
  have h := Real.abs_cos_le_one (node n j)
  change |max (-1:ℝ) (min 1 (⌊u*10^55⌋/10^55:ℝ))-Real.cos (node n j)| ≤ _
  have hh : |(⌊u*10^55⌋/10^55:ℝ)-Real.cos (node n j)| ≤ 2e-55 := by
    rw [abs_sub_comm] at hc
    exact (abs_sub_le _ u _).trans
      ((add_le_add hf ((abs_sub_le _ (Real.cos t) _).trans (add_le_add hc hs))).trans (by norm_num))
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  have hh' := abs_le.mp hh
  have h' := abs_le.mp h
  exact ⟨le_trans (le_min (by linarith only [h'.2]) (by linarith only [hh'.1]))
      (le_max_right _ _),max_le (by linarith only [h'.1]) ((min_le_right _ _).trans
      (by linarith only [hh'.2]))⟩

def roundedPhase (j : ℕ) := phase+0.004*roundedCos 70 j
def roundedCell (k : ℕ) := 1.15*roundedCos 24 k

theorem rounded_phase (j : ℕ) : |roundedPhase j-phase| ≤ 0.004 := by
  rw [roundedPhase,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact mul_le_of_le_one_right (by norm_num) (rounded_bound _ _)

theorem rounded_cell (k : ℕ) : |roundedCell k| ≤ 1.15 := by
  rw [roundedCell,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact mul_le_of_le_one_right (by norm_num) (rounded_bound _ _)

theorem phase_difference {j : ℕ} (hj : j ≤ 70) :
    |phasePoint (node 70 j)-roundedPhase j| ≤ 8e-58 := by
  rw [phasePoint,roundedPhase,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hj) (by norm_num)).trans (by norm_num)

theorem position_difference {k : ℕ} (hk : k ≤ 24) :
    |1.15*Real.cos (node 24 k)-roundedCell k| ≤ 2.3e-55 := by
  rw [roundedCell,←mul_sub,abs_mul,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hk) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Metric
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {θ ϕ x y : ℝ} {F : ℂ → ℂ}

/-- A uniform Cauchy estimate on a smaller concentric closed disk. -/
theorem disk_lip {r M : ℝ} {c : ℂ}
    (hd : ∀ z ∈ closedBall c (r+0.005), DifferentiableAt ℂ F z)
    (hb : ∀ z ∈ closedBall c (r+0.005), ‖F z‖ ≤ M)
    (hx : (x:ℂ) ∈ closedBall c r) (hy : (y:ℂ) ∈ closedBall c r) :
    |(F x).re-(F y).re| ≤ M*0.005⁻¹*|x-y| := by
  have hh (z : ℂ) (hz : z ∈ closedBall c r) :
      closedBall z 0.005 ⊆ closedBall c (r+0.005) := by
    intro u hu
    rw [mem_closedBall] at hz hu ⊢
    exact (dist_triangle u z c).trans ((add_le_add hu hz).trans_eq (add_comm _ _))
  have h₁ (z : ℂ) (hz : z ∈ closedBall c r) : DifferentiableAt ℂ F z :=
    hd z (hh z hz (mem_closedBall_self (by norm_num)))
  have h₂ (z : ℂ) (hz : z ∈ closedBall c r) : ‖deriv F z‖ ≤ M*0.005⁻¹ :=
    phase_deriv_estimate (by norm_num : (0:ℝ)<0.005)
      (fun u hu => (hd u (hh z hz hu)).differentiableWithinAt) (fun u hu => hb u (hh z hz hu))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le h₁ h₂ (convex_closedBall c r) hy hx
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  rw [←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

theorem rounded_phase_lip {j : ℕ} (hj : j ≤ 70)
    (hd : ∀ z, phaseLarge z → DifferentiableAt ℂ F z)
    (hb : ∀ z, phaseLarge z → ‖F z‖ ≤ 1e15) :
    |(F (phasePoint (node 70 j))).re-(F (roundedPhase j)).re| ≤ 2e-40 := by
  have hs (z : ℂ) (hz : z ∈ closedBall (pinned:ℂ) (0.004+0.005)) : phaseLarge z := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hz.trans (by norm_num)
  have he := disk_lip (F:=F) (r:=0.004) (c:=(pinned:ℂ)) (M:=1e15)
    (x:=phasePoint (node 70 j)) (y:=roundedPhase j)
    (fun z hz => hd z (hs z hz)) (fun z hz => hb z (hs z hz))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (samples_phase j))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (rounded_phase j))
  exact he.trans ((mul_le_mul_of_nonneg_left (phase_difference hj)
    (by norm_num : (0:ℝ) ≤ 1e15*0.005⁻¹)).trans (by norm_num))

theorem rounded_energy_diff {j : ℕ} (hj : j ≤ 70) :
    |originalEnergy classical (phasePoint (node 70 j))-meshEnergy (roundedPhase j)| ≤ 3.1e-33 := by
  have hh := rounded_phase_lip (F:=complexEnergy) hj (fun _ => complex_energy_diff)
    (fun _ => complex_energy_bound)
  have hs := abs_sub_le (originalEnergy classical (phasePoint (node 70 j)))
    (complexEnergy (phasePoint (node 70 j))).re (complexEnergy (roundedPhase j)).re
  have ht := error_energy (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_energy_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_energy (samples_phase j)) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_jump_diff {j : ℕ} (hj : j ≤ 70) :
    |jumpEnergy classical (phasePoint (node 70 j))-meshJump (roundedPhase j)| ≤ 2.3e-33 := by
  have hh := rounded_phase_lip (F:=complexJumps) hj (fun _ => complex_jumps_diff)
    (fun _ => complex_jumps_bound)
  have hs := abs_sub_le (jumpEnergy classical (phasePoint (node 70 j)))
    (complexJumps (phasePoint (node 70 j))).re (complexJumps (roundedPhase j)).re
  have ht := error_jumps (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_jump_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_jumps (samples_phase j)) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem slope_approx (ht : |θ-phase| ≤ 0.004) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 θ) θ i x - (cRow false true i θ x).re| ≤ 1e-42 := by
  rw [phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

theorem rounded_slope_phase {j : ℕ} (hj : j ≤ 70) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 (phasePoint (node 70 j))) (phasePoint (node 70 j)) i x -
      rowG (fitted0 (roundedPhase j)) (roundedPhase j) i x| ≤ 3e-40 := by
  have hh := rounded_phase_lip (F:=fun z => cRow false true i z x) hj
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num))
  have ht := slope_approx (rounded_phase j) i hx
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add (slope_approx (samples_phase j) i hx)
    ((abs_sub_le _ _ _).trans (add_le_add hh ht))).trans (by norm_num))

theorem rounded_slope_cell (ht : |θ-phase| ≤ 0.004) {k : ℕ} (hk : k ≤ 24) (i : Cell) :
    |rowG (fitted0 θ) θ i (1.15*Real.cos (node 24 k)) -
      rowG (fitted0 θ) θ i (roundedCell k)| ≤ 5e-48 := by
  let f := functionRow true (fitted0 θ) θ i
  have h := wide_fitted_range ht
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1.15+0.005)) : ‖f z‖ ≤ 1e5 := by
    rw [mem_closedBall,dist_zero_right] at hz
    exact (wide_complex_row_limit ht h (hz.trans (by norm_num)) i true).le.trans (by norm_num)
  have he := disk_lip (F:=f) (x:=1.15*Real.cos (node 24 k)) (y:=roundedCell k)
    (fun z _ => function_row_diff true (measurable_fit θ) h θ i z) hb
    (by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))
    (by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs];exact rounded_cell k)
  unfold f at he
  rw [real_G,real_G,Complex.ofReal_re,Complex.ofReal_re] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (position_difference hk)
    (by norm_num : (0:ℝ) ≤ 1e5*0.005⁻¹)).trans (by norm_num))

theorem rounded_strip_diff {j k : ℕ} (hj : j ≤ 70) (hk : k ≤ 24) (i : Cell) :
    |onCell classical i (phasePoint (node 70 j)) (node 24 k) -
      val430 (strip430 (roundedPhase j) i (roundedCell k))| ≤ 5.1e-14 := by
  let x := 1.15*Real.cos (node 24 k)
  let θ := phasePoint (node 70 j)
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hi : inCell i 1.15 θ (node 24 k) = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  have h₀ := rounded_slope_phase hj i hx
  have h₁ := rounded_slope_cell (rounded_phase j) hk i
  have h₂ := strip_error (rounded_phase j) i (rounded_cell k)
  have h₃ := strip430_error (rounded_phase j) i (rounded_cell k)
  rw [abs_sub_comm] at h₃
  change |onCell classical i θ _ - _| ≤ _
  rw [onCell,hi,physical_source_row classical (samples_phase j),actual_fitted (samples_phase j)]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ ((abs_sub_le _ _ _).trans
    (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))))).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x w : ℝ}

def weightedEnergy (θ : ℝ) : ℤ :=
  ∑ i : Cell, ∑ j : Fin 48, (weight430 θ i j+10261)*g430 θ i j^2

def weightedJumps (θ : ℝ) : ℤ :=
  ∑ k : Fin 11, (source430 (phaseCut θ (free k))+1026)*edge430 θ k^2

/-- Phase, position, density and likelihood inputs use rational operations
    and integer floors. The inequalities themselves are over integers. -/
structure RationalSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → 10^32*weightedEnergy (roundedPhase j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 70 → 10^33*weightedJumps (roundedPhase j) ≤ 147*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    10^14*|strip430 (roundedPhase j) i (roundedCell k)| ≤ 114*(d430:ℤ)

theorem rounded_square (m n : ℤ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hm : x ≤ val430 m) (h : |val430 n-w| ≤ 1e-24) :
    x*w^2 ≤ 1.000001*((↑((m*n^2):ℤ):ℝ)/(d430:ℝ)^3) + 1.01e-42 := by
  have he : (↑((m*n^2):ℤ):ℝ)/(d430:ℝ)^3 = val430 m*val430 n^2 := by
    simp only [val430,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (small_square h) hx).trans ?_
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by norm_num))
      (mul_le_of_le_one_left (by norm_num) hu)

theorem energy_enclosure (ht : |θ-phase| ≤ 0.004) :
    meshEnergy θ ≤ 1.000001*((weightedEnergy θ:ℝ)/(d430:ℝ)^3) + 624*1.01e-42 := by
  unfold meshEnergy weightedEnergy
  have he : 624*(1.01e-42:ℝ) = ∑ _ : Cell, ∑ _ : Fin 48, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  have hw : nodeWeight θ i j ≤ val430 (weight430 θ i j+10261) := by
    have h₀ : val430 10261 = 10261*eps430 := by
      rw [val430,eps430,mul_one_div]
      norm_num
    rw [phase_add,h₀]
    linarith only [(abs_le.mp (wide_node_weight_error ht i j)).1]
  exact rounded_square _ _ hm.le hh hw
    ((wide_g430_short ht (full_phase_grid_exact ht) i j).trans (by norm_num))

theorem jumps_enclosure (ht : |θ-phase| ≤ 0.004) :
    meshJump θ ≤ 1.000001*((weightedJumps θ:ℝ)/(d430:ℝ)^3) + 11*1.01e-42 := by
  unfold meshJump weightedJumps
  have he : 11*(1.01e-42:ℝ) = ∑ _ : Fin 11, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let x := phaseCut θ (free k)
  have hx : |x| ≤ 50 :=
    (wide_at_seam430 ht (leftCell k)
      (Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm))).1
  have hw : sourcePdf x ≤ val430 (source430 x+1026) := by
    have h₀ : val430 1026 = 1026*eps430 := by
      rw [val430,eps430,mul_one_div]
      norm_num
    rw [phase_add,h₀]
    linarith only [(abs_le.mp (phase_source hx)).1]
  exact rounded_square _ _ (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    hw (edge430_error ht k)

theorem RationalSamples.physical (h : RationalSamples) : PhysicalNodes classical where
  energy := by
    intro j hj
    let θ := roundedPhase j
    have hu : 10^32*(weightedEnergy θ:ℝ) ≤ 299*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (weightedEnergy θ:ℝ)/(d430:ℝ)^3 ≤ 2.99e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := energy_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_energy_diff hj)).2,he,hh]
  jumps := by
    intro j hj
    let θ := roundedPhase j
    have hu : 10^33*(weightedJumps θ:ℝ) ≤ 147*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (weightedJumps θ:ℝ)/(d430:ℝ)^3 ≤ 1.47e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := jumps_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_jump_diff hj)).2,he,hh]
  strips := by
    intro i k hk j hj
    let θ := roundedPhase j
    let z := roundedCell k
    have hu : 10^14*|(strip430 θ i z:ℝ)| ≤ 114*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.14e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    linarith only [he,(abs_sub_abs_le_abs_sub _ _).trans (rounded_strip_diff hj hk i)]

theorem nominal_from_rational (h : RationalSamples) (ht : |θ-phase| ≤ 0.002) :
    NominalTests classical θ :=
  nominal_from_nodes actual_approximations h.physical ht (full_cell_error classical (ht.trans (by norm_num)))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample

end Wits.Gaussian.V14.Inward.Jumps
end
