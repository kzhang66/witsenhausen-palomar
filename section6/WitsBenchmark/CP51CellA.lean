/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51Narrow_T
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

-- V14NewGramDifference 413a2eee6b7e713ecf08504b14b607e0c52082fbe7e15b9d048491fac0f6003a
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {n : ℕ} {θ φ : ℝ}

theorem multiple_angle (x : ℝ) (k : ℕ) : |sin (k*x)| ≤ k * |sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem mode_variation (k : ℕ) (s t : ℝ) :
    |mode k s-mode k t| ≤ (k:ℝ)^2 * |cos s-cos t| := by
  rw [mode,mode,cos_sub_cos,cos_sub_cos,show (k*s+k*t)/2=k*((s+t)/2) by ring,
    show (k*s-k*t)/2=k*((s-t)/2) by ring]
  simp only [abs_mul,abs_neg]
  calc
    _ ≤ |(2:ℝ)| * (k * |sin ((s+t)/2)|) * (k * |sin ((s-t)/2)|) := by
      gcongr
      · exact multiple_angle _ k
      exact multiple_angle _ k
    _ = _ := by ring

def defect (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := f t - interp n f t

theorem mode_variation_error (hn : 0<n) (hs : θ ∈ Icc (0:ℝ) π) (ht : φ ∈ Icc (0:ℝ) π)
    (k : ℕ) (hk : n ≤ k) :
    |defect n (mode k) θ - defect n (mode k) φ| ≤ 2*k^2 * |cos θ-cos φ| := by
  obtain ⟨m,hm,he⟩ := aliases hn k
  have h (t : ℝ) (hx : t ∈ Icc (0:ℝ) π) : interp n (mode k) t = mode m t := by
    have e : interp n (mode k) t = interp n (mode m) t :=
      sum_congr rfl (fun i _ => by rw [he])
    rw [e]
    exact exact_mode hn hm hx
  rw [defect,defect,h θ hs,h φ ht,sub_sub_sub_comm]
  have hl : (m:ℝ) ≤ k := by exact_mod_cast hm.trans hk
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hl 2)
    (abs_nonneg (cos θ - cos φ))
  refine (abs_sub _ _).trans ((add_le_add (mode_variation k θ φ)
    ((mode_variation m θ φ).trans hu)).trans ?_)
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramVariation c28ab22a4a0d2182091d1f8dbfef393f684b2fc29a09e4b3ee62fade0093524e
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {n : ℕ} {r h M θ φ : ℝ} {f : ℝ → ℝ}

theorem defect_zero (hn : 0<n) (hs : θ ∈ Icc (0:ℝ) π) {k : ℕ} (hk : k ≤ n) :
    defect n (mode k) θ = 0 := by
  unfold defect mode
  rw [exact_mode hn hk hs,sub_self]

theorem tail_summable (hr : 1 < r) (n : ℕ) (h : ℝ) :
    Summable (fun i : ℕ => (((n:ℝ)+1+i)^2/h) * (r⁻¹)^(n+1+i)) := by
  have hp := one_pos.trans hr
  have hw : ‖r⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
    exact inv_lt_one_of_one_lt₀ hr
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 2 hw).comp_injective
    (show Function.Injective (fun i : ℕ => n+1+i) from fun _ _ e => Nat.add_left_cancel e)
  apply (ht.div_const h).congr
  intro i
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem partial_variation (hn : 0<n) (hs : θ ∈ Icc (0:ℝ) π) (ht : φ ∈ Icc (0:ℝ) π)
    (hp : 0 ≤ M) (hr : 1 < r) (hh : 0 < h) {a : ℕ → ℝ}
    (ha : ∀ i, |a i| ≤ 2*M*(r⁻¹)^i) (l : ℕ) :
    |∑ k ∈ range (n+1+l), a k*(defect n (mode k) θ - defect n (mode k) φ)| ≤
      diffTail M r n h * (h * |cos θ - cos φ|) := by
  have low : ∑ k ∈ range (n+1), a k*(defect n (mode k) θ - defect n (mode k) φ) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [defect_zero hn hs hl,defect_zero hn ht hl,sub_self,mul_zero]
  rw [sum_range_add,low,zero_add,diffTail]
  have rp := one_pos.trans hr
  have hg := (tail_summable hr n h).sum_le_tsum (range l) (fun i _ => by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*M by positivity)) (by positivity)))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  refine (mul_le_mul (ha _) (mode_variation_error hn hs ht (n+1+i) (by omega))
    (abs_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  push_cast
  field_simp
  ring

theorem variation (hn : 0<n) (hs : θ ∈ Icc (0:ℝ) π) (ht : φ ∈ Icc (0:ℝ) π)
    (hp : 0 ≤ M) (hr : 1 < r) (hh : 0 < h) (u : Expansion M r f) :
    |defect n f θ - defect n f φ| ≤ diffTail M r n h * (h * |cos θ - cos φ|) := by
  obtain ⟨a,ha,hsum⟩ := u
  let g (l : ℕ) (t : ℝ) := ∑ k ∈ range (n+1+l), a k * mode k t
  have conv (t : ℝ) (b : t ∈ Icc (0:ℝ) π) : Tendsto (fun l => g l t) atTop (𝓝 (f t)) :=
    (hsum t b).tendsto_sum_nat.comp
      (tendsto_atTop_mono (f:=fun l : ℕ => l) (g:=fun l => n+1+l)
        (fun l => by change l ≤ n+1+l; omega) tendsto_id)
  have limit (t : ℝ) (b : t ∈ Icc (0:ℝ) π) :
      Tendsto (fun l => defect n (g l) t) atTop (𝓝 (defect n f t)) := by
    unfold defect interp
    refine (conv t b).sub (tendsto_finsetSum _ fun j hj => ?_)
    exact (conv _ (node_angle hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).const_mul _
  have he (l : ℕ) (t : ℝ) : defect n (g l) t =
      ∑ k ∈ range (n+1+l), a k * defect n (mode k) t := by
    simp only [defect,g,interp,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    ring
  refine le_of_tendsto' ((limit θ hs).sub (limit φ ht)).abs ?_
  intro l
  change |defect n (g l) θ - defect n (g l) φ| ≤ _
  rw [he,he,←sum_sub_distrib]
  simp_rw [←mul_sub]
  exact partial_variation hn hs ht hp hr hh ha l

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramDerivative 7423132ef0a7c2291d9f1351ba70b1fc760524a1f32725d0c643334e4628a92c
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {n : ℕ} {r h M c d a b x : ℝ} {f : ℝ → ℝ}

/-- Use either inward half interval at the endpoints. -/
theorem derivative_from_variation (hab : a < b) (hx : x ∈ Icc a b)
    (hd : HasDerivAt f d x)
    (hl : ∀ y ∈ Icc a b, |f y-f x| ≤ M * |y-x|) : |d| ≤ M := by
  have l := (hasDerivAt_iff_tendsto_slope.mp hd).abs
  have eq (y : ℝ) (hy : y ∈ Icc a b) (hn : y ≠ x) : |slope f x y| ≤ M := by
    rw [slope_def_field,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mpr (hl y hy)
  rcases hx.2.eq_or_lt with he|hu
  · have ha := hab.trans_eq he.symm
    apply le_of_tendsto (l.mono_left (nhdsLT_le_nhdsNE x))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)]
      with y hy hy'
    change y < x at hy
    exact eq y ⟨le_of_lt hy',hy.le.trans hx.2⟩ hy.ne
  apply le_of_tendsto (l.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)]
    with y hy hy'
  change x < y at hy
  exact eq y ⟨hx.1.trans hy.le,le_of_lt hy'⟩ hy.ne'

def phaseError (n : ℕ) (c h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  defect n f (arccos ((x-c)/h))

theorem to_phase (hh : 0<h) (hx : x ∈ Icc (c-h) (c+h)) :
    cos (arccos ((x-c)/h)) = (x-c)/h :=
  cos_arccos ((le_div_iff₀ hh).mpr (by linarith only [hx.1]))
    ((div_le_iff₀ hh).mpr (by linarith only [hx.2]))

theorem phase_derivative (hn : 0<n) (hp : 0 ≤ M) (hr : 1 < r) (hh : 0 < h)
    (u : Expansion M r f) (hx : x ∈ Icc (c-h) (c+h))
    (hd : HasDerivAt (phaseError n c h f) d x) :
    |d| ≤ diffTail M r n h := by
  apply derivative_from_variation (by linarith only [hh] : c-h < c+h) hx hd
  intro y hy
  let t (w : ℝ) := arccos ((w-c)/h)
  have hm (w : ℝ) : t w ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have e := variation hn (hm y) (hm x) hp hr hh u
  dsimp only [t] at e
  rw [to_phase hh hy,to_phase hh hx,←sub_div,sub_sub_sub_cancel_right,
    abs_div,abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at e
  exact e

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramLobatto 1843adca90279e3d0954816bb92970eed157ab4ab01493d7365876fb7a1386b5
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {n : ℕ} {t x : ℝ}

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x - cheb n x

theorem cheb_at (k : ℕ) (t : ℝ) : cheb k (cos t) = cos (k*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more k h₀ h₁ =>
    rw [cheb,h₁,h₀]
    have h := cos_add (((k+1:ℕ):ℝ)*t) t
    have e := cos_sub (((k+1:ℕ):ℝ)*t) t
    rw [show ((k+1:ℕ):ℝ)*t+t = ((k+2:ℕ):ℝ)*t by push_cast;ring] at h
    rw [show ((k+1:ℕ):ℝ)*t-t = k*t by push_cast;ring] at e
    linarith only [h,e]

theorem cheb_diff (k : ℕ) : ContDiff ℝ 1 (cheb k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_id
  | more k h₀ h₁ =>
    exact (((contDiff_const).mul contDiff_id).mul h₁).sub h₀

def lobatto (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ range (n+1), (∑ k ∈ range (n+1),
    2*weight n j*weight n k/n * cheb k x * cos (k*node n j)) * a j

theorem lobatto_diff (n : ℕ) (a : ℕ → ℝ) : ContDiff ℝ 1 (lobatto n a) := by
  unfold lobatto
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.sum
  intro k _
  exact (contDiff_const.mul (cheb_diff k)).mul contDiff_const

theorem lobatto_at (hn : 0<n) (a : ℕ → ℝ) (ht : t ∈ Icc (0:ℝ) π) :
    lobatto n a (cos t) = ∑ j ∈ range (n+1), cardinal n j t * a j := by
  apply sum_congr rfl
  intro j hj
  simp_rw [representation hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ht,cheb_at]

theorem lobatto_sum (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    lobatto n a (cos t) =
      ∑ k ∈ range (n+1), (∑ j ∈ range (n+1),
        2*weight n j*weight n k/n * cos (k*node n j) * a j) * cos (k*t) := by
  simp only [lobatto,sum_mul,cheb_at]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

theorem lobatto_bound {a : ℕ → ℝ} {L E : ℝ}
    (hn : 0<n) (hL : ∀ t ∈ Icc (0:ℝ) π, lebesgue n t ≤ L)
    (hE : 0 ≤ E) (ha : ∀ j, j ≤ n → |a j| ≤ E) (hx : x ∈ Icc (-1:ℝ) 1) :
    |lobatto n a x| ≤ L*E := by
  have ht : arccos x ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [←cos_arccos hx.1 hx.2,lobatto_at hn a ht]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hL _ ht) hE))
  unfold lebesgue
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [abs_mul,magnitude]
  exact mul_le_mul_of_nonneg_left (ha _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (by rw [←magnitude]; exact abs_nonneg _)

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinWeights 68bc303b4a0a7e0ca4f3fc30c85f36f0bf2cc808e05429a5c6c4d820d9cec4cb
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n j k : ℕ}

def angle (n j : ℕ) : ℝ := ((j:ℝ)+1/2)*π/n

theorem in_angle (hj : j < n) : angle n j ∈ Ioo (0:ℝ) π := by
  have hn : 0 < n := by omega
  have hb : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hb pi_pos.le,pi_pos]

theorem peak (hn : 0 < n) (j : ℕ) :
    cos (n * angle n j) = 0 ∧ sin (n * angle n j) = (-1)^j := by
  have e : n * angle n j = π/2 + j*π := by unfold angle;field_simp;ring
  rw [e,Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi,cos_pi_div_two,sin_pi_div_two]
  simp

private theorem collapse (n : ℕ) (s : ℝ) :
    (∑ j ∈ range n, cos (((j:ℝ)+1/2)*s)) * (2*sin (s/2)) = sin (n*s) := by
  induction n with
  | zero => simp
  | succ m h =>
    rw [sum_range_succ,add_mul,h,Nat.cast_succ]
    have a := sin_add (((m:ℝ)+1/2)*s) (s/2)
    have b := sin_sub (((m:ℝ)+1/2)*s) (s/2)
    rw [show ((m:ℝ)+1/2)*s+s/2 = (m+1:ℝ)*s by ring] at a
    rw [show ((m:ℝ)+1/2)*s-s/2 = (m:ℝ)*s by ring] at b
    linarith only [a,b]

theorem cancel (hk : 0 < k) (hu : k ≤ n) :
    (∑ j ∈ range n, cos (k * angle n j)) = 0 := by
  have hn := hk.trans_le hu
  let s := (k:ℝ)*π/n
  have hs : (n:ℝ)*s = k*π := by unfold s;field_simp
  have e (j : ℕ) : (k:ℝ) * angle n j = ((j:ℝ)+1/2)*s := by unfold angle s;ring
  have sp : 0 < s := by unfold s;positivity
  have sl : s ≤ π := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
    rw [mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) pi_pos.le
  have hp : 0 < sin (s/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [pi_pos,sl])
  simp_rw [e]
  apply mul_right_cancel₀ (show 2 * sin (s/2) ≠ 0 by positivity)
  rw [collapse,hs,Real.sin_nat_mul_pi,zero_mul]

def mass (n j : ℕ) := ((n:ℝ) * (1 - cos (angle n j)))⁻¹

private theorem denom (hj : j < n) : 0 < 1 - cos (angle n j) := by
  obtain ⟨h₁,h₂⟩ := in_angle hj
  have h := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨h₁.le,h₂.le⟩ h₁
  rw [cos_zero] at h
  exact sub_pos.mpr h

theorem mass_pos (hj : j < n) : 0 < mass n j := by
  have hn : 0 < n := by omega
  exact inv_pos.mpr (mul_pos (by positivity) (denom hj))

theorem mass_scale (hj : j < n) :
    mass n j * (1 - cos (angle n j)) = (n:ℝ)⁻¹ := by
  rw [mass,mul_inv, mul_assoc,inv_mul_cancel₀ (denom hj).ne',mul_one]

def moment (n k : ℕ) := ∑ j ∈ range n, mass n j * cos (k * angle n j)

private theorem start (hn : 0 < n) : moment n 0 - moment n 1 = 1 := by
  rw [moment,moment,←sum_sub_distrib]
  have h (j : ℕ) (hj : j ∈ range n) :
      mass n j*cos ((0:ℕ)*angle n j)-mass n j*cos ((1:ℕ)*angle n j) = (n:ℝ)⁻¹ := by
    rw [←mul_sub,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,cos_zero,mass_scale (mem_range.mp hj)]
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem difference (hk : k < n) : moment n k - moment n (k+1) = 1 := by
  induction k with
  | zero => exact start hk
  | succ m ih =>
    have h (j : ℕ) (hj : j ∈ range n) :
        mass n j * cos (m*angle n j) + mass n j * cos ((m+1+1:ℕ)*angle n j)
          - (mass n j*cos ((m+1:ℕ)*angle n j) + mass n j*cos ((m+1:ℕ)*angle n j)) =
        (-2*(n:ℝ)⁻¹)*cos ((m+1:ℕ)*angle n j) := by
      let u := angle n j
      let v := ((m+1:ℕ):ℝ)*u
      have e : (m:ℝ)*u = v-u := by unfold v;push_cast;ring
      have e' : ((m+1+1:ℕ):ℝ)*u = v+u := by unfold v;push_cast;ring
      rw [←mass_scale (mem_range.mp hj),e,e',cos_sub,cos_add]
      unfold v u
      ring
    have he := sum_congr rfl h
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,
      cancel (Nat.succ_pos m) hk.le,mul_zero] at he
    have hp := ih (by omega)
    unfold moment at hp ⊢
    linarith only [hp,he]

theorem moment_formula (hn : 0 < n) (hk : k ≤ n) :
    moment n k = (n:ℝ) - k := by
  have e (i : ℕ) (hi : i ≤ n) : moment n i = moment n 0 - (i:ℝ) := by
    induction i with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ]
      linarith only [difference (show a < n from hi),ih (by omega)]
  have p : moment n n = 0 := by
    unfold moment
    exact sum_eq_zero (fun j _ => by rw [(peak hn j).1,mul_zero])
  linarith only [p,e n le_rfl,e k hk]

theorem total (hn : 0 < n) : (∑ j ∈ range n, mass n j) = (n:ℝ) := by
  simpa [moment] using moment_formula hn (Nat.zero_le n)

theorem signed_sine (hn : 0 < n) (hk : k ≤ n) :
    (∑ j ∈ range n, mass n j * (-1)^j * sin (k * angle n j)) = (k:ℝ) := by
  have h := moment_formula hn (Nat.sub_le n k)
  have e (j : ℕ) : cos (((n-k:ℕ):ℝ)*angle n j) = (-1)^j * sin (k * angle n j) := by
    rw [Nat.cast_sub hk,sub_mul,cos_sub,(peak hn j).1,(peak hn j).2,zero_mul,zero_add]
  unfold moment at h
  simp_rw [e,←mul_assoc,Nat.cast_sub hk] at h
  linarith only [h]

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinRiesz 99e9d2f9eb7f009a410db10b8a1b044fe3e6603763e18f3d37374b461f5cc627
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n : ℕ} {f : ℝ → ℝ} {M : ℝ}

def harmonics (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ range (n+1), (a k * cos (k*x) + b k * sin (k*x))

def Trig (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ a b, f = harmonics n a b

def rotated (a b : ℕ → ℝ) (k : ℕ) (x : ℝ) :=
  b k * cos (k*x) - a k * sin (k*x)

theorem derivative (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (harmonics n a b) (∑ k ∈ range (n+1), (k:ℝ) * rotated a b k x) x := by
  refine HasDerivAt.fun_sum (A := fun k : ℕ => fun t : ℝ =>
    a k * cos (k*t) + b k * sin (k*t)) fun k _ => ?_
  have h := (hasDerivAt_id' x).const_mul (k:ℝ)
  convert (h.cos.const_mul (a k)).add (h.sin.const_mul (b k)) using 1
  unfold rotated
  ring

theorem Trig.smooth (h : Trig n f) : Differentiable ℝ f := by
  obtain ⟨a,b,rfl⟩ := h
  exact fun x => (derivative n a b x).differentiableAt

theorem Trig.diff (h : Trig n f) : Trig n (deriv f) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨fun k => (k:ℝ) * b k,fun k => -(k:ℝ) * a k,funext fun x => ?_⟩
  rw [(derivative n a b x).deriv,harmonics]
  exact sum_congr rfl (fun k _ => by unfold rotated;ring)

theorem odd_part (n : ℕ) (a b : ℕ → ℝ) (x u : ℝ) :
    (harmonics n a b (x+u) - harmonics n a b (x-u))/2 =
    ∑ k ∈ range (n+1), sin (k*u) * rotated a b k x := by
  rw [harmonics,harmonics,←sum_sub_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add (k:ℝ),mul_sub (k:ℝ),cos_add,cos_sub,sin_add,sin_sub,rotated]
  ring

/-- Finite Riesz formula at every base point. -/
theorem riesz (hn : 0 < n) (h : Trig n f) (x : ℝ) :
    deriv f x = ∑ j ∈ range n, mass n j * (-1)^j *
      ((f (x+angle n j) - f (x-angle n j))/2) := by
  obtain ⟨a,b,rfl⟩ := h
  rw [(derivative n a b x).deriv]
  simp_rw [odd_part,mul_sum,←mul_assoc]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun k hk => ?_
  rw [←sum_mul,signed_sine hn (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem first (hn : 0 < n) (h : Trig n f) (hb : ∀ x, |f x| ≤ M) (x : ℝ) :
    |deriv f x| ≤ n * M := by
  rw [riesz hn h x]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : (n:ℝ)*M = ∑ j ∈ range n, mass n j*M := by rw [←sum_mul,total hn]
  rw [e]
  refine sum_le_sum fun j hj => ?_
  have hp := mass_pos (mem_range.mp hj)
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact abs_le.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb (x+angle n j))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hb (x-angle n j))
    constructor <;> linarith only [h₁,h₂,h₃,h₄])

theorem second (hn : 0 < n) (h : Trig n f) (hb : ∀ x, |f x| ≤ M) (x : ℝ) :
    |deriv (deriv f) x| ≤ (n:ℝ)^2 * M := by
  rw [sq,mul_assoc]
  exact first hn h.diff (first hn h hb) x

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinKernel 091aee0afe2a0029d50e6dd82d6ef3689ada86548518f2cd407a98345b52da6d
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n j k : ℕ} {x t : ℝ}

/-- Positive interpolation weights outside the extreme half-grid points. -/
def basis (n : ℕ) (x : ℝ) (j : ℕ) := x / (x - cos (angle n j))

theorem angle_cos (hj : j < n) : |cos (angle n j)| ≤ cos (angle n 0) := by
  have hn : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := in_angle hn
  obtain ⟨h₃,h₄⟩ := in_angle hj
  have e : angle n 0 ≤ angle n j := by
    unfold angle
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ pi_pos.le
    simp
  have f : angle n j ≤ π-angle n 0 := by
    rw [le_sub_iff_add_le,angle,angle,←add_div]
    have g : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
    rw [Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_right g pi_pos.le]
  refine abs_le.mpr ⟨?_,strictAntiOn_cos.antitoneOn ⟨h₁.le,h₂.le⟩ ⟨h₃.le,h₄.le⟩ e⟩
  rw [←Real.cos_pi_sub]
  exact strictAntiOn_cos.antitoneOn ⟨h₃.le,h₄.le⟩
    ⟨sub_nonneg.mpr h₂.le,sub_le_self _ h₁.le⟩ f

theorem basis_pos (hj : j < n) (hx : cos (angle n 0) < |x|) :
    0 < basis n x j ∧ basis n x j * (x - cos (angle n j)) = x := by
  have hh := (angle_cos hj).trans_lt hx
  have hn : x - cos (angle n j) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hh.ne (congrArg abs h.symm))
  refine ⟨?_,div_mul_cancel₀ _ hn⟩
  unfold basis
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hh
    exact div_pos ((abs_nonneg _).trans_lt hh) (sub_pos.mpr ((le_abs_self _).trans_lt hh))
  rw [abs_of_nonpos h] at hh
  have g := neg_le_abs (cos (angle n j))
  exact div_pos_of_neg_of_neg (by linarith only [hh,abs_nonneg (cos (angle n j))])
    (by linarith only [hh,g])

def score (n : ℕ) (x : ℝ) (k : ℕ) :=
  ∑ j ∈ range n, basis n x j * (-1)^j * sin (k * angle n j)

theorem score_zero (n : ℕ) (x : ℝ) : score n x 0 = 0 := by simp [score]

theorem score_top (hn : 0 < n) (x : ℝ) :
    score n x n = ∑ j ∈ range n, basis n x j := by
  refine sum_congr rfl fun j _ => ?_
  rw [(peak hn j).2,mul_assoc,←mul_pow]
  norm_num

theorem sin_step (j : ℕ) (v : ℝ) :
    sin ((j+2:ℕ)*v) + sin (j*v) = 2 * cos v * sin ((j+1:ℕ)*v) := by
  have a := sin_add (((j+1:ℕ):ℝ)*v) v
  have b := sin_sub (((j+1:ℕ):ℝ)*v) v
  rw [show ((j+1:ℕ):ℝ)*v+v = ((j+2:ℕ):ℝ)*v by push_cast;ring] at a
  rw [show ((j+1:ℕ):ℝ)*v-v = (j:ℝ)*v by push_cast;ring] at b
  linarith only [a,b]

theorem score_step (hx : cos (angle n 0) < |x|) (hk : k+1 < n) :
    score n x (k+2) + score n x k = 2 * x * score n x (k+1) := by
  have hn : 0 < n := by omega
  have h (j : ℕ) (hj : j ∈ range n) :
      basis n x j*(-1)^j*sin ((k+2:ℕ)*angle n j) + basis n x j*(-1)^j*sin (k*angle n j) =
      2*x*(basis n x j*(-1)^j*sin ((k+1:ℕ)*angle n j))
        - 2*x*cos (((n-(k+1):ℕ):ℝ)*angle n j) := by
    rw [←mul_add,sin_step,Nat.cast_sub hk.le,sub_mul,cos_sub,(peak hn j).1,(peak hn j).2,
      zero_mul,zero_add]
    have e := (basis_pos (mem_range.mp hj) hx).2
    linarith only [congrArg (fun z : ℝ => 2*z*(-1)^j*sin ((k+1:ℕ)*angle n j)) e]
  have e := sum_congr rfl h
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    cancel (Nat.sub_pos_of_lt hk) (Nat.sub_le _ _),mul_zero,sub_zero] at e
  exact e

theorem score_balance (hx : cos (angle n 0) < |cos t|) (hk : k ≤ n) :
    score n (cos t) k * sin t = score n (cos t) 1 * sin (k*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [score_zero]
  | one => simp
  | more k h₁ h₂ =>
    have p := h₁ (by omega)
    have q := h₂ (by omega)
    have u := score_step hx (show k+1 < n by omega)
    have v := sin_step k t
    linarith only [congrArg (fun z : ℝ => z*sin t) u,
      congrArg (fun z : ℝ => score n (cos t) 1*z) v,
      congrArg (fun z : ℝ => 2*cos t*z) q,p]

theorem score_identity (hn : 0 < n) (hx : cos (angle n 0) < |cos t|)
    (ht : sin t ≠ 0) (hk : k ≤ n) :
    (∑ j ∈ range n, basis n (cos t) j) * sin (k*t) =
    sin (n*t) * score n (cos t) k := by
  apply mul_right_cancel₀ ht
  rw [←score_top hn,mul_right_comm,score_balance hx le_rfl,mul_assoc (sin _),
    score_balance hx hk]
  ring

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinSchur e7dd1ab7a5dba970983bad6e1d866fd1ff907e9ba95a6c703793f5740d0eeee3
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n : ℕ} {f : ℝ → ℝ} {M t : ℝ}

theorem sin_majorant (k : ℕ) (u : ℝ) : |sin (k*u)| ≤ k * |sin u| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem odd_score (hn : 0 < n) (hx : cos (angle n 0) < |cos t|)
    (ht : sin t ≠ 0) (h : Trig n f) (ho : ∀ u, f (-u) = -f u) :
    (∑ j ∈ range n, basis n (cos t) j) * f t =
    sin (n*t) * (∑ j ∈ range n, basis n (cos t) j * (-1)^j * f (angle n j)) := by
  obtain ⟨a,b,rfl⟩ := h
  have h₁ (u : ℝ) : harmonics n a b u =
      ∑ k ∈ range (n+1), sin (k*u) * rotated a b k 0 := by
    rw [←odd_part,zero_add,zero_sub,ho]
    ring
  simp_rw [h₁]
  have h₂ (j : ℕ) :
      basis n (cos t) j * (-1)^j * (∑ k ∈ range (n+1), sin (k*angle n j)*rotated a b k 0) =
      ∑ k ∈ range (n+1), (basis n (cos t) j * (-1)^j * sin (k*angle n j))*rotated a b k 0 := by
    simp_rw [mul_sum,←mul_assoc]
  simp_rw [h₂]
  rw [sum_comm (s:=range n) (t:=range (n+1)),mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [←mul_assoc,score_identity hn hx ht (Nat.le_of_lt_succ (mem_range.mp hk)),mul_assoc,
    score,←sum_mul]

theorem schur (hn : 0 < n) (h : Trig n f) (ho : ∀ u, f (-u) = -f u)
    (hb : ∀ u, |f u| ≤ M) (t : ℝ) (ht : sin t ≠ 0) : |f t| ≤ n * M * |sin t| := by
  have hp := (abs_nonneg (f 0)).trans (hb 0)
  rcases lt_or_ge (cos (angle n 0)) |cos t| with hx|hx
  · have sp (j : ℕ) (hj : j ∈ range n) := (basis_pos (mem_range.mp hj) hx).1
    have sb := sum_pos sp (Finset.nonempty_range_iff.mpr hn.ne')
    have b : |∑ j ∈ range n, basis n (cos t) j * (-1)^j * f (angle n j)| ≤
        (∑ j ∈ range n, basis n (cos t) j)*M := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_mul,abs_of_pos (sp j hj),abs_pow,abs_neg,abs_one,one_pow,mul_one]
      exact mul_le_mul_of_nonneg_left (hb _) (sp j hj).le
    have e := congrArg abs (odd_score hn hx ht h ho)
    rw [abs_mul,abs_mul,abs_of_pos sb] at e
    apply le_of_mul_le_mul_left _ sb
    rw [e]
    refine (mul_le_mul (sin_majorant n t) b (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have e := sin_majorant n (angle n 0)
  rw [(peak hn 0).2,pow_zero,abs_one] at e
  have a : |sin (angle n 0)| ≤ |sin t| := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hc
    nlinarith only [hc,sin_sq_add_cos_sq t,sin_sq_add_cos_sq (angle n 0),
      sq_abs (sin t),sq_abs (sin (angle n 0)),abs_nonneg (sin t)]
  have b := e.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
  exact (hb t).trans (by linarith only [mul_le_mul_of_nonneg_right b hp])

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramSample 90c087a5fa31461ede089c52e65b7051a15b459f33fbbe71fa96e2348041651e
section
open Set Real Finset Filter
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem nearest {x : ℝ} (hx : x ∈ Icc (0:ℝ) π) :
    ∃ j : ℕ, j ≤ 240 ∧ |node 240 j - x| ≤ π/480 := by
  let q := 240*x/π
  let j := ⌊q+1/2⌋₊
  have h₁ : (j:ℝ) ≤ q+1/2 :=
    Nat.floor_le (by unfold q;have := hx.1; positivity)
  have h₂ : q+1/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have he : q * π = 240*x := div_mul_cancel₀ _ pi_pos.ne'
  have hu : q ≤ 240 := (div_le_iff₀ pi_pos).mpr (by linarith only [hx.2])
  have b : (j:ℝ) < 241 := by linarith only [h₁,hu]
  have bj : j < 241 := by exact_mod_cast b
  refine ⟨j,by omega,?_⟩
  rw [node,abs_le]
  norm_num
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ pi_pos.le,
    mul_lt_mul_of_pos_right h₂ pi_pos,he]

private theorem acceleration (f d e : ℝ → ℝ) (K : ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hz : d 0 = 0) (he : ∀ t, -K ≤ e t) : f 0 ≤ f 1 + K/2 := by
  let F := fun x => f x + K*x^2/2
  let D := fun x => d x + K*x
  have ht (t : ℝ) : HasDerivAt F (D t) t := by
    unfold F D
    convert (hf t).add (((hasDerivAt_pow 2 t).const_mul K).div_const 2) using 1
    norm_num
    ring
  obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope F D (zero_lt_one' ℝ)
    (fun x _ => (ht x).continuousAt.continuousWithinAt) (fun x _ => ht x)
  obtain ⟨t,_,et⟩ := exists_hasDerivAt_eq_slope d e hs.1
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have g := he t
  rw [et,hz,sub_zero,sub_zero,le_div_iff₀ hs.1] at g
  unfold F D at es
  norm_num at es
  linarith only [es,g]

private theorem positive_sample {x M : ℝ} (f d e : ℝ → ℝ)
    (hx : x ∈ Icc (0:ℝ) π) (hn : 0 ≤ f x)
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (e t) t)
    (hmax : ∀ t, f t ≤ f x) (he : ∀ t, |e t| ≤ 128^2*f x)
    (hs : ∀ j : ℕ, j ≤ 240 → f (node 240 j) ≤ M) :
    f x ≤ 1.55*M := by
  have hm : IsLocalMax f x := Filter.Eventually.of_forall hmax
  have hz : d x = 0 := hm.hasDerivAt_eq_zero (hf x)
  obtain ⟨j,hj,h⟩ := nearest hx
  let v := node 240 j-x
  let y := fun t => x+t*v
  have dy (t : ℝ) : HasDerivAt y v t := by
    simpa [y] using (((hasDerivAt_id' t).mul_const v).const_add x)
  have h₁ (t : ℝ) : HasDerivAt (fun s => f (y s)) (d (y t)*v) t :=
    (hf _).comp t (dy t)
  have h₂ (t : ℝ) : HasDerivAt (fun s => d (y s)*v) (e (y t)*v*v) t :=
    ((hd _).comp t (dy t)).mul_const v
  have h₃ (t : ℝ) : -(128^2*f x*v^2) ≤ e (y t)*v*v := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (he (y t))).1 (sq_nonneg v)]
  have a := acceleration _ _ _ _ h₁ h₂ (by simp [y,hz]) h₃
  have e₀ : y 0 = x := by simp [y]
  have e₁ : y 1 = node 240 j := by unfold y v;ring
  rw [e₀,e₁] at a
  have b : |v| ≤ 3.15/480 := h.trans (div_le_div_of_nonneg_right pi_lt_d2.le (by norm_num))
  have c := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at c
  linarith only [a,hs j hj,hn,mul_le_mul_of_nonneg_left c hn]

theorem sample_factor {x M : ℝ} (f d e : ℝ → ℝ) (hx : x ∈ Icc (0:ℝ) π)
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (e t) t)
    (hmax : ∀ t, |f t| ≤ |f x|) (he : ∀ t, |e t| ≤ 128^2*|f x|)
    (hs : ∀ j : ℕ, j ≤ 240 → |f (node 240 j)| ≤ M) :
    ∀ t, |f t| ≤ 1.55*M := by
  intro t
  apply (hmax t).trans
  rcases le_total 0 (f x) with b|b
  · rw [abs_of_nonneg b] at hmax he ⊢
    exact positive_sample f d e hx b hf hd
      (fun s => (le_abs_self _).trans (hmax s)) he
      (fun j hj => (le_abs_self _).trans (hs j hj))
  · rw [abs_of_nonpos b] at hmax he ⊢
    exact positive_sample (fun s => -f s) (fun s => -d s) (fun s => -e s)
      hx (neg_nonneg.mpr b) (fun s => (hf s).neg) (fun s => (hd s).neg)
      (fun s => (neg_le_abs _).trans (hmax s)) (fun s => by rw [abs_neg];exact he s)
      (fun j hj => (neg_le_abs _).trans (hs j hj))

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinSample 8f0222dce8343b52e5a0e160e85a9a53e23d5d2f8e8c9ec7292a2816258bbd2d
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n k : ℕ} {f : ℝ → ℝ} {M t u : ℝ}

def Cosine (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∀ x, f x = ∑ k ∈ range (n+1), a k * cos (k*x)

theorem Cosine.trig (h : Cosine n f) : Trig n f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,0,funext fun x => by simp [harmonics,ha]⟩

private theorem cos_step (x : ℝ) (j : ℕ) :
    cos ((j+2:ℕ)*x) = 2 * cos x * cos ((j+1:ℕ)*x) - cos (j*x) := by
  have h := cos_add (((j+1:ℕ):ℝ)*x) x
  have e := cos_sub (((j+1:ℕ):ℝ)*x) x
  rw [show ((j+1:ℕ):ℝ)*x+x = ((j+2:ℕ):ℝ)*x by push_cast;ring] at h
  rw [show ((j+1:ℕ):ℝ)*x-x = j*x by push_cast;ring] at e
  linarith only [h,e]

theorem cos_ext (h : cos t = cos u) (j : ℕ) : cos (j*t) = cos (j*u) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h
  | more j a b => rw [cos_step,cos_step u j,h,a,b]

theorem Cosine.ext (h : Cosine n f) (he : cos t = cos u) : f t = f u := by
  obtain ⟨a,ha⟩ := h
  rw [ha,ha]
  exact sum_congr rfl (fun j _ => by rw [cos_ext he j])

theorem Cosine.peak_in (h : Cosine n f) :
    ∃ x ∈ Icc (0:ℝ) π, ∀ t, |f t| ≤ |f x| := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le)
    h.trig.smooth.continuous.abs.continuousOn
  refine ⟨x,hx,fun t => ?_⟩
  have he : f (arccos (cos t)) = f t := h.ext (cos_arccos (neg_one_le_cos t) (cos_le_one t))
  rw [←he]
  exact hm ⟨arccos_nonneg _,arccos_le_pi _⟩

/-- The factor in the wide thirteen-cell estimate, without a supplied
    maximizer or a derivative bound. -/
theorem sample (h : Cosine 128 f)
    (hs : ∀ j : ℕ, j ≤ 240 → |f (node 240 j)| ≤ M) :
    ∀ t, |f t| ≤ 1.55*M := by
  obtain ⟨x,hx,hm⟩ := h.peak_in
  exact sample_factor f (deriv f) (deriv (deriv f)) hx
    (fun t => (h.trig.smooth t).hasDerivAt)
    (fun t => (h.trig.diff.smooth t).hasDerivAt)
    hm (by simpa only [Nat.cast_ofNat] using second (by decide) h.trig hm) hs

theorem scale {d H : ℝ} (hn : 0 < n) (h : Trig n f) (hb : ∀ x, |f x| ≤ M)
    (he : deriv f t = d * H) {l : ℝ} (hl : 0 < l) (hh : l ≤ |H|) :
    |d| ≤ n * M / l := by
  have b := first hn h hb t
  rw [he,abs_mul] at b
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hh (abs_nonneg d)).trans b)

theorem wide (h : Cosine 128 f)
    (hs : ∀ j : ℕ, j ≤ 240 → |f (node 240 j)| ≤ 2.11e-12)
    (hc : |cos t| ≤ 0.6) {d : ℝ} (he : deriv f t = d * (-0.10 * sin t)) :
    |d| ≤ 1.55 * 2.11e-12 * 128 / 0.08 := by
  have hb : 0.8 ≤ |sin t| := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hc 2
    nlinarith only [h₁,sq_abs (cos t),sq_abs (sin t),sin_sq_add_cos_sq t,abs_nonneg (sin t)]
  have h₁ : 0.08 ≤ |(-0.10) * sin t| := by rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<0.10)];linarith only [hb]
  have b := scale (by decide) h.trig (sample h hs) he (by norm_num) h₁
  norm_num at b ⊢
  exact b

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinMarkov fd141c462c08c24d63ec4ca2c56dff4eb7158bd156d5c9fe9fa84da9597dddee
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n : ℕ} {g d : ℝ → ℝ} {M : ℝ}

theorem chain (hd : ∀ u, HasDerivAt g (d u) u) (t : ℝ) :
    deriv (fun y => g (cos y)) t = d (cos t) * -sin t :=
  ((hd _).comp t (hasDerivAt_cos t)).deriv

theorem interior (hn : 0 < n) (h : Trig n (fun t => g (cos t)))
    (hd : ∀ u, HasDerivAt g (d u) u) (hb : ∀ t, |g (cos t)| ≤ M)
    (u : ℝ) (hu : |u| ≤ 0.8) : |d u| ≤ n*M / 0.6 := by
  let t := arccos u
  have he : cos t = u := cos_arccos
    ((show (-1:ℝ) ≤ -0.8 by norm_num).trans (abs_le.mp hu).1)
    ((abs_le.mp hu).2.trans (by norm_num))
  have hs : 0.6 ≤ |-sin t| := by
    rw [abs_neg]
    have ha := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have e := sin_sq_add_cos_sq t
    rw [he] at e
    nlinarith only [ha,sq_abs u,sq_abs (sin t),e,abs_nonneg (sin t)]
  have hc := chain hd t
  rw [he] at hc
  exact scale hn h hb hc (by norm_num) hs

theorem markov_open (hn : 0 < n) (h : Trig n (fun t => g (cos t)))
    (hd : ∀ u, HasDerivAt g (d u) u) (hb : ∀ t, |g (cos t)| ≤ M)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : |d u| ≤ (n:ℝ)^2*M := by
  let t := arccos u
  have he : cos t = u := cos_arccos hu.1.le hu.2.le
  have hp : sin t ≠ 0 := by
    intro hz
    have e := sin_sq_add_cos_sq t
    rw [hz,he] at e
    linarith only [e,mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)]
  have ho (v : ℝ) : deriv (fun y => g (cos y)) (-v) = -deriv (fun y => g (cos y)) v := by
    rw [chain hd,chain hd,cos_neg,sin_neg]
    ring
  have b := schur hn h.diff ho (first hn h hb) t hp
  rw [chain hd,he,abs_mul,abs_neg,←mul_assoc,←sq] at b
  exact le_of_mul_le_mul_right b (abs_pos.mpr hp)

/-- Schur on the angular derivative followed by closure at both endpoints. -/
theorem markov (hn : 0 < n) (h : Trig n (fun t => g (cos t)))
    (hd : ∀ u, HasDerivAt g (d u) u) (hc : Continuous d)
    (hb : ∀ t, |g (cos t)| ≤ M) (u : ℝ) (hu : |u| ≤ 1) : |d u| ≤ (n:ℝ)^2 * M := by
  have hs : Ioo (-1:ℝ) 1 ⊆ {z : ℝ | |d z| ≤ (n:ℝ)^2*M} :=
    fun v hv => markov_open hn h hd hb v hv
  have hcl := closure_minimal hs (isClosed_le hc.abs continuous_const)
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hcl
  exact hcl (show u ∈ Icc (-1:ℝ) 1 from abs_le.mp hu)

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramStage 5b9a1191f2ab478548af1f31e6260e53c1ce0f94b5c5dc3bf3990b9f9c3b76b5
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {n : ℕ} {r h M c d a b x : ℝ} {f : ℝ → ℝ}

def poly (n : ℕ) (c h : ℝ) (v : ℕ → ℝ) (x : ℝ) :=
  lobatto n v ((x-c)/h)

theorem poly_deriv (n : ℕ) (c h : ℝ) (v : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (poly n c h v) (deriv (lobatto n v) ((x-c)/h)/h) x := by
  have hd := ((lobatto_diff n v).differentiable (by simpa using le_rfl) ((x-c)/h)).hasDerivAt
  have e := hd.comp x (((hasDerivAt_id' x).sub_const c).div_const h)
  unfold poly
  simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using e

theorem poly_smooth (n : ℕ) (c h : ℝ) (v : ℕ → ℝ) :
    Differentiable ℝ (poly n c h v) :=
  fun x => (poly_deriv n c h v x).differentiableAt

theorem trig_lobatto (n : ℕ) (v : ℕ → ℝ) :
    Bernstein.Trig n (fun t => lobatto n v (cos t)) :=
  Bernstein.Cosine.trig ⟨_,lobatto_sum n v⟩

theorem noise {v : ℕ → ℝ} {L E : ℝ}
    (hn : 0<n) (hL : ∀ t ∈ Icc (0:ℝ) π, lebesgue n t ≤ L)
    (hE : 0 ≤ E) (ha : ∀ j, j ≤ n → |v j| ≤ E) (hh : 0<h) (c x : ℝ) :
    (|(x-c)/h| ≤ 0.8 → |deriv (poly n c h v) x| ≤ L*E*n/(0.6*h)) ∧
    (|(x-c)/h| ≤ 1 → |deriv (poly n c h v) x| ≤ L*E*n^2/h) := by
  have hd (u : ℝ) : HasDerivAt (lobatto n v) (deriv (lobatto n v) u) u :=
    ((lobatto_diff n v).differentiable (by simpa using le_rfl) u).hasDerivAt
  have hu (t : ℝ) : |lobatto n v (cos t)| ≤ L*E :=
    lobatto_bound hn hL hE ha (abs_le.mp (abs_cos_le_one t))
  rw [(poly_deriv n c h v x).deriv,abs_div (deriv (lobatto n v) ((x-c)/h)) h,abs_of_pos hh]
  constructor
  · intro hw
    have e := Bernstein.interior hn (trig_lobatto n v) hd hu _ hw
    exact (div_le_div_of_nonneg_right e hh.le).trans_eq (by ring)
  intro hw
  have e := Bernstein.markov hn (trig_lobatto n v) hd
    ((lobatto_diff n v).continuous_deriv le_rfl) hu _ hw
  exact (div_le_div_of_nonneg_right e hh.le).trans_eq (by ring)

def values (f : ℝ → ℝ) (n : ℕ) (c h : ℝ) (j : ℕ) :=
  f (c+h*cos (node n j))

theorem poly_error (hn : 0<n) (hh : 0<h) (f : ℝ → ℝ) (hx : x ∈ Icc (c-h) (c+h)) :
    f x - poly n c h (values f n c h) x =
      phaseError n c h (fun t => f (c+h*cos t)) x := by
  let t := arccos ((x-c)/h)
  have ht : t ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have e : cos t = (x-c)/h := to_phase hh hx
  have a := lobatto_at hn (values f n c h) ht
  rw [e] at a
  rw [poly,a,phaseError,defect,interp,to_phase hh hx,mul_div_cancel₀ _ hh.ne',
    add_sub_cancel]
  rfl

theorem true_derivative (hn : 0<n) (hp : 0 ≤ M) (hr : 1<r) (hh : 0<h)
    (u : Expansion M r (fun t => f (c+h*cos t))) (hx : x ∈ Icc (c-h) (c+h))
    (hd : HasDerivAt f d x) :
    |d - deriv (poly n c h (values f n c h)) x| ≤ diffTail M r n h := by
  apply derivative_from_variation (by linarith only [hh] : c-h < c+h) hx
    (hd.sub ((poly_smooth _ _ _ _ x).hasDerivAt))
  intro y hy
  simp only [Pi.sub_apply,poly_error hn hh f hx,poly_error hn hh f hy]
  have hm (w : ℝ) : arccos ((w-c)/h) ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have e := variation hn (hm y) (hm x) hp hr hh u
  rw [to_phase hh hy,to_phase hh hx,←sub_div,sub_sub_sub_cancel_right,
    abs_div,abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at e
  exact e

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinCut dbccb23dcf862961d75339344bbf2e49d55995efbb0d4f5c68288512a097719e
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n : ℕ} {M r h t u : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

def prefixSum (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range (n+1), a k * mode k t

def rest (n : ℕ) (a : ℕ → ℝ) (l : ℕ) (t : ℝ) :=
  ∑ i ∈ range l, a (n+1+i) * mode (n+1+i) t

theorem rest_limit (n : ℕ) (t : ℝ) {y : ℝ} (hs : HasSum (fun k => a k*mode k t) y) :
    Tendsto (fun l => rest n a l t) atTop (𝓝 (y - prefixSum n a t)) := by
  have hv : Tendsto (fun l => ∑ k ∈ range (n+1+l), a k*mode k t) atTop (𝓝 y) :=
    hs.tendsto_sum_nat.comp
      (tendsto_atTop_mono (f:=fun l : ℕ => l) (g:=fun l => n+1+l)
        (fun l => by change l ≤ n+1+l; omega) tendsto_id)
  have e := hv.sub_const (prefixSum n a t)
  simpa only [sum_range_add,prefixSum,rest,add_sub_cancel_left] using e

theorem prefix_value (n : ℕ) (hp : 0 ≤ M) (hr : 1 < r)
    (ha : ∀ k, |a k| ≤ 2*M*(r⁻¹)^k)
    (hs : HasSum (fun k => a k*mode k t) (f t)) :
    |f t - prefixSum n a t| ≤ valueTail M r n := by
  have rp := one_pos.trans hr
  have g : Summable (fun i : ℕ => (r⁻¹)^(n+1+i)) := by
    simp_rw [pow_add _ (n+1)]
    exact (hasSum_geometric_of_lt_one (inv_nonneg.mpr rp.le)
      (inv_lt_one_of_one_lt₀ hr)).summable.mul_left _
  refine le_of_tendsto' (rest_limit n t hs).abs ?_
  intro l
  have b := g.sum_le_tsum (range l) (fun i _ => by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 4*M by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ((ha _).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)

theorem prefix_variation (n : ℕ) (hp : 0 ≤ M) (hr : 1 < r) (hh : 0 < h)
    (ha : ∀ k, |a k| ≤ 2*M*(r⁻¹)^k)
    (hs : HasSum (fun k => a k*mode k t) (f t))
    (hu : HasSum (fun k => a k*mode k u) (f u)) :
    |(f t - prefixSum n a t) - (f u - prefixSum n a u)| ≤
      diffTail M r n h * (h * |cos t - cos u|) := by
  have rp := one_pos.trans hr
  refine le_of_tendsto' ((rest_limit n t hs).sub (rest_limit n u hu)).abs ?_
  intro l
  change |rest n a l t - rest n a l u| ≤ _
  rw [rest,rest,←sum_sub_distrib,diffTail]
  have hg := (tail_summable hr n h).sum_le_tsum (range l) (fun i _ => by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*M by positivity)) (by positivity)))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,abs_mul]
  have b : |a (n+1+i)| ≤ 4*M*(r⁻¹)^(n+1+i) :=
    (ha _).trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))
  refine (mul_le_mul b (mode_variation (n+1+i) t u) (abs_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  push_cast
  field_simp

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinPanel 431cba23199bf4c6c1e4bfd6026bacfce14f4c611b4c97fb6ecc2b02e782bf19
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n : ℕ} {M r c h x t : ℝ} {a : ℕ → ℝ}

def panel (n : ℕ) (a : ℕ → ℝ) (c h x : ℝ) :=
  ∑ k ∈ range (n+1), a k * cheb k ((x-c)/h)

theorem panel_diff (n : ℕ) (a : ℕ → ℝ) (c h : ℝ) :
    Differentiable ℝ (panel n a c h) := by
  unfold panel
  apply Differentiable.fun_sum
  intro k _
  exact ((cheb_diff k).differentiable (by simpa using le_rfl) |>.comp
    ((differentiable_fun_id.sub_const c).div_const h)).const_mul _

theorem panel_at (n : ℕ) (a : ℕ → ℝ) (c : ℝ) (hh : 0 < h) (t : ℝ) :
    panel n a c h (c + h*cos t) = prefixSum n a t := by
  have e : (c+h*cos t-c)/h = cos t := by field_simp; ring
  simp only [panel,prefixSum,e,cheb_at,mode]

theorem chart (hh : 0 < h) (hx : x ∈ Icc (c-h) (c+h)) :
    ∃ t ∈ Icc (0:ℝ) π, x = c + h*cos t := by
  refine ⟨arccos ((x-c)/h),⟨arccos_nonneg _,arccos_le_pi _⟩,?_⟩
  rw [to_phase hh hx]
  field_simp; ring

theorem panel_deriv (n : ℕ) (a : ℕ → ℝ) {c h x : ℝ} (hh : 0<h)
    (hx : x ∈ Icc (c-h) (c+h)) :
    |deriv (panel n a c h) x| ≤ ∑ k ∈ range (n+1), |a k| * (k:ℝ)^2 / h := by
  refine derivative_from_variation (by linarith only [hh]) hx
    ((panel_diff n a c h x).hasDerivAt) ?_
  intro y hy
  obtain ⟨t,_,rfl⟩ := chart hh hx
  obtain ⟨u,_,rfl⟩ := chart hh hy
  rw [panel_at n a c hh,panel_at n a c hh,prefixSum,prefixSum,←sum_sub_distrib,
    add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos hh,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [←mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mode_variation k u t) (abs_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramOperator 0470bf79624fbd03069d169d22c81eec7c608b4998cad03d16f4d8f4afb22050
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
open Bernstein
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
set_option Elab.async false
variable {n : ℕ} {r h M c d x E L W : ℝ} {f : ℝ → ℝ}

def coeff (n : ℕ) (v : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (n+1), 2*weight n j*weight n k/n * cos (k*node n j) * v j

def weighted (n : ℕ) (h : ℝ) (v : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), |coeff n v k| * (k:ℝ)^2 / h

theorem poly_eq (n : ℕ) (v : ℕ → ℝ) (c h : ℝ) :
    poly n c h v = panel n (coeff n v) c h := by
  funext y
  simp only [poly,lobatto,panel,coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

theorem poly_sub (n : ℕ) (v z : ℕ → ℝ) (c h : ℝ) :
    poly n c h (v-z) = (poly n c h v - poly n c h z) := by
  funext y
  simp only [poly,lobatto,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem analytic_samples (hn : 0<n) (hp : 0 ≤ M) (hr : 1<r) (hh : 0<h)
    (u : Expansion M r (fun t => f (c+h*cos t))) (hx : x ∈ Icc (c-h) (c+h))
    (hd : HasDerivAt f d x) (hL : ∀ t ∈ Icc (0:ℝ) π, lebesgue n t ≤ L)
    (hE : 0 ≤ E) {z : ℕ → ℝ}
    (hv : ∀ j, j ≤ n → |values f n c h j - z j| ≤ E) (hw : weighted n h z ≤ W) :
    (|(x-c)/h| ≤ 0.8 → |d| ≤ W + L*E*n/(0.6*h) + diffTail M r n h) ∧
    |d| ≤ W + L*E*n^2/h + diffTail M r n h := by
  let v := values f n c h
  have hb : |deriv (poly n c h z) x| ≤ W := by
    rw [poly_eq]
    exact (panel_deriv n (coeff n z) hh hx).trans hw
  have hs := true_derivative hn hp hr hh u hx hd
  have b := noise (v:=v-z) hn hL hE hv hh c x
  have eq : deriv (poly n c h v - poly n c h z) x =
      deriv (poly n c h v) x - deriv (poly n c h z) x :=
    ((poly_smooth n c h v x).hasDerivAt.sub (poly_smooth n c h z x).hasDerivAt).deriv
  rw [poly_sub,eq] at b
  have triangle {A B C X Y Z : ℝ} (h₁ : |C| ≤ X) (h₂ : |B-C| ≤ Y)
      (h₃ : |A-B| ≤ Z) : |A| ≤ X+Y+Z := by
    obtain ⟨l,u⟩ := abs_le.mp h₁
    obtain ⟨k,p⟩ := abs_le.mp h₂
    obtain ⟨j,q⟩ := abs_le.mp h₃
    exact abs_le.mpr ⟨by linarith only [l,k,j],by linarith only [u,p,q]⟩
  refine ⟨fun hy => triangle hb (b.1 hy) hs,triangle hb (b.2 ?_) hs⟩
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul,abs_le]
  constructor <;> linarith only [hx.1,hx.2]

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinRound 2ae99c436610f22a404fb73fa0dd3af595b9f363ef59783b9b4a3fccca25be81
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n j k : ℕ} {A B E Y x y z : ℝ} {v p : ℕ → ℝ}

/-- Signed error model for one binary128 operation, including the absolute
    subnormal allowance of the manuscript. -/
def Fl (x y : ℝ) := |y-x| ≤ 1e-34 * |x| + (1/10:ℝ)^4000

theorem Fl.err (h : Fl x y) (hb : |x| ≤ B) : |y-x| ≤ 1e-34*B+1e-40 := by
  have hs : (1/10:ℝ)^4000 ≤ 1e-40 := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/10) (by norm_num)
      (by decide : 40 ≤ 4000)).trans ?_
    norm_num
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) hs)

theorem transport (h : |x-y| ≤ A) (hu : |y| ≤ B) : |x| ≤ A+B := by
  simpa only [sub_add_cancel] using (abs_add_le (x-y) y).trans (add_le_add h hu)

theorem chain (h : |x-y| ≤ A) (hu : |y-z| ≤ B) : |x-z| ≤ A+B := by
  convert (abs_add_le (x-y) (y-z)).trans (add_le_add h hu) using 2
  ring

theorem mul_bound (h : |x| ≤ A) (hu : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul h hu (abs_nonneg _) ((abs_nonneg _).trans h)

theorem abs_perturb (h : |x-y| ≤ A) : abs (|x| - |y|) ≤ A :=
  (abs_abs_sub_abs_le _ _).trans h

/-- A sequential rounded sum, starting from the actual initial state z. -/
def SumTrace (n : ℕ) (z : ℝ) (p : ℕ → ℝ) (y : ℝ) :=
  ∃ s : ℕ → ℝ, s 0 = z ∧ s n = y ∧ ∀ j < n, Fl (s j + p j) (s (j+1))

theorem accumulate (hs : SumTrace n z p y)
    (hv : ∀ j < n, |v j| ≤ A) (he : ∀ j < n, |p j-v j| ≤ E)
    (hz : |z| ≤ Y) (hn : Y + n*(A+B) ≤ x)
    (hb : 1e-34*x + 1e-40 + E ≤ B) (ha : 0 ≤ A)
    (hh : E ≤ B) (hB : 0 ≤ B) :
    |y - (z + ∑ j ∈ range n, v j)| ≤ n*B := by
  obtain ⟨s,hs,rfl,hd⟩ := hs
  have h (i : ℕ) (hi : i ≤ n) :
      |s i| ≤ Y+i*(A+B) ∧ |s i - (z + ∑ j ∈ range i, v j)| ≤ i*B := by
    induction i with
    | zero => simpa [hs] using hz
    | succ i ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have hc : |p i| ≤ A+B := (transport (he i hi) (hv i hi)).trans (by linarith only [hh])
      have hl : (i:ℝ)+1≤n := by exact_mod_cast hi
      have hp : |s i + p i| ≤ x :=
        (abs_add_le _ _).trans ((add_le_add h₁ hc).trans (by
          linarith only [hn,mul_le_mul_of_nonneg_right hl (add_nonneg ha hB)]))
      have h₃ : |s (i+1)-(s i+v i)| ≤ B := by
        apply (chain ((hd i hi).err hp) (y:=s i+p i) (z:=s i+v i)
          (by rw [add_sub_add_left_eq_sub];exact he i hi)).trans hb
      rw [sum_range_succ,Nat.cast_succ]
      constructor
      · exact (transport h₃ ((abs_add_le _ _).trans (add_le_add h₁ (hv i hi)))).trans
          (le_of_eq (by ring))
      have hl' := (abs_add_le _ _).trans (add_le_add h₃ h₂)
      rw [show s (i+1) - (z + ((∑ j ∈ range i, v j) + v i)) =
           (s (i+1) - (s i + v i)) + (s i - (z + ∑ j ∈ range i, v j)) by ring]
      exact hl'.trans (le_of_eq (by ring))
  exact (h n le_rfl).2

def folded (n i : ℕ) := min i (2*n-i)

def Table (n : ℕ) (C : ℕ → ℝ) :=
  ∀ i < 2*n, |C i - cos (node n (folded n i))| ≤ 1e-30

theorem reduced (hn : 0 < n) (k j : ℕ) :
    cos (k * node n j) = cos (node n (folded n (k*j % (2*n)))) := by
  let l := k*j % (2*n)
  let q := k*j / (2*n)
  have e : (k:ℝ)*j = l + 2*(n:ℝ)*q := by
    exact_mod_cast (Nat.mod_add_div (k*j) (2*n)).symm
  have h : (k:ℝ)*node n j = node n l + q*(2*π) := by
    unfold node
    field_simp
    nlinarith
  rw [h,cos_add_nat_mul_two_pi]
  change cos (node n l) = cos (node n (min l (2*n-l) : ℕ))
  rcases le_or_gt l (2*n-l) with hl|hl
  · rw [min_eq_left hl]
  rw [min_eq_right hl.le]
  have hh : l < 2*n := Nat.mod_lt _ (by omega)
  have g : node n (2*n-l:ℕ) = 2*π - node n l := by
    rw [node,Nat.cast_sub hh.le,node]
    push_cast
    field_simp
  rw [g,cos_two_pi_sub]

theorem Table.read {C : ℕ → ℝ} (ht : Table n C) (hn : 0<n) (k j : ℕ) :
    |C (k*j % (2*n)) - cos (k * node n j)| ≤ 1e-30 := by
  rw [reduced hn]
  exact ht _ (Nat.mod_lt _ (by omega))

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end
