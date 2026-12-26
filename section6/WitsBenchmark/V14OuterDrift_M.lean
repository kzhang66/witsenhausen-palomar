/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterSlope

@[expose] public section

/-! ### V14OuterDrift -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

theorem unit_drift {f : ℝ → ℝ} {a b lo hi r : ℝ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) (hf : Differentiable ℝ f)
    (hd : ∀ x ∈ Icc lo hi, |deriv f x| < r) :
    |f b - f a| ≤ r*|b-a| := by
  have forall_le {u v : ℝ} (hu : lo ≤ u) (hv : v ≤ hi) (he : u < v) :
      |f v - f u| ≤ r*|v-u| := by
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f (deriv f) he
      hf.continuous.continuousOn (fun x _ => (hf x).hasDerivAt)
    rw [←(eq_div_iff (sub_pos.mpr he).ne').mp h,abs_mul]
    exact mul_le_mul_of_nonneg_right (hd z ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩).le (abs_nonneg _)
  rcases lt_trichotomy a b with h|h|h
  · exact forall_le ha.1 hb.2 h
  · subst a;simp
  · rw [abs_sub_comm,abs_sub_comm b]
    exact forall_le hb.1 ha.2 h

theorem curve_diff (C : List ℤ) {θ : ℝ → ℝ} {d : ℝ} (hθ : ∀ x, HasDerivAt θ d x) :
    Differentiable ℝ (fun y => curve C (θ y)) :=
  fun y => ((evaluate_derivative 0 C (θ y)).comp y (hθ y)).differentiableAt

theorem drift {f g h : ℝ → ℝ} {a b lo hi : ℝ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (hc : ∀ x ∈ Icc lo hi, |deriv f x| < 1.34)
    (hu : ∀ x ∈ Icc lo hi, |deriv g x-1| < 0.39) (hv : ∀ x ∈ Icc lo hi, |deriv h x-1| < 0.39) :
    |f b-f a| ≤ 1.34*|b-a| ∧ |g b-g a| ≤ 1.39*|b-a| ∧
    |(h b-g b)-(h a-g a)| ≤ 0.78*|b-a| := by
  refine ⟨unit_drift ha hb hf hc,
    unit_drift ha hb hg ?_,unit_drift ha hb (hh.sub hg) ?_⟩
  · intro x hx
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hu x hx)).1,(abs_lt.mp (hu x hx)).2]
  · intro x hx
    rw [deriv_sub (hh x) (hg x),abs_lt]
    constructor <;> linarith [(abs_lt.mp (hu x hx)).1,(abs_lt.mp (hu x hx)).2,
      (abs_lt.mp (hv x hx)).1,(abs_lt.mp (hv x hx)).2]

theorem allowance12 {d x y z : ℝ} (hd : d ≤ 3.356/1024)
    (h : x ≤ 1.34*d ∧ y ≤ 1.39*d ∧ z ≤ 0.78*d) :
    x < 0.0045 ∧ y < 0.0046 ∧ z < 0.0027 := by
  obtain ⟨hx,hy,hz⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

theorem allowance13 {d x y z : ℝ} (hd : d ≤ 0.12/1024)
    (h : x ≤ 1.34*d ∧ y ≤ 1.39*d ∧ z ≤ 0.78*d) :
    x < 0.0002 ∧ y < 0.0002 ∧ z < 0.0002 := by
  obtain ⟨hx,hy,hz⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterSpeed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def acceptable (a : Axis) (N D : ℕ) (b : ℤ) (r : ℕ) (C : List ℤ) : Bool :=
  C.tail.tail.length + 2 ≤ a.depth+1 &&
    100*((c1 C*(N:ℤ)-b*D*scale).natAbs*a.scale+N*charge a 2 C.tail.tail) <
      r*D*a.scale*scale

theorem slope_split (C : List ℤ) (t : ℝ) :
    slope 0 C t = ordinate (c1 C) + slope 2 C.tail.tail t := by
  cases C with
  | nil => simp [c1,slope,ordinate]
  | cons c C => cases C <;> simp [c1,ordinate,slope,aux]

theorem speed_limit {a : Axis} {N D r : ℕ} {b : ℤ} {C : List ℤ} {t : ℝ}
    (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value) (hD : 0 < D)
    (hc : acceptable a N D b r C = true) :
    |deriv (curve C) t * (N/(D:ℝ)) - b| < (r:ℝ)/100 := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hn,hi⟩ := hc
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hp : 0 < (a.scale:ℝ) := by unfold Axis.scale;positivity
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hb := slope_bound hd ha ht hn
  have he : deriv (curve C) t = slope 0 C t := (evaluate_derivative 0 C t).deriv
  rw [he,slope_split,add_mul,add_sub_right_comm]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (N/(D:ℝ)) from by positivity)]
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))
  have ht' := (Nat.cast_lt (α:=ℝ)).mpr hi
  rw [ordinate,show (c1 C:ℝ)/(scale:ℝ)*(N/(D:ℝ)) - b =
      ((c1 C:ℝ)*N-b*D*(scale:ℝ))/((D:ℝ)*scale) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
    abs_div,abs_of_pos (mul_pos hD' hs),Nat.cast_mul]
  push_cast at ht'
  rw [Nat.cast_natAbs,Int.cast_abs] at ht'
  push_cast at ht'
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ)<100*D*a.scale*scale by positivity)).mp
  convert ht' using 1 <;> field_simp [hs.ne',hp.ne',hD'.ne'] <;> ring

theorem physical_speed {θ : ℝ → ℝ} {t d b ε : ℝ} {C : List ℤ} (hd : HasDerivAt θ d t)
    (he : |deriv (curve C) (θ t) * d - b| < ε) :
    |deriv (fun x => curve C (θ x)) t - b| < ε := by
  have hf : DifferentiableAt ℝ (curve C) (θ t) := (evaluate_derivative 0 C (θ t)).differentiableAt
  exact ((hf.hasDerivAt.comp t hd).deriv.symm ▸ he :
    |deriv (curve C ∘ θ) t - b| < ε)

end Wits.Gaussian.V14.Outer
end
end
