/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

/-! ### V14GeoExpTail -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

theorem expMoment (hl : 0 < l) (n : ℕ) :
    (∫ s in Ioi (0:ℝ), s^n*exp (-(l*s))) = n.factorial/l^(n+1) := by
  have ht := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ)<((n:ℝ)+1) by positivity) hl
  simp only [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,Real.rpow_natCast] at ht
  rw [ht,show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,div_pow]
  ring

theorem expMomentInt (hl : 0 < l) (n : ℕ) :
    IntegrableOn (fun s => s^n*exp (-(l*s))) (Ioi (0:ℝ)) := by
  by_contra hh
  have he := expMoment hl n
  rw [integral_undef hh] at he
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (by positivity : 0 < (n.factorial:ℝ)/l^(n+1)).ne he

def tailCost (l s : ℝ) := (60+2*s)^2*exp (-(l*s))

theorem exp_tail (hl : 0 < l) :
    IntegrableOn (tailCost l) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), tailCost l s) = 3600/l+240/l^2+8/l^3 := by
  let F := fun (k : ℕ) (s : ℝ) => s^k*exp (-(l*s))
  have h0 : IntegrableOn (F 0) (Ioi 0) := expMomentInt hl 0
  have h1 : IntegrableOn (F 1) (Ioi 0) := expMomentInt hl 1
  have h2 : IntegrableOn (F 2) (Ioi 0) := expMomentInt hl 2
  have ht : IntegrableOn (fun s => 3600*F 0 s+240*F 1 s) (Ioi 0) :=
    (h0.const_mul _).add (h1.const_mul _)
  have he : tailCost l = fun s => (3600*F 0 s+240*F 1 s)+4*F 2 s := by
    funext s
    unfold tailCost F
    ring
  rw [he]
  refine ⟨ht.add (h2.const_mul _),?_⟩
  rw [integral_add ht (h2.const_mul _),integral_add (h0.const_mul _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold F
  rw [expMoment hl,expMoment hl,expMoment hl]
  norm_num [Nat.factorial]
  ring

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoInterpolation -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {K A : ℝ}

theorem concave_value (ht : ∀ x, Opt K f x (T x)) :
    ConcaveOn ℝ univ (fun x => row K f x (T x) - K*x^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ t u ht' hu hsum
  simp only [smul_eq_mul]
  have hl := mul_le_mul_of_nonneg_left (ht x (T (t*x+u*y))) ht'
  have hr := mul_le_mul_of_nonneg_left (ht y (T (t*x+u*y))) hu
  unfold row at *
  have he : t = 1-u := by linarith
  rw [he] at hl hr ⊢
  linarith only [hl,hr]

theorem interpolation (hc : ConcaveOn ℝ univ (fun x => f x - K*x^2))
    (ht : t ∈ Icc (0:ℝ) 1) (hK : K ∈ Icc (0:ℝ) 0.04)
    (hx : y-x ∈ Icc (0:ℝ) 0.1) (hl : A ≤ f x) (hr : B ≤ f y) :
    (1-t)*A+t*B - 0.0001 ≤ f ((1-t)*x+t*y) := by
  have hu := sub_nonneg.mpr ht.2
  have hj := hc.2 (mem_univ x) (mem_univ y) hu ht.1 (by ring)
  simp only [smul_eq_mul] at hj
  have h1 : (1-t)*t ≤ 1/4 := by linarith only [sq_nonneg (t-1/2)]
  have h2 := pow_le_pow_left₀ hx.1 hx.2 2
  have he := mul_le_mul (mul_le_mul hK.2 h1 (mul_nonneg hu ht.1) (by norm_num))
    h2 (sq_nonneg _) (by norm_num)
  linarith only [hj,he,mul_le_mul_of_nonneg_left hl hu,mul_le_mul_of_nonneg_left hr ht.1]

theorem row_interpolation (ht : t ∈ Icc (0:ℝ) 1) (hx : y-x ∈ Icc (0:ℝ) 0.1)
    (hl : ∀ v, A ≤ row 0.04 f x v) (hr : ∀ v, B ≤ row 0.04 f y v) (v : ℝ) :
    (1-t)*A+t*B - 0.0001 ≤ row 0.04 f ((1-t)*x+t*y) v := by
  refine interpolation (K:=0.04) (f:=fun z => row 0.04 f z v) ?_ ht ⟨by norm_num,le_rfl⟩
    hx (hl v) (hr v)
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c d _ _ hsum
  rw [show c=1-d by linarith]
  simp only [row,smul_eq_mul]
  exact le_of_eq (by ring)

theorem clamp (K : ℝ) (hk : 0 ≤ K) (c : ℝ) :
    ConcaveOn ℝ univ (fun x => K*(max (c-x) 0)^2 - K*x^2) := by
  have hu (x z : ℝ) : K*(max (c-x) 0)^2 ≤ K*(max c z-x)^2 := by
    rw [← sq_abs (max c z-x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((sub_le_sub_right (le_max_left _ _) _).trans (le_abs_self _)) (abs_nonneg _)) _) hk
  refine ⟨convex_univ,?_⟩
  intro x _ y _ t u ht' hq hsum
  simp only [smul_eq_mul]
  have hl := mul_le_mul_of_nonneg_left (hu x (t*x+u*y)) ht'
  have hr := mul_le_mul_of_nonneg_left (hu y (t*x+u*y)) hq
  have hi : max (c-(t*x+u*y)) 0 = max c (t*x+u*y)-(t*x+u*y) := by
    rcases le_total c (t*x+u*y) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h,sub_self]
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h]
  rw [hi,show t=1-u by linarith]
  rw [show t=1-u by linarith] at hl hr
  linarith only [hl,hr]

theorem far_interpolation (ht : t ∈ Icc (0:ℝ) 1) (hx : y-x ∈ Icc (0:ℝ) 0.1)
    (hl : A ≤ 0.036*(max (8.30-q-x) 0)^2) (hr : B ≤ 0.036*(max (8.30-q-y) 0)^2) :
    (1-t)*A+t*B - 0.0001 ≤ 0.036*(max (8.30-q-((1-t)*x+t*y)) 0)^2 :=
  interpolation (f:=fun z => 0.036*(max (8.30-q-z) 0)^2)
    (clamp _ (by norm_num) _) ht (by norm_num) hx hl hr

theorem cone_interpolation (ht : t ∈ Icc (0:ℝ) 1) (hx : y-x ∈ Icc (0:ℝ) 0.1)
    (hl : A ≤ (max (a-0.2*x) 0)^2) (hr : B ≤ (max (a-0.2*y) 0)^2) :
    (1-t)*A+t*B - 0.0001 ≤ (max (a-0.2*((1-t)*x+t*y)) 0)^2 := by
  have he (z : ℝ) : (max (a-0.2*z) 0)^2 = 0.04*(max (5*a-z) 0)^2 := by
    rcases le_total z (5*a) with h|h
    · rw [max_eq_left (by linarith : 0 ≤ a-0.2*z),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_right (by linarith : a-0.2*z ≤ 0),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [he] at hl hr ⊢
  exact interpolation (f:=fun z => 0.04*(max (5*a-z) 0)^2)
    (clamp _ (by norm_num) _) ht (by norm_num) hx hl hr

end Wits.Gaussian.V14.Geo
end
end
