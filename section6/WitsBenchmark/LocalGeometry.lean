/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.TraceRisk

@[expose] public section

/- Local comparisons from S1, S3, S4, S5. Hypotheses containing interval
   outputs are separate from the inequalities proved from the channel. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.Local
open Packet
set_option maxHeartbeats 1050000

theorem binary_overlap {h : ℝ → ℝ} {c p q : ℝ} (hc : Continuous h) (hb : 0 ≤ c)
    (hg : ∀ y, |h y| ≤ 2*|y|+c) (hp : 0 < p) (hq : 0 ≤ q) (u v : ℝ) :
    (v-u)^2 * (∫ y, harm (p*φ u y) (q*φ v y)) ≤ p*R h u+q*R h v := by
  have hi := translated_int u hc.measurable (R_integrable hc hb hg u)
  have hj := translated_int v hc.measurable (R_integrable hc hb hg v)
  rw [translated u hc.measurable,translated v hc.measurable,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  rw [← integral_add (hi.const_mul p) (hj.const_mul q)]
  have h1 (y) := mul_pos hp (phi_pos u y)
  have h2 (y) := mul_nonneg hq (phi_pos v y).le
  refine integral_mono_of_nonneg (.of_forall (fun y => mul_nonneg (sq_nonneg _)
    (div_nonneg (mul_nonneg (h1 y).le (h2 y)) (add_nonneg (h1 y).le (h2 y)))))
    ((hi.const_mul _).add (hj.const_mul _)) ?_
  filter_upwards with y
  have he := square _ _ u v (h y) (h1 y) (h2 y)
  have hn := mul_nonneg (add_nonneg (h1 y).le (h2 y))
    (sq_nonneg (h y-mean (p*φ u y) (q*φ v y) u v))
  unfold φ at *
  linarith

theorem g_separation {R₁ R₂ L : ℝ} (h₁ : R₁ < 0.16) (h₂ : R₂ < 0.16)
    (h : L ≤ R₁+R₂) : L < 0.32 := by linarith

theorem low_curvature {r r₂ : ℝ} (h : 0.35 < r+0.765*r₂/2)
    (hl : r < 0.35) : 0 < r₂ := by linarith

theorem square_discount {A B : ℝ} (h : 0 < A) (x : ℝ) :
    -(B^2/A) ≤ A*x^2-2*B*x := by
  rw [neg_le,le_div_iff₀ h]
  linarith [sq_nonneg (A*x-B)]

def poly (W s : ℝ) := W*(1+0.003*s^2)+0.038425*s^2-0.000004*s^4
theorem tilted_row {W d s q c R : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hs' : s ≤ 3.45)
    (hr : d^2*c ≤ R-(1+q*d^2)*W)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 3.45/d →
      0.08*t-0.04-(0.04-0.038425-0.003*W)*t^2-0.000004*d^2*t^4 ≤ c+q*W) :
    poly W s ≤ R + 0.04*(s-d)^2 := by
  have hi := hm (s/d) (div_nonneg hs hd.le) (div_le_div_of_nonneg_right hs' hd.le)
  have hg := mul_le_mul_of_nonneg_left hi (sq_nonneg d)
  have he : d^2*(0.08*(s/d)-0.04-(0.04-0.038425-0.003*W)*(s/d)^2-
      0.000004*d^2*(s/d)^4) = poly W s-W-0.04*(s-d)^2 := by
    unfold poly
    field_simp
    ring
  rw [he] at hg
  linarith

theorem endpoint_row {W : ℝ} (hw : 0 ≤ W) :
    0.45 < poly W 3.45 ∧ (0.45:ℝ)-0.04*(2.729-0.972)^2 < 0.341 ∧
    (0.341:ℝ) < 0.35*(0.96/0.972)^2 := by
  unfold poly
  exact ⟨by linarith,by norm_num,by norm_num⟩

theorem gap_sizes {a b : ℝ} (ha : 4 < a) (hb : a ≤ 11.222)
    (hd : b-a < 8.30) (hc : (a ≤ 5.20 → 6.134 < b-a) ∧
      (5.20 < a → a ≤ 6.52 → 5.8 < b-a) ∧ (6.52 < a → a ≤ 8 → 5.6 < b-a) ∧
      (8 < a → 4.6 < b-a)) :
    10.134 < b ∧ b < 19.70 ∧ 4.60 < b-a := by
  obtain ⟨h1,h2,h3,h4⟩ := hc
  by_cases h : a ≤ 5.20
  · exact ⟨by linarith [h1 h],by linarith,by linarith [h1 h]⟩
  by_cases hs : a ≤ 6.52
  · have := h2 (by linarith) hs
    exact ⟨by linarith,by linarith,by linarith⟩
  by_cases ht : a ≤ 8
  · have := h3 (by linarith) ht
    exact ⟨by linarith,by linarith,by linarith⟩
  have := h4 (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem short_ode (ω : ℝ) (hω : 1.616 < ω) :
    (0.08:ℝ)*4.2*0.5 < 0.19 ∧ 0.08*3.7/ω < 0.19 ∧
      0.132*0.21+0.08*(4.2-0.971)/ω < 0.19 := by
  have hp : 0 < ω := by linarith
  refine ⟨by norm_num,(div_lt_iff₀ hp).mpr (by linarith),?_⟩
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hp]
  linarith

theorem two_centers {R : ℝ → ℝ} {x d g : ℝ}
    (h₀ : R 0 ≤ 0.16) (h₁ : R g ≤ 0.16) (hd : 0 ≤ d) (hd' : d ≤ g)
    (h : Opt 0.04 R x d) : R d ≤ 0.16+0.04*d*(g-d) := by
  have hl := h 0
  have hr := h g
  unfold row at *
  rcases le_total x (g/2) with ht|ht
  · linarith [mul_le_mul_of_nonneg_left ht hd]
  · linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd')]

theorem central_exclusion {R : ℝ → ℝ} {x d g : ℝ} (h₀ : R 0 ≤ 0.16)
    (h₁ : R g ≤ 0.16) (hd : 0 ≤ d) (hd' : d ≤ g) (hg : g ≤ 7.222)
    (h : Opt 0.04 R x d) (hmid : 3.2 < d → 3.2 < g-d → 0.82 < R d) :
    d ≤ 3.2 ∨ g-d ≤ 3.2 := by
  by_contra! hn
  linarith [two_centers h₀ h₁ hd hd' h,hmid hn.1 hn.2,
    sq_nonneg (d-g/2),mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 7.222+g by linarith)]

theorem displacement {s d r : ℝ} (hs : s ≤ 4.15) (hd : d ≤ 0.72)
    (h : r = 0.08*(s-d)) (hh : 0.52 ≤ d → d ≤ 0.72 → 0.08*(4.15-d)+0.003 < r) :
    d < 0.52 := by
  by_contra! ht
  linarith [hh ht hd]

theorem curvature_to_slope {w t r : ℝ} (hw : 0 < w) (hr : w < r)
    (ht : (0.04+r)*t = 0.04) : 0 < t ∧ t < 0.04/(0.04+w) := by
  have hp : 0 < 0.04+r := by linarith
  have hu : 0 < t := pos_of_mul_pos_right (by linarith : 0 < (0.04+r)*t) hp.le
  exact ⟨hu,(lt_div_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem center_bounds {r s : ℝ} (hr : 0.9294 < r) (he : (0.04+r)*s = 0.04) :
    0 < s ∧ s < 0.042 ∧ (0.16:ℝ)+0.04*2.7^2 < 0.04*0.958*(6.193-2.7)^2 ∧
      5.843 ≤ (6.193:ℝ)-2*0.175 := by
  obtain ⟨hp,hu⟩ := curvature_to_slope (by norm_num) hr he
  exact ⟨hp,hu.trans (by norm_num),by norm_num,by norm_num⟩

theorem trace_bounds {c α β D w : ℝ} (hd : 0 < D) (hw : w < α*(D+w))
    (he : (c = 0.39438 ∧ α = 0.093 ∧ β = 0.103) ∨
          (c = 0.50850 ∧ α = 0.074 ∧ β = 0.080) ∨
          (c = 0.42089 ∧ α = 0.087 ∧ β = 0.096)) :
    0.04/(0.04+c) < α ∧ w/D < β := by
  rw [div_lt_iff₀ hd]
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> exact ⟨by norm_num,by linarith⟩

theorem stationary_test {ρ x e m k r r' : ℝ} (_hm : 0 ≤ m) (hm' : m ≤ 1) (he : 0 < e)
    (hk : k = (1-m)/e) (hr : r ≤ ρ+0.04*e*(2*x-e)) (ht : r' = 0.08*(x-e)) :
    m*r'+k*r ≤ 0.08*(x-e*(m+(1-m)/2))+k*ρ := by
  have hp : 0 ≤ k := by rw [hk]; exact div_nonneg (by linarith) he.le
  have hh := (eq_div_iff he.ne').mp hk
  have h1 : k*e*x = (1-m)*x := by rw [hh]
  have h2 : k*e*e = (1-m)*e := by rw [hh]
  rw [ht]
  linarith [mul_le_mul_of_nonneg_left hr hp]

theorem eventual_slopes {t r : ℝ} (hl : 0.92068 < r) (hu : r < 1.855)
    (he : (0.04+r)*t = 0.04) :
    0.021 < t ∧ t < 0.04164 ∧ t*11.85 < 0.498 ∧ (0.042:ℝ)^2*5.75 < 0.0102 := by
  obtain ⟨hp,h⟩ := curvature_to_slope (by norm_num) hl he
  have ht := h.trans (by norm_num : (0.04:ℝ)/(0.04+0.92068) < 0.04164)
  exact ⟨by nlinarith,ht,by linarith,by norm_num⟩

theorem single_packet {w t v : ℝ} (hw : 0 < w) (hw' : w ≤ 0.52)
    (_ht : 0 ≤ t) (ht' : t ≤ 2*w) (_hv : 0 ≤ v) (hv' : v ≤ t*(2*w-t)) :
    1-2*w^2 ≤ 1-2*v+2*v^2-t^2*v := by
  let u := t*(2*w-t)
  have he : u ≤ w^2 := by unfold u; nlinarith [sq_nonneg (w-t)]
  have hu : v ≤ u := hv'
  have hf : 0 ≤ 2-2*(v+u)+t^2 := by nlinarith [sq_nonneg t]
  have hc : 0 ≤ 2*(t-w)^2+t^2*(2*w-t)*(4*w-3*t) := by
    by_cases hs : 0 ≤ 4*w-3*t
    · have ha := sub_nonneg.mpr ht'
      positivity
    have h₁ : t^2 ≤ 16*(t-w)^2 := by nlinarith [mul_nonneg _ht (show 0 ≤ 3*t-4*w by linarith)]
    have h₂ : (2*w-t)*(3*t-4*w) ≤ w^2/3 := by nlinarith [sq_nonneg (3*t-5*w)]
    have h₃ : (2*w-t)*(3*t-4*w) ≤ 1/8 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)]
  have hm := mul_nonneg (sub_nonneg.mpr hu) hf
  unfold u at hm
  linarith
end Wits.Gaussian.Local
