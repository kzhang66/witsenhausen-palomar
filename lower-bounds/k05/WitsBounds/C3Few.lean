module
public import WitsBounds.C3LinkAssemble
@[expose] public section
/- Kaiqing Zhang, AI-assisted. The contact average from one phase, or from
   the two phases 0 and 1/2. -/
namespace ContactsV3.Link
open Four MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem segment_len {c : ℝ} (hc : 0 < c) {b h L : ℝ} (hL : 0 < L)
    {R : ℝ → ℝ} (hr : Regular R) {d A B : ℝ}
    (ha : lower c b h R d A) (hb : lower c b h R (d+L) B) :
    L*((A+B)/2-c*h^2*L^2/6) ≤ ∫ δ in d..d+L, phase c b h δ R := by
  let f := fun δ => phase c b h δ R
  have hn : L ≠ 0 := hL.ne'
  have hi : IntervalIntegrable (fun v => f (d+L*v)) volume 0 1 := by
    have ht := ((phase_int hc hr b h d (d+L)).comp_add_left d).comp_mul_left (c := L)
    rw [sub_self,add_sub_cancel_left,zero_div,div_self hn] at ht
    exact ht
  let T := c*h^2*(d+L-d)^2
  have he (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      (1-v)*A+v*B-T*v*(1-v) ≤ f (d+L*v) := by
    rw [show d+L*v=(1-v)*d+v*(d+L) by ring]
    exact chord hc hr ha hb hv.1 hv.2
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi he
  rw [chord_integral,intervalIntegral.integral_comp_add_mul f hn,
    mul_zero,mul_one,add_zero,smul_eq_mul] at hm
  have := mul_le_mul_of_nonneg_left hm hL.le
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul] at this
  apply le_trans _ this
  unfold T
  exact le_of_eq (by ring)

theorem one_knot {c : ℝ} (hc : 0 < c) {b h : ℝ} (hh : 0 < h)
    {R : ℝ → ℝ} (hr : Regular R) {A : ℝ} (ha : lower c b h R 0 A) :
    A-c*h^2/6 ≤ average c b h R := by
  have h1 := segment_len hc one_pos hr ha (lower_periodic ha)
  rw [average_eq hc hh hr]
  rw [zero_add] at h1
  linarith only [h1]

theorem two_knots {c : ℝ} (hc : 0 < c) {b h : ℝ} (hh : 0 < h)
    {R : ℝ → ℝ} (hr : Regular R) {A B : ℝ}
    (ha : lower c b h R 0 A) (hb : lower c b h R (1/2) B) :
    (A+B)/2-c*h^2/24 ≤ average c b h R := by
  have h1 := segment_len hc (L:=1/2) (by norm_num) hr ha (by simpa only [zero_add] using hb)
  have h2 := segment_len hc (L:=1/2) (by norm_num) hr hb
    (by simpa only [show (1/2:ℝ)+1/2=0+1 by norm_num] using lower_periodic ha)
  have m := add_le_add h1 h2
  rw [zero_add,show (1/2:ℝ)+1/2=1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (phase_int hc hr b h _ _) (phase_int hc hr b h _ _)] at m
  rw [average_eq hc hh hr]
  linarith only [m]

theorem rows_one {N d : ℕ} {D c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {p₀ : ℤ → ℝ} (hf₀ : ∀ j, p₀ (-j)=p₀ j)
    {A₀ B₀ W₀ W₁ : ℝ}
    (h₀ : Knot N d c h 0 w q p₀ R (A₀-W₀*PhaseLift.err h) (B₀-W₁*PhaseLift.err h)) :
    PhaseLift.m0 D*(A₀-W₀*PhaseLift.err h) +
      PhaseLift.m1 D*(B₀-W₁*PhaseLift.err h)-c*h^2/6 ≤ average c b h R := by
  have l₀ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₀) h₀ h₀
  exact le_trans (le_of_eq (by ring)) (one_knot hc hh hr l₀)

theorem rows_two {N d : ℕ} {D c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {p₀ p₂ : ℤ → ℝ} (hf₀ : ∀ j, p₀ (-j)=p₀ j) (hf₂ : ∀ j, p₂ (-j-1)=p₂ j)
    {A₀ A₂ B₀ B₂ W₀ W₁ : ℝ}
    (h₀ : Knot N d c h 0 w q p₀ R (A₀-W₀*PhaseLift.err h) (B₀-W₁*PhaseLift.err h))
    (h₂ : Knot N d c h (1/2) w q p₂ R (A₂-W₀*PhaseLift.err h) (B₂-W₁*PhaseLift.err h)) :
    PhaseLift.m0 D*((A₀+A₂)/2-W₀*PhaseLift.err h) +
      PhaseLift.m1 D*((B₀+B₂)/2-W₁*PhaseLift.err h)-c*h^2/24 ≤ average c b h R := by
  have l₀ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₀) h₀ h₀
  have l₂ := paired_lower hc hb hh hd hD hu he hr hw (k:=1) (by norm_num) hf₂ h₂ h₂
  exact le_trans (le_of_eq (by ring)) (two_knots hc hh hr l₀ l₂)
end
end ContactsV3.Link
#print axioms ContactsV3.Link.rows_one
#print axioms ContactsV3.Link.rows_two
