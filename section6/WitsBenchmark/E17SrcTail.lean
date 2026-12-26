/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SrcCell

@[expose] public section

/-! E.17, light route: the survival function and the density of the source on the grid `k/2000`, in one
common scale, read from the proved table of `E17SrcRun` (grid `1/400`, `|x| ≤ 46.4025`). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {a b x y : ℝ} {m k n r : ℤ}

/-! ### The tail in the scale of `om` -/
/-- `∫ om` over the half line above `x`. -/
def tl (x : ℝ) : ℝ := Geo.tail classical x/dens classical 0

theorem tl_pos (x : ℝ) : 0 < tl x := div_pos (Geo.tpos _ _) dens_zero_pos
theorem tl_sub (h : a < b) : tl a-tl b = In a b := by
  unfold tl
  rw [←sub_div,mass_tail h,mul_div_cancel_left₀ _ dens_zero_pos.ne']
theorem tl_anti (h : a ≤ b) : tl b ≤ tl a := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  linarith only [tl_sub h,in_pos h]
theorem tl_neg (x : ℝ) : tl (-x) = 2*tl 0-tl x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have h₁ := tl_sub h
    have h₂ := tl_sub (neg_pos.mpr h)
    have h₃ := in_neg x 0
    rw [neg_zero] at h₃
    linarith only [h₁,h₂,h₃]
  · rw [neg_zero];ring
  have h₁ := tl_sub h
  have h₂ := tl_sub (neg_lt_zero.mpr h)
  have h₃ := in_neg 0 x
  rw [neg_zero] at h₃
  linarith only [h₁,h₂,h₃]

theorem tl_diff (x : ℝ) : HasDerivAt tl (-om x) x := by
  have h := (Geo.tail_diff (p:=classical) rfl x).div_const (dens classical 0)
  refine h.congr_deriv ?_
  rw [dens_om x,neg_div,mul_div_cancel_left₀ _ dens_zero_pos.ne']
theorem tl_small (h : 25 ≤ x) : tl x ≤ om x := by
  have h₁ := Geo.strict_revenue (p:=classical) rfl x
  have h₂ := Geo.tpos classical x
  unfold tl
  rw [div_le_iff₀ dens_zero_pos,mul_comm,←dens_om]
  have h₃ : 25*Geo.tail classical x ≤ x*Geo.tail classical x := mul_le_mul_of_nonneg_right h h₂.le
  linarith only [h₁,h₃]
theorem om_zero_lim : Tendsto om atTop (𝓝 0) := by
  have h := (Geo.dens_decay (p:=classical) rfl).div_const (dens classical 0)
  rw [zero_div] at h
  refine h.congr fun x => ?_
  rw [dens_om x,mul_div_cancel_left₀ _ dens_zero_pos.ne']

/-- Rational bounds of the tail (third and fourth continued fraction). -/
theorem tl_upper (hx : 25 ≤ x) : tl x ≤ om x*(25*(x^2+50)/(x^3+75*x)) := by
  let G : ℝ → ℝ := fun x => tl x-om x*(25*(x^2+50)/(x^3+75*x))
  have hd (y : ℝ) (hy : 25 ≤ y) : HasDerivAt G (om y*(93750/(y^3+75*y)^2)) y := by
    have p₀ : 0 < y := by linarith only [hy]
    have p₁ : 0 < y^3+75*y := by positivity
    have h₁ : HasDerivAt (fun x : ℝ => 25*(x^2+50)) (50*y) y := by
      refine (((hasDerivAt_pow 2 y).add_const 50).const_mul 25).congr_deriv ?_
      norm_num;ring
    have h₂ : HasDerivAt (fun x : ℝ => x^3+75*x) (3*y^2+75) y := by
      refine ((hasDerivAt_pow 3 y).add ((hasDerivAt_id' y).const_mul 75)).congr_deriv ?_
      norm_num
    refine ((tl_diff y).sub ((om_diff y).mul (h₁.div h₂ p₁.ne'))).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : MonotoneOn G (Ici 25) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 25)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := om_pos y
    positivity
  have h : G x ≤ 0 := by
    refine ge_of_tendsto om_zero_lim ?_
    filter_upwards [eventually_ge_atTop x] with b hb
    refine (hm hx (hx.trans hb) hb).trans ((sub_le_self _ ?_).trans (tl_small (hx.trans hb)))
    have p₀ : 0 < b := by linarith only [hx,hb]
    have := om_pos b
    positivity
  have h' : tl x-om x*(25*(x^2+50)/(x^3+75*x)) ≤ 0 := h
  linarith only [h']

theorem tl_lower (hx : 25 ≤ x) : om x*(25*(x^3+125*x)/(x^4+150*x^2+1875)) ≤ tl x := by
  let G : ℝ → ℝ := fun x => om x*(25*(x^3+125*x)/(x^4+150*x^2+1875))-tl x
  have hd (y : ℝ) (hy : 25 ≤ y) : HasDerivAt G (om y*(9375000/(y^4+150*y^2+1875)^2)) y := by
    have p₀ : 0 < y := by linarith only [hy]
    have p₁ : 0 < y^4+150*y^2+1875 := by positivity
    have h₁ : HasDerivAt (fun x : ℝ => 25*(x^3+125*x)) (25*(3*y^2+125)) y := by
      refine (((hasDerivAt_pow 3 y).add ((hasDerivAt_id' y).const_mul 125)).const_mul 25).congr_deriv ?_
      norm_num
    have h₂ : HasDerivAt (fun x : ℝ => x^4+150*x^2+1875) (4*y^3+300*y) y := by
      refine (((hasDerivAt_pow 4 y).add ((hasDerivAt_pow 2 y).const_mul 150)).add_const 1875).congr_deriv ?_
      norm_num;ring
    refine (((om_diff y).mul (h₁.div h₂ p₁.ne')).sub (tl_diff y)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : MonotoneOn G (Ici 25) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 25)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := om_pos y
    positivity
  have h : G x ≤ 0 := by
    refine ge_of_tendsto om_zero_lim ?_
    filter_upwards [eventually_ge_atTop x] with b hb
    refine (hm hx (hx.trans hb) hb).trans ((sub_le_self _ (tl_pos b).le).trans ?_)
    have p₀ : 0 < b := by linarith only [hx,hb]
    refine mul_le_of_le_one_right (om_pos b).le ?_
    rw [div_le_one (by positivity)]
    have h₁ : 25*b^3 ≤ b*b^3 := mul_le_mul_of_nonneg_right (hx.trans hb) (by positivity)
    have h₂ : 25*b ≤ b*b := mul_le_mul_of_nonneg_right (hx.trans hb) p₀.le
    have h₃ : 0 ≤ b^2 := sq_nonneg b
    have e₁ : b*b^3 = b^4 := by ring
    have e₂ : b*b = b^2 := by ring
    linarith only [h₁,h₂,h₃,e₁,e₂]
  have h' : om x*(25*(x^3+125*x)/(x^4+150*x^2+1875))-tl x ≤ 0 := h
  linarith only [h']

/-! ### The end of the table -/
def jEnd : ℤ := 8134473822189166639563769104686872
def eLow : ℤ := 137216400802480
def eHigh : ℤ := 137217579779830
theorem jEnd_eq : Jz jt 18561 = jEnd := by decide +kernel
theorem wEnd_eq : Wz wt 18561 = 257579554195488 := by decide +kernel

theorem end_ok : (eLow:ℝ) ≤ 2^110*tl (gz 18561) ∧ 2^110*tl (gz 18561) ≤ eHigh := by
  obtain ⟨h₁,h₂⟩ := wz_ok table_ok (k:=18561) (by norm_num)
  have ho := om_pos (gz 18561)
  obtain ⟨_,h₃⟩ := weight_near (by positivity) h₁ h₂
  rw [wEnd_eq,abs_le] at h₃
  have g₀ : gz 18561 = 18561/400 := by norm_num [gz]
  have u := tl_upper (x:=gz 18561) (by rw [g₀];norm_num)
  have l := tl_lower (x:=gz 18561) (by rw [g₀];norm_num)
  generalize om (gz 18561) = o at *
  generalize tl (gz 18561) = t at *
  rw [g₀] at u l
  clear h₁ h₂
  unfold eLow eHigh
  push_cast at h₃ ⊢
  norm_num at u l h₃ ⊢
  constructor
  · linarith only [l,h₃.1,h₃.2]
  linarith only [u,h₃.1,h₃.2]

/-! ### Between the grid points -/
theorem exp_quad (h : 0 ≤ y) : Real.exp (-y) ≤ 1-y+y^2/2 := by
  have h₁ := Real.quadratic_le_exp_of_nonneg h
  have h₂ : 0 < 1+y+y^2/2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h₂ h₁).trans ?_
  rw [inv_le_iff_one_le_mul₀ h₂]
  have : (1-y+y^2/2)*(1+y+y^2/2) = 1+y^4/4 := by ring
  rw [this]
  linarith only [show 0 ≤ y^4/4 by positivity]
theorem exp_cube (h₀ : 0 ≤ y) (h₁ : y ≤ 0.004641) : 1-y+y^2/2-y^3/6-1/2^45 ≤ Real.exp (-y) := by
  have h := (abs_le.mp (exp_five h₀ h₁)).1
  linarith only [h,show 0 ≤ y^4/24 by positivity]

theorem om_between (n r : ℤ) :
    om (((5*n+r:ℤ):ℝ)/2000) = om (gz n)*Real.exp (-(((r*(10*n+r):ℤ):ℝ)/200000000)) := by
  unfold om gz
  rw [←Real.exp_add]
  congr 1
  push_cast
  ring

def fUpG (Y w : ℤ) : ℤ := cup (w*(80000000000000000-400000000*Y+Y^2)) 80000000000000000+w/67108864+1
def fDnG (Y w : ℤ) : ℤ :=
  w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3)/48000000000000000000000000-w/67108864-1

theorem between_ok {Y w : ℤ} {o y' : ℝ} (e : y' = (Y:ℝ)/200000000) (hY : 0 ≤ Y) (hY' : Y ≤ 928000) (ho : 0 < o)
    (h₁ : (1-1/2^28)*(2^110*o) ≤ w) (h₂ : (w:ℝ) ≤ (1+1/2^28)*(2^110*o)) :
    (fDnG Y w:ℝ) ≤ 2^110*(o*Real.exp (-y')) ∧ 2^110*(o*Real.exp (-y')) ≤ fUpG Y w := by
  obtain ⟨h₃,h₄⟩ := weight_near (by positivity) h₁ h₂
  rw [abs_le] at h₄
  have w₀ : (0:ℝ) ≤ w := by exact_mod_cast h₃
  have y₀ : 0 ≤ y' := by
    have : (0:ℝ) ≤ Y := by exact_mod_cast hY
    rw [e];positivity
  have y₁ : y' ≤ 0.00464 := by
    have : (Y:ℝ) ≤ 928000 := by exact_mod_cast hY'
    rw [e,div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [this]
  have q₁ := exp_quad y₀
  have q₂ := exp_cube y₀ (y₁.trans (by norm_num))
  have q₃ := Real.exp_pos (-y')
  have q₄ : Real.exp (-y') ≤ 1 := by rw [Real.exp_le_one_iff];linarith only [y₀]
  have w₁ : (w:ℝ)/67108864 ≤ ((w/67108864:ℤ):ℝ)+1 := by
    have : w < (w/67108864+1)*67108864 := by omega
    have : (w:ℝ) < (((w/67108864:ℤ):ℝ)+1)*67108864 := by exact_mod_cast this
    linarith only [this]
  have hY2 : (Y:ℝ) = 200000000*y' := by rw [e];ring
  have m₁ := mul_le_mul_of_nonneg_left q₁ w₀
  have m₂ := mul_le_mul_of_nonneg_left q₂ w₀
  have m₃ : (2^110*o-w)*Real.exp (-y') ≤ w/134217728 := by
    have h : 0 ≤ (w:ℝ)/134217728 := by positivity
    calc _ ≤ (w:ℝ)/134217728*Real.exp (-y') := mul_le_mul_of_nonneg_right (by linarith only [h₄.1]) q₃.le
      _ ≤ _ := mul_le_of_le_one_right h q₄
  have m₄ : (w-2^110*o)*Real.exp (-y') ≤ w/134217728 := by
    have h : 0 ≤ (w:ℝ)/134217728 := by positivity
    calc _ ≤ (w:ℝ)/134217728*Real.exp (-y') := mul_le_mul_of_nonneg_right (by linarith only [h₄.2]) q₃.le
      _ ≤ _ := mul_le_of_le_one_right h q₄
  generalize Real.exp (-y') = E at *
  constructor
  · have f := floor_le (n:=w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3))
      (d:=48000000000000000000000000) (by norm_num)
    have g : ((w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3):ℤ):ℝ)/
        ((48000000000000000000000000:ℤ):ℝ) = w*(1-y'+y'^2/2-y'^3/6) := by
      push_cast
      rw [hY2]
      ring
    rw [g] at f
    unfold fDnG
    push_cast at f ⊢
    norm_num at m₂ m₄ ⊢
    linarith only [f,m₂,m₄,w₁,w₀]
  have f := le_cup (n:=w*(80000000000000000-400000000*Y+Y^2)) (d:=80000000000000000) (by norm_num)
  have g : ((w*(80000000000000000-400000000*Y+Y^2):ℤ):ℝ)/((80000000000000000:ℤ):ℝ) = w*(1-y'+y'^2/2) := by
    push_cast
    rw [hY2]
    ring
  rw [g] at f
  unfold fUpG
  push_cast at f ⊢
  linarith only [f,m₁,m₃,w₁,w₀]

/-! ### The functions for `0 ≤ m ≤ 92805` -/
def turn (n r : ℤ) : ℤ := r*(10*n+r)
def fUpN (n r : ℤ) : ℤ := fUpG (turn n r) (Wz wt n)
def fDnN (n r : ℤ) : ℤ := fDnG (turn n r) (Wz wt n)
def tUpN (n r : ℤ) : ℤ := gp (jEnd-Jz jt n)+eHigh-r*fDnN n r/2000
def tDnN (n r : ℤ) : ℤ := gm (jEnd-Jz jt n)+eLow-cup (r*fUpN n 0) 2000

theorem node_ok (h₀ : 0 ≤ n) (h₁ : n ≤ 18561) (h₂ : 0 ≤ r) (h₃ : r ≤ 4) :
    ((fDnN n r:ℝ) ≤ 2^110*om (((5*n+r:ℤ):ℝ)/2000) ∧ 2^110*om (((5*n+r:ℤ):ℝ)/2000) ≤ fUpN n r) := by
  obtain ⟨a₁,a₂⟩ := wz_ok table_ok (k:=n) (by rwa [abs_of_nonneg h₀])
  rw [om_between]
  have t₀ : 0 ≤ turn n r := by unfold turn;positivity
  have t₁ : turn n r ≤ 928000 := by
    unfold turn
    have : r*(10*n+r) ≤ 4*(10*18561+4) := mul_le_mul h₃ (by omega) (by omega) (by norm_num)
    omega
  exact between_ok (Y:=turn n r) rfl t₀ t₁ (om_pos _) a₁ a₂

theorem om_anti (h₀ : 0 ≤ a) (h : a ≤ b) : om b ≤ om a := by
  unfold om
  refine Real.exp_le_exp.mpr ?_
  have := pow_le_pow_left₀ h₀ h 2
  linarith only [this]
theorem in_flat (h₀ : 0 ≤ a) (h : a ≤ b) : (b-a)*om b ≤ In a b ∧ In a b ≤ (b-a)*om a := by
  have c₁ : (∫ x in a..b, om b) = (b-a)*om b := by simp
  have c₂ : (∫ x in a..b, om a) = (b-a)*om a := by simp
  have hi : IntervalIntegrable om volume a b := om_cont.intervalIntegrable _ _
  constructor
  · rw [←c₁]
    exact intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable _ _) hi fun x hx =>
      om_anti (h₀.trans hx.1) hx.2
  rw [←c₂]
  exact intervalIntegral.integral_mono_on h hi (continuous_const.intervalIntegrable _ _) fun x hx =>
    om_anti h₀ hx.1

theorem tail_ok (h₀ : 0 ≤ n) (h₁ : n ≤ 18561) (h₂ : 0 ≤ r) (h₃ : r ≤ 4) :
    ((tDnN n r:ℝ) ≤ 2^110*tl (((5*n+r:ℤ):ℝ)/2000) ∧ 2^110*tl (((5*n+r:ℤ):ℝ)/2000) ≤ tUpN n r) := by
  obtain ⟨e₁,e₂⟩ := end_ok
  obtain ⟨g₁,g₂⟩ := jz_ok table_ok (l:=n) (k:=18561) h₁ (by omega) le_rfl
  rw [jEnd_eq] at g₁ g₂
  have hi : 0 ≤ In (gz n) (gz 18561) := by
    refine in_nonneg ?_
    have : (n:ℝ) ≤ 18561 := by exact_mod_cast h₁
    unfold gz
    push_cast
    linarith only [this]
  obtain ⟨G₁,G₂⟩ := mass_near (by positivity) g₁ g₂
  have hg : tl (gz n) = In (gz n) (gz 18561)+tl (gz 18561) := by
    rcases h₁.eq_or_lt with rfl|h
    · have : In (gz 18561) (gz 18561) = 0 := intervalIntegral.integral_same
      rw [this,zero_add]
    have : gz n < gz 18561 := by
      have : (n:ℝ) < 18561 := by exact_mod_cast h
      unfold gz
      push_cast
      linarith only [this]
    linarith only [tl_sub this]
  have p₀ : 0 ≤ gz n := by
    have : (0:ℝ) ≤ n := by exact_mod_cast h₀
    unfold gz;positivity
  have r₀ : (0:ℝ) ≤ r := by exact_mod_cast h₂
  have ex : ((5*n+r:ℤ):ℝ)/2000 = gz n+r/2000 := by unfold gz;push_cast;ring
  have hx : gz n ≤ ((5*n+r:ℤ):ℝ)/2000 := by
    rw [ex]
    linarith only [r₀]
  have hs : tl (((5*n+r:ℤ):ℝ)/2000) = tl (gz n)-In (gz n) (((5*n+r:ℤ):ℝ)/2000) := by
    rcases hx.eq_or_lt with h|h
    · have : In (gz n) (gz n) = 0 := intervalIntegral.integral_same
      rw [←h,this,sub_zero]
    linarith only [tl_sub h]
  obtain ⟨b₁,b₂⟩ := in_flat p₀ hx
  obtain ⟨f₁,_⟩ := node_ok h₀ h₁ h₂ h₃
  obtain ⟨_,f₂⟩ := node_ok (r:=0) h₀ h₁ le_rfl (by norm_num)
  have e₀ : ((5*n+0:ℤ):ℝ)/2000 = gz n := by unfold gz;push_cast;ring
  rw [e₀] at f₂
  have w : ((5*n+r:ℤ):ℝ)/2000-gz n = r/2000 := by rw [ex];ring
  rw [w] at b₁ b₂
  rw [hs,hg]
  generalize ((5*n+r:ℤ):ℝ)/2000 = x at *
  have c₁ := floor_le (n:=r*fDnN n r) (d:=2000) (by norm_num)
  have c₂ := le_cup (n:=r*fUpN n 0) (d:=2000) (by norm_num)
  have k₁ := mul_le_mul_of_nonneg_left f₁ (by positivity : (0:ℝ) ≤ r/2000)
  have k₂ := mul_le_mul_of_nonneg_left f₂ (by positivity : (0:ℝ) ≤ r/2000)
  unfold tDnN tUpN
  push_cast at c₁ c₂ ⊢
  constructor
  · linarith only [G₁,e₁,b₂,c₂,k₂]
  linarith only [G₂,e₂,b₁,c₁,k₁]

/-! ### All positions -/
def fUp (m : ℤ) : ℤ := fUpN (m/5) (m%5)
def fDn (m : ℤ) : ℤ := fDnN (m/5) (m%5)
def tUp (m : ℤ) : ℤ := tUpN (m/5) (m%5)
def tDn (m : ℤ) : ℤ := tDnN (m/5) (m%5)
/-- The scale `κ = 2^110*5*√(2π)`, that is, twice the whole half line, with a relative width `2^-68`. -/
def halfLo : ℤ := 16268947644851398842265889446024042
def halfHi : ℤ := 16268947644851398842291782391998185

theorem spot_ok (h₀ : 0 ≤ m) (h₁ : m ≤ 92805) :
    ((fDn m:ℝ) ≤ 2^110*om ((m:ℝ)/2000) ∧ 2^110*om ((m:ℝ)/2000) ≤ fUp m) ∧
    ((tDn m:ℝ) ≤ 2^110*tl ((m:ℝ)/2000) ∧ 2^110*tl ((m:ℝ)/2000) ≤ tUp m) := by
  have e : 5*(m/5)+m%5 = m := by omega
  have h := node_ok (n:=m/5) (r:=m%5) (by omega) (by omega) (by omega) (by omega)
  have h' := tail_ok (n:=m/5) (r:=m%5) (by omega) (by omega) (by omega) (by omega)
  rw [e] at h h'
  exact ⟨h,h'⟩
theorem tail_half : Geo.tail classical 0 = 1/2 := by
  have hi : Integrable (dens classical) := integrable_gaussianPDFReal ..
  have h₀ : Geo.tail classical 0 = ∫ x in Ioi (0:ℝ), dens classical x := by
    have := Geo.tslide classical 0 0
    simpa only [zero_add] using this
  have h₁ : (∫ x, dens classical x) = 1 := integral_gaussianPDFReal_eq_one 0 classical.Vpos
  have h₂ : (∫ x in Iic (0:ℝ), dens classical x)+(∫ x in Ioi (0:ℝ), dens classical x) = ∫ x, dens classical x :=
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn
  have h₃ : (∫ x in Iic (0:ℝ), dens classical x) = ∫ x in Ioi (0:ℝ), dens classical x := by
    have := integral_comp_neg_Iic (0:ℝ) (dens classical)
    rw [neg_zero] at this
    rw [←this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change dens classical x = dens classical (-x)
    rw [dens_om x,dens_om (-x),om_neg]
  linarith only [h₀,h₁,h₂,h₃]
theorem dens_zero : dens classical 0 = (Real.sqrt (2*Real.pi))⁻¹/5 := by
  rw [Geo.dens_exp (p:=classical) rfl 0]
  simp [unitFactor]
theorem kappa_ok : (halfLo:ℝ) ≤ 2^110/dens classical 0 ∧ 2^110/dens classical 0 ≤ halfHi := by
  have h₁ : 2.50662827463100050241471072 ≤ Real.sqrt (2*Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith only [this]
  have h₂ : Real.sqrt (2*Real.pi) ≤ 2.50662827463100050241870016 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith only [this]
  rw [dens_zero,div_div_eq_mul_div,div_inv_eq_mul]
  unfold halfLo halfHi
  push_cast
  norm_num at h₁ h₂ ⊢
  constructor
  · linarith only [h₁]
  linarith only [h₂]
theorem half_eq : 2^110*(2*tl 0) = 2^110/dens classical 0 := by
  unfold tl
  rw [tail_half]
  ring
theorem half_ok : (halfLo:ℝ) ≤ 2^110*(2*tl 0) ∧ 2^110*(2*tl 0) ≤ halfHi := by
  rw [half_eq]
  exact kappa_ok

def fHi (k : ℤ) : ℤ := fUp (min |k| 92805)
def fLo (k : ℤ) : ℤ := if |k| ≤ 92805 then fDn |k| else 0
def qHiP (m : ℤ) : ℤ := tUp (min m 92805)
def qLoP (m : ℤ) : ℤ := if m ≤ 92805 then tDn m else 0
def QHi (k : ℤ) : ℤ := if 0 ≤ k then qHiP k else halfHi-qLoP (-k)
def QLo (k : ℤ) : ℤ := if 0 ≤ k then qLoP k else halfLo-qHiP (-k)

theorem om_even (x : ℝ) : om |x| = om x := by unfold om;rw [sq_abs]
theorem dens_ok (k : ℤ) : (fLo k:ℝ) ≤ 2^110*om ((k:ℝ)/2000) ∧ 2^110*om ((k:ℝ)/2000) ≤ fHi k := by
  have e : om ((k:ℝ)/2000) = om (((|k|:ℤ):ℝ)/2000) := by
    rw [←om_even ((k:ℝ)/2000),abs_div,Int.cast_abs,abs_of_pos (by norm_num : (0:ℝ) < 2000)]
  rw [e]
  unfold fLo fHi
  have h₀ := abs_nonneg k
  generalize |k| = m at *
  rcases le_or_gt m 92805 with h|h
  · rw [if_pos h,min_eq_left h]
    exact (spot_ok h₀ h).1
  rw [if_neg (not_le.mpr h),min_eq_right h.le]
  have ho := om_pos ((m:ℝ)/2000)
  refine ⟨by push_cast;positivity,le_trans (mul_le_mul_of_nonneg_left (om_anti (by positivity) ?_)
    (by positivity)) (spot_ok (m:=92805) (by norm_num) le_rfl).1.2⟩
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h.le) (by norm_num)
theorem half_line (h₀ : 0 ≤ m) : (qLoP m:ℝ) ≤ 2^110*tl ((m:ℝ)/2000) ∧ 2^110*tl ((m:ℝ)/2000) ≤ qHiP m := by
  unfold qLoP qHiP
  rcases le_or_gt m 92805 with h|h
  · rw [if_pos h,min_eq_left h]
    exact (spot_ok h₀ h).2
  rw [if_neg (not_le.mpr h),min_eq_right h.le]
  have ho := tl_pos ((m:ℝ)/2000)
  refine ⟨by push_cast;positivity,le_trans (mul_le_mul_of_nonneg_left (tl_anti ?_)
    (by positivity)) (spot_ok (m:=92805) (by norm_num) le_rfl).2.2⟩
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h.le) (by norm_num)
theorem line_ok (k : ℤ) : (QLo k:ℝ) ≤ 2^110*tl ((k:ℝ)/2000) ∧ 2^110*tl ((k:ℝ)/2000) ≤ QHi k := by
  unfold QLo QHi
  split_ifs with h
  · exact half_line h
  obtain ⟨h₁,h₂⟩ := half_line (m:=-k) (by omega)
  obtain ⟨h₃,h₄⟩ := half_ok
  have e : tl ((k:ℝ)/2000) = 2*tl 0-tl (((-k:ℤ):ℝ)/2000) := by
    rw [←tl_neg]
    congr 1
    push_cast
    ring
  rw [e]
  push_cast at h₁ h₂ ⊢
  constructor
  · linarith only [h₂,h₃]
  linarith only [h₁,h₄]

def qTot : ℤ := halfHi

/-- The survival function and the density of the source in the common scale `κ`. -/
theorem src_tail : ∃ κ : ℝ, 0 < κ ∧ κ ≤ qTot ∧ ∀ k : ℤ,
    ((QLo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ QHi k) ∧
    ((fLo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ fHi k) := by
  refine ⟨2^110/dens classical 0,div_pos (by positivity) dens_zero_pos,kappa_ok.2,fun k => ?_⟩
  have e₁ : 2^110/dens classical 0*Q₀ ((k:ℝ)/2000) = 2^110*tl ((k:ℝ)/2000) := by
    change _*Geo.tail classical _ = _
    unfold tl
    ring
  have e₂ : 2^110/dens classical 0*dens classical ((k:ℝ)/2000) = 2^110*om ((k:ℝ)/2000) := by
    rw [dens_om ((k:ℝ)/2000)]
    field_simp [dens_zero_pos.ne']
    try ring
  rw [e₁,e₂]
  exact ⟨line_ok k,dens_ok k⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
