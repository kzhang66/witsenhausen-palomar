/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17LightNum

@[expose] public section

/-! ### E17ColReal -/
section
/-! E.17, force columns: bounds of one ordinate for all gaps of a block.
The third to fifth scaled moments of a packet are common to all ordinates, so every ordinate
contributes the same linear form `mix` of its four signed numerators plus a small error. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-! ### Weights -/
def W1 (a b : ℝ) := a^2*b/(a+b)^2
def W0 (a b : ℝ) := a*b^2/(a+b)^2
def E (x : ℝ) := exp (-x^2/2)
def front (t : ℝ) := bell 0*exp (-t/2)

theorem E_pos (x : ℝ) : 0 < E x := Real.exp_pos _
theorem bell_pos (x : ℝ) : 0 < bell x := gaussianPDFReal_pos _ _ _ one_ne_zero
theorem bell_E (x : ℝ) : bell x = bell 0*E x := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,E,mul_assoc,←Real.exp_add]
  congr 3
  ring
theorem front_pos (t : ℝ) : 0 < front t := mul_pos (bell_pos 0) (Real.exp_pos _)
theorem W1_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < W1 a b := by unfold W1;positivity
theorem W0_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < W0 a b := by unfold W0;positivity

theorem scale_split (z s t : ℝ) :
    centerScale z s t*centerMass z s t = front t*W1 (exp t*E z) (E s) ∧
    centerScale z s t*(1-centerMass z s t) = front t*W0 (exp t*E z) (E s) := by
  have hu := bell_pos 0
  have hz := E_pos z
  have hs := E_pos s
  have ht := Real.exp_pos (t/2)
  have h₁ : exp t = exp (t/2)^2 := by rw [sq,←Real.exp_add];congr 1;ring
  have h₂ : exp (-t/2) = (exp (t/2))⁻¹ := by rw [←Real.exp_neg];congr 1;ring
  unfold centerScale centerMass front W1 W0
  rw [bell_E z,bell_E s,h₁,h₂]
  constructor
  · field_simp
  field_simp
  ring

theorem scale_total (z s t : ℝ) :
    centerScale z s t = front t*(W1 (exp t*E z) (E s)+W0 (exp t*E z) (E s)) := by
  obtain ⟨h₁,h₂⟩ := scale_split z s t
  linarith only [h₁,h₂]

theorem ratio_abs {x y c : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (h₁ : y ≤ c*x)
    (h₂ : x ≤ c*y) : |y-x| ≤ (c-1)*x := by
  have h₃ : 0 ≤ c*(y-(2-c)*x) := by
    have := mul_nonneg (sq_nonneg (c-1)) hx.le
    linarith only [this,h₂]
  have h₄ : 0 ≤ y-(2-c)*x := nonneg_of_mul_nonneg_right h₃ (by linarith)
  exact abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₁]⟩

theorem weight_move {a q κ c : ℝ} (ha : 0 < a) (hq : 0 < q) (hκ : 0 < κ) (hc : 1 ≤ c)
    (h₁ : κ ≤ c) (h₂ : 1 ≤ c*κ) :
    |W1 a (κ*q)-W1 a q| ≤ (c-1)*W1 a q ∧ |W0 a (κ*q)-W0 a q| ≤ (c^2-1)*W0 a q := by
  have hb : 0 < κ*q := mul_pos hκ hq
  have hp : 0 < a+q := by positivity
  have hp' : 0 < a+κ*q := by positivity
  have haq := mul_pos ha hq
  have hc0 : 0 ≤ c-1 := sub_nonneg.mpr hc
  have hk0 : 0 ≤ c-κ := sub_nonneg.mpr h₁
  have hk1 : 0 ≤ c*κ-1 := sub_nonneg.mpr h₂
  constructor
  · refine ratio_abs hc (W1_pos ha hq) ?_ ?_
    · unfold W1
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have h : 0 ≤ a^2*q*(a^2*(c-κ)+2*(a*q)*κ*(c-1)+q^2*κ*(c*κ-1)) := by positivity
      linarith only [h]
    unfold W1
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ a^2*q*(a^2*(c*κ-1)+2*(a*q)*κ*(c-1)+κ*q^2*(c-κ)) := by positivity
    linarith only [h]
  have hc2 : 1 ≤ c^2 := one_le_pow₀ hc
  have h₃ : κ*(a+q) ≤ c*(a+κ*q) := by
    have h : 0 ≤ a*(c-κ)+q*κ*(c-1) := by positivity
    linarith only [h]
  have h₄ : a+κ*q ≤ c*(κ*(a+q)) := by
    have h : 0 ≤ a*(c*κ-1)+q*κ*(c-1) := by positivity
    linarith only [h]
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  have h₆ := pow_le_pow_left₀ (by positivity) h₄ 2
  refine ratio_abs hc2 (W0_pos ha hq) ?_ ?_
  · unfold W0
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ a*q^2 by positivity)
    linarith only [h]
  unfold W0
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ a*q^2 by positivity)
  linarith only [h]

theorem weights {r s s₀ L e₁ e₀ a : ℝ} (ha : 0 < a) (h : |s-s₀| ≤ r)
    (hL : r*(|s₀|+r/2) ≤ L) (hl : 2*L ≤ 1) (h₁ : L+L^2 ≤ e₁) (h₀ : 2*L+(2*L)^2 ≤ e₀) :
    |W1 a (E s)-W1 a (E s₀)| ≤ e₁*W1 a (E s₀) ∧ |W0 a (E s)-W0 a (E s₀)| ≤ e₀*W0 a (E s₀) := by
  have hr := (abs_nonneg _).trans h
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have he : E s = exp ((s₀^2-s^2)/2)*E s₀ := by
    unfold E
    rw [←Real.exp_add]
    congr 1
    ring
  have hd : |(s₀^2-s^2)/2| ≤ L := by
    refine le_trans ?_ hL
    have h₃ : (s₀^2-s^2)/2 = -((s-s₀)*(s₀+(s-s₀)/2)) := by ring
    rw [h₃,abs_neg,abs_mul]
    refine mul_le_mul h ((abs_add_le _ _).trans ?_) (abs_nonneg _) hr
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hw := weight_move (c:=exp L) ha (E_pos s₀) (Real.exp_pos ((s₀^2-s^2)/2))
    (Real.one_le_exp hL0) (Real.exp_le_exp.mpr hd₂)
    (by rw [←Real.exp_add];exact Real.one_le_exp (by linarith only [hd₁]))
  rw [←he] at hw
  have hb₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=L)
    (by rw [abs_of_nonneg hL0];linarith only [hl,hL0]))).2
  have hb₀ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=2*L)
    (by rw [abs_of_nonneg (by linarith only [hL0])];exact hl))).2
  have hsq : exp L^2 = exp (2*L) := by rw [sq,←Real.exp_add];congr 1;ring
  rw [hsq] at hw
  exact ⟨hw.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₁,h₁]) (W1_pos ha (E_pos _)).le),
    hw.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₀,h₀]) (W0_pos ha (E_pos _)).le)⟩

/-! ### Hermite polynomials on a ball -/
def rad (r s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r*((n:ℝ)+1)*(|hermite n s|+rad r s n)

theorem rad_succ (r s : ℝ) (n : ℕ) : rad r s (n+1) = r*((n:ℝ)+1)*(|hermite n s|+rad r s n) := rfl

theorem rad_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (n : ℕ) : 0 ≤ rad r s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => unfold rad;positivity

theorem hermite_ball {r s₀ : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∀ s, |s-s₀| ≤ r → |hermite n s-hermite n s₀| ≤ rad r s₀ n := by
  induction n with
  | zero => intro s _;simp [hermite,rad]
  | succ n ih =>
    intro s hs
    have hm : ∀ x, x ∈ Icc (s₀-r) (s₀+r) → |x-s₀| ≤ r := fun x hx =>
      abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hd : ∀ x ∈ Icc (s₀-r) (s₀+r),
        HasDerivWithinAt (hermite (n+1)) (((n:ℝ)+1)*hermite n x) (Icc (s₀-r) (s₀+r)) x :=
      fun x _ => (hermite_deriv n x).2.hasDerivWithinAt
    have hb : ∀ x ∈ Icc (s₀-r) (s₀+r),
        ‖((n:ℝ)+1)*hermite n x‖ ≤ ((n:ℝ)+1)*(|hermite n s₀|+rad r s₀ n) := by
      intro x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := ih x (hm x hx)
      have h' := abs_sub_abs_le_abs_sub (hermite n x) (hermite n s₀)
      linarith only [h,h']
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have h := (convex_Icc (s₀-r) (s₀+r)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (x:=s₀) (y:=s) ⟨by linarith only [hr],by linarith only [hr]⟩
      ⟨by linarith only [h₁],by linarith only [h₂]⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ ((n:ℝ)+1)*(|hermite n s₀|+rad r s₀ n) from
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (rad_nonneg hr _ _)))
    rw [rad_succ]
    linarith only [h']

/-! ### The common linear form of the moments -/
def mix (u v w : ℝ) (L : ℕ → ℝ) := L 0/2+u*L 1/6+v*L 2/24+w*L 3/120
def wt (L : ℕ → ℝ) := L 0/2+L 1/12+L 2/96+L 3/960

theorem mix_abs {u v w : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/4) (hw : |w| ≤ 1/8) (L : ℕ → ℝ) :
    |mix u v w L| ≤ wt (fun i => |L i|) := by
  have h₁ := mul_le_mul_of_nonneg_right hu (abs_nonneg (L 1))
  have h₂ := mul_le_mul_of_nonneg_right hv (abs_nonneg (L 2))
  have h₃ := mul_le_mul_of_nonneg_right hw (abs_nonneg (L 3))
  rw [←abs_mul] at h₁ h₂ h₃
  have a₀ := abs_le.mp (le_refl |L 0|)
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  unfold mix wt
  exact abs_le.mpr ⟨by linarith only [a₀.1,a₁.1,a₂.1,a₃.1],by linarith only [a₀.2,a₁.2,a₂.2,a₃.2]⟩

theorem mix_sub (u v w : ℝ) (L K : ℕ → ℝ) :
    mix u v w (fun i => L i-K i) = mix u v w L-mix u v w K := by unfold mix;ring
theorem mix_smul (u v w c : ℝ) (L : ℕ → ℝ) :
    mix u v w (fun i => c*L i) = c*mix u v w L := by unfold mix;ring
theorem mix_add (u v w : ℝ) (L K : ℕ → ℝ) :
    mix u v w (fun i => L i+K i) = mix u v w L+mix u v w K := by unfold mix;ring
theorem wt_mono {L K : ℕ → ℝ} (h : ∀ i < 4, L i ≤ K i) : wt L ≤ wt K := by
  have h₀ := h 0 (by norm_num)
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  unfold wt
  linarith only [h₀,h₁,h₂,h₃]

/-- Moments of a packet as they occur in `mix`. -/
structure Mom (u v w : ℝ) : Prop where
  third : |u| ≤ 1/2
  fourth : |v| ≤ 1/4
  pos : 0 ≤ v
  fifth : |w| ≤ 1/8

theorem moments {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (h : Narrow ν V) :
    Mom (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) := by
  obtain ⟨h₁,h₂,h₃⟩ := moment_box h
  refine ⟨h₁.trans (by norm_num),?_,h₂.1,h₃.trans (by norm_num)⟩
  rw [abs_of_nonneg h₂.1]
  exact h₂.2.trans (by norm_num)

theorem coeffMean_mix (ν : Measure ℝ) (n : ℕ) (z : ℝ) :
    coeffMean ν n z = mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5)
      (fun i => hermite (n+2+i) z) := rfl

/-- The four numerators; `β = 1` belongs to the weight that carries the mass. -/
def num (x y β : ℝ) (i : ℕ) :=
  hermite (i+3) x*(y^2-1)+hermite (i+4) x*y-β*(Adjacent.poly x y*hermite (i+2) x)

theorem lead_split {ν : Measure ℝ} {x y β e₀ e₁ e₂ : ℝ} (hβ : 0 ≤ β)
    (h₀ : |momentCoef ν 0 x-coeffMean ν 0 x| ≤ e₀) (h₁ : |momentCoef ν 1 x-coeffMean ν 1 x| ≤ e₁)
    (h₂ : |momentCoef ν 2 x-coeffMean ν 2 x| ≤ e₂) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x y β)| ≤
      e₁*|y^2-1|+e₂*|y|+β*(e₀*|Adjacent.poly x y|) := by
  have he : leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x y β) =
      (momentCoef ν 1 x-coeffMean ν 1 x)*(y^2-1)+(momentCoef ν 2 x-coeffMean ν 2 x)*y+
        -(β*(Adjacent.poly x y*(momentCoef ν 0 x-coeffMean ν 0 x))) := by
    unfold leading coeffMean mix num
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hβ,mul_comm e₀]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) hβ

/-- One weight part divided by the normalizer. -/
theorem part {N ν ρ x c ε θ L L₀ d : ℝ} (hn : 0 < N) (hν : 0 ≤ ν) (hN : |1/N-ν| ≤ ρ) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hx : |x-c| ≤ ε*c) (hθ : ρ+ε*(ν+ρ) ≤ θ) (hL : |L-L₀| ≤ d) :
    |x/N*L-c*(ν*L₀)| ≤ c*(θ*|L₀|+(ν+θ)*d) ∧ |x/N| ≤ c*(ν+θ) := by
  have h₁ : 1/N ≤ ν+ρ := by linarith only [(abs_le.mp hN).2]
  have h₂ : 0 < 1/N := by positivity
  have h₃ : |x/N-c*ν| ≤ c*θ := by
    have he : x/N-c*ν = (x-c)*(1/N)+c*(1/N-ν) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos h₂,abs_of_nonneg hc]
    have h₄ := mul_le_mul hx h₁ h₂.le (mul_nonneg hε hc)
    have h₅ := mul_le_mul_of_nonneg_left hN hc
    have h₆ := mul_le_mul_of_nonneg_left hθ hc
    linarith only [h₄,h₅,h₆]
  have h₄ : |x/N| ≤ c*(ν+θ) := by
    have h := abs_sub_abs_le_abs_sub (x/N) (c*ν)
    rw [abs_of_nonneg (mul_nonneg hc hν)] at h
    linarith only [h,h₃]
  refine ⟨?_,h₄⟩
  have he : x/N*L-c*(ν*L₀) = (x/N-c*ν)*L₀+x/N*(L-L₀) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg L₀)
  have h₆ := mul_le_mul h₄ hL (abs_nonneg _) ((abs_nonneg _).trans h₄)
  linarith only [h₅,h₆]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/-! ### E17LightForce -/
section
/-! E.17, light route: the integer bound of the average force over one box, and its soundness
against `ForceFrame.physical` (through `stencil_force`). The masses of the frame are
`s*exp(θ/2)` and `s*exp(-θ/2)` with `θ` on the grid, so no logarithm or root is evaluated. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G : Book} {T : ℝ → ℝ} {a p q : ℝ} {t : Tabs} {r x y : ℝ}

/-! ### Scalar terms -/
def sep (g a : ℤ) : ℤ := max 17616076800 (g+max 8808038400 (a-1048576000)-1048576000)
def jump (l g : ℤ) : ℤ :=
  max (if 32505856000 ≤ l then 9646899200 else 8808038400) (g-if 13526630400 ≤ l then 1279262720 else 2097152000)
def contactUp (t : Tabs) (H bj d : ℤ) : ℤ :=
  cup ((H+2097152000)*bj*25*t.kap (ix (d-545259520))) (2*2097152000*2^80)
def extUp (t : Tabs) (E D : ℤ) : ℤ := cup (E*t.ext (ix D)) (2^80)
def farUp (t : Tabs) (q D : ℤ) : ℤ := cup (q*t.far (ix D)) (2^80)
def outUp (t : Tabs) (H bj g : ℤ) : ℤ := cup (bj*(H+2097152000)*1451*t.cap (ix g)) (80*2097152000*2^80)

theorem sep_ok (g a : ℤ) : rd (sep g a) = separation (rd g) (rd a) := by
  unfold sep separation
  rw [rd_max,rd_sub,rd_add,rd_max,rd_sub]
  norm_num [rd]
theorem jump_ok (l g : ℤ) : rd (jump l g) = baseJump (rd l) (rd g) := by
  have h₁ : (15.5 ≤ rd l) ↔ 32505856000 ≤ l := by
    rw [←rd_le_iff];norm_num [rd]
  have h₂ : (6.45 ≤ rd l) ↔ 13526630400 ≤ l := by
    rw [←rd_le_iff];norm_num [rd]
  unfold jump baseJump
  rw [rd_max,rd_sub]
  simp only [h₁,h₂]
  congr 1
  · split_ifs <;> norm_num [rd]
  congr 1
  split_ifs <;> norm_num [rd]

theorem bell_nn (x : ℝ) : 0 ≤ bell x := price_bell x

theorem contact_ok (h : t.OK) {H bj d : ℤ} {B J : ℝ} (hH : 0 ≤ rd H) (hB : 0 ≤ B+J)
    (hbj : B+J ≤ rd bj) (hd : 3.2 ≤ rd d) : contactLoss (rd H) B J (rd d) ≤ rd (contactUp t H bj d) := by
  have h₁ := h.kap (ix (d-545259520)) (rd d-0.26) (by linarith only [hd]) (by
    have := ix_le (d-545259520)
    rw [rd_sub] at this
    norm_num [rd] at this ⊢
    linarith only [this])
  have hx : 0 < rd d-0.26 := by linarith only [hd]
  have h₀ : 0 ≤ ((rd d-0.26)+2/(rd d-0.26))*bell (rd d-0.26) := mul_nonneg (by positivity) (bell_nn _)
  have h₂ : (rd H+1)*(B+J)/0.08 ≤ (rd H+1)*rd bj/0.08 := by gcongr
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [contactLoss,mul_assoc (_/0.08)]
  refine (mul_le_mul h₂ h₁ h₀ ((by positivity : 0 ≤ (rd H+1)*(B+J)/0.08).trans h₂)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem ext_ok (h : t.OK) {E D : ℤ} {P : ℝ} (hE : 1/Q₀ P ≤ rd E) (hD : 8.4 ≤ rd D) :
    exteriorLoss P (rd D) ≤ rd (extUp t E D) := by
  have h₁ := h.ext (ix D) (rd D) hD (ix_le D)
  have hq : 0 < Q₀ P := Geo.tpos _ _
  have h₀ : 0 ≤ 25*((rd D-0.131)^2+3)*bell (rd D-0.131) := mul_nonneg (by positivity) (bell_nn _)
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [exteriorLoss,div_eq_mul_one_div]
  refine (mul_le_mul h₁ hE (by positivity) (h₀.trans h₁)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem far_ok (h : t.OK) {q D : ℤ} {R : ℝ} (hq : Real.sqrt R ≤ rd q) (hD : 8.4 ≤ rd D) :
    omittedMass R (rd D) ≤ rd (farUp t q D) := by
  have h₁ := h.far (ix D) (rd D) hD (ix_le D)
  have hp : 0 ≤ 8.84*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1) := by
    have : 0 ≤ rd D := by linarith only [hD]
    unfold farPolynomial
    positivity
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [omittedMass,show 8.84*Real.sqrt R*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1) =
    Real.sqrt R*(8.84*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1)) by ring]
  refine (mul_le_mul hq h₁ hp ((Real.sqrt_nonneg _).trans hq)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem out_ok (h : t.OK) {H bj g : ℤ} {b j : ℝ} (hH : 0 ≤ rd H) (hb : 0 ≤ b+j)
    (hbj : b+j ≤ rd bj) (hg : 4.2 ≤ rd g) :
    outsideBox j (rd g) (rd H)+outsideBox b (rd g) (rd H) ≤ rd (outUp t H bj g) := by
  have h₁ := h.cap (ix g) (rd g) hg (ix_le g)
  have h₀ : 0 ≤ capKernel (rd g-Adjacent.margin (rd g)) := by
    unfold capKernel
    exact mul_nonneg (bell_nn _) (by positivity)
  have h₂ : (b+j)*(rd H+1)*1.451/0.08 ≤ rd bj*(rd H+1)*1.451/0.08 := by gcongr
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [outsideBox,outsideBox,←add_mul,show j*(rd H+1)*1.451/0.08+b*(rd H+1)*1.451/0.08 =
    (b+j)*(rd H+1)*1.451/0.08 by ring]
  refine (mul_le_mul h₂ h₁ h₀ ((by positivity : 0 ≤ (b+j)*(rd H+1)*1.451/0.08).trans h₂)).trans
    (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

/-! ### The mesh sum -/
def IC.floor (c : IC) (v w : IS) : ℤ :=
  c.low+min (dn v.lo c.lowL) (dn v.hi c.lowL)+min (dn w.lo c.lowR) (dn w.hi c.lowR)-cup (4*c.cost) 10000
def IC.roof (c : IC) (v w : IS) : ℤ :=
  c.high+max (up v.lo c.highL) (up v.hi c.highL)+max (up w.lo c.highR) (up w.hi c.highR)+cup (4*c.cost) 10000

theorem low_part {v : IS} {z : ℤ} {V : ℝ} (h : v.re.has V) :
    rd (min (dn v.lo z) (dn v.hi z)) ≤ V*rd z := by
  rw [rd_min]
  have h₁ := rd_dn v.lo z
  have h₂ := rd_dn v.hi z
  rcases le_total 0 (rd z) with hz|hz
  · exact (min_le_left _ _).trans (h₁.trans (mul_le_mul_of_nonneg_right h.1 hz))
  exact (min_le_right _ _).trans (h₂.trans (mul_le_mul_of_nonpos_right h.2 hz))
theorem high_part {v : IS} {z : ℤ} {V : ℝ} (h : v.re.has V) :
    V*rd z ≤ rd (max (up v.lo z) (up v.hi z)) := by
  rw [rd_max]
  have h₁ := rd_up v.lo z
  have h₂ := rd_up v.hi z
  rcases le_total 0 (rd z) with hz|hz
  · exact (mul_le_mul_of_nonneg_right h.2 hz).trans (h₂.trans (le_max_right _ _))
  exact (mul_le_mul_of_nonpos_right h.1 hz).trans (h₁.trans (le_max_left _ _))

theorem IC.floor_ok (c : IC) {v w : IS} {vl vh wl wh : ℝ} (h₁ : v.re.has vl) (h₂ : v.re.has vh)
    (h₃ : w.re.has wl) (h₄ : w.re.has wh) : rd (c.floor v w) ≤ c.re.floor vl vh wl wh := by
  have hc := rd_cup (n:=4*c.cost) (d:=10000) (by norm_num)
  have hv := le_min (low_part (z:=c.lowL) h₁) (low_part (z:=c.lowL) h₂)
  have hw := le_min (low_part (z:=c.lowR) h₃) (low_part (z:=c.lowR) h₄)
  have he : ((4*c.cost:ℤ):ℝ)/((10000:ℤ)*2097152000) = 0.0004*rd c.cost := by
    unfold rd;push_cast;ring
  rw [he] at hc
  unfold IC.floor Column.floor
  rw [rd_sub,rd_add,rd_add]
  exact sub_le_sub (add_le_add (add_le_add le_rfl hv) hw) hc
theorem IC.roof_ok (c : IC) {v w : IS} {vl vh wl wh : ℝ} (h₁ : v.re.has vl) (h₂ : v.re.has vh)
    (h₃ : w.re.has wl) (h₄ : w.re.has wh) : c.re.roof vl vh wl wh ≤ rd (c.roof v w) := by
  have hc := rd_cup (n:=4*c.cost) (d:=10000) (by norm_num)
  have hv := max_le (high_part (z:=c.highL) h₁) (high_part (z:=c.highL) h₂)
  have hw := max_le (high_part (z:=c.highR) h₃) (high_part (z:=c.highR) h₄)
  have he : ((4*c.cost:ℤ):ℝ)/((10000:ℤ)*2097152000) = 0.0004*rd c.cost := by
    unfold rd;push_cast;ring
  rw [he] at hc
  unfold IC.roof Column.roof
  rw [rd_add,rd_add,rd_add]
  exact add_le_add (add_le_add (add_le_add le_rfl hv) hw) hc

def mix (w : ℕ) (f g : ℤ) : ℤ := (512-(w:ℤ))*f+w*g
def meshLo (s : ℤ) (w : ℕ) (f g : ℤ) : ℤ := (s*mix w f g)/(2048*2097152000)
def meshHi (s : ℤ) (w : ℕ) (f g : ℤ) : ℤ := cup (s*mix w f g) (2048*2097152000)

/-- The masses of a frame on the grid of log ratios. -/
def big (s : ℤ) (n w : ℕ) : ℝ := rd s*Real.exp (th n w/2)
def small (s : ℤ) (n w : ℕ) : ℝ := rd s*Real.exp (-(th n w/2))

theorem mass_root {s : ℤ} {n w : ℕ} (hs : 0 < s) : Real.sqrt (big s n w*small s n w) = rd s := by
  rw [big,small,show rd s*Real.exp (th n w/2)*(rd s*Real.exp (-(th n w/2))) =
    (Real.exp (th n w/2)*Real.exp (-(th n w/2)))*(rd s*rd s) by ring,←Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_mul]
  exact Real.sqrt_mul_self (rd_pos hs).le
theorem mass_log {s : ℤ} {n w : ℕ} (hs : 0 < s) : Real.log (big s n w/small s n w) = th n w := by
  rw [big,small,mul_div_mul_left _ _ (rd_pos hs).ne',←Real.exp_sub,Real.log_exp]
  ring
theorem th_mem {n w : ℕ} (hw : w ≤ 512) : th n w ∈ Icc (tn n) (tn n+0.1) := by
  have h : (w:ℝ) ≤ 512 := by exact_mod_cast hw
  unfold th
  constructor
  · linarith only [show (0:ℝ) ≤ (w:ℝ)/5120 by positivity]
  linarith only [h]
theorem tn_succ (n : ℕ) : tn (n+1) = tn n+0.1 := by unfold tn;push_cast;ring

theorem blend_int {s f g : ℤ} {w n : ℕ} : rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) (rd f) (rd g) =
    ((s*mix w f g:ℤ):ℝ)/((2048*2097152000:ℤ)*2097152000) := by
  unfold Local.Low.Incoming.blend th mix rd
  push_cast
  ring

theorem mesh_lo {s f g : ℤ} {w n : ℕ} {F H : ℝ} (hs : 0 < s) (hw : w ≤ 512)
    (hf : rd f ≤ F) (hg : rd g ≤ H) :
    rd (meshLo s w f g) ≤ rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) F H := by
  refine (rd_floor (by norm_num)).trans ?_
  rw [←blend_int (n:=n)]
  have h := th_mem (n:=n) hw
  have h₀ : (0:ℝ) ≤ rd s/4 := by have := rd_pos hs;positivity
  refine mul_le_mul_of_nonneg_left ?_ h₀
  unfold Local.Low.Incoming.blend
  exact add_le_add (mul_le_mul_of_nonneg_left hf (by linarith only [h.2]))
    (mul_le_mul_of_nonneg_left hg (by linarith only [h.1]))
theorem mesh_hi {s f g : ℤ} {w n : ℕ} {F H : ℝ} (hs : 0 < s) (hw : w ≤ 512)
    (hf : F ≤ rd f) (hg : H ≤ rd g) :
    rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) F H ≤ rd (meshHi s w f g) := by
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [←blend_int (n:=n)]
  have h := th_mem (n:=n) hw
  have h₀ : (0:ℝ) ≤ rd s/4 := by have := rd_pos hs;positivity
  refine mul_le_mul_of_nonneg_left ?_ h₀
  unfold Local.Low.Incoming.blend
  exact add_le_add (mul_le_mul_of_nonneg_left hf (by linarith only [h.2]))
    (mul_le_mul_of_nonneg_left hg (by linarith only [h.1]))

/-! ### One source interval -/
structure Ctx where
  c : IS
  l : IS
  r : IS
  K : ℤ
  gl : ℤ
  gr : ℤ
  piece : IS
  tau : IS
  L₀ : ℤ
  U₀ : ℤ
  R₀ : ℤ
  S₀ : ℤ
  Bm : ℤ
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  E : ℤ
  va : IS
  vb : IS

/-- The numbers of a source interval that do not depend on the box. -/
structure Ctx.Num (k : Ctx) : Prop where
  far : ∀ L, rd k.L₀ ≤ L →
    Real.sqrt (priorRatio (rd k.c.hi-L-rd k.K) (rd k.c.hi-L)*(1+rd k.Bm)) ≤ rd k.q₁
  top : Real.sqrt (1/Q₀ (rd k.c.hi)) ≤ rd k.q₂
  next : ∀ R, rd k.R₀ ≤ R → Real.sqrt (rd k.Bm*ratioQ (rd k.c.lo) (rd k.c.lo+R)) ≤ rd k.q₃
  E : 1/Q₀ (rd k.c.hi) ≤ rd k.E
  left : ∀ L U, rd k.L₀ ≤ L → U ≤ rd k.U₀ → 0 < L → L ≤ U →
    k.va.re.has (minPacket (rd k.c.lo) (rd k.c.hi) L) ∧ k.va.re.has (maxPacket (rd k.c.lo) (rd k.c.hi) U)
  right : ∀ R S, rd k.R₀ ≤ R → S ≤ rd k.S₀ → 0 < R → R ≤ S →
    k.vb.re.has (minPacket (-rd k.c.hi) (-rd k.c.lo) R) ∧ k.vb.re.has (maxPacket (-rd k.c.hi) (-rd k.c.lo) S)

/-- Three consecutive jumps of a canonical optimum whose cuts all lie in the table `G`. -/
structure Spot (G : Book) (T : ℝ → ℝ) (a p q : ℝ) : Prop where
  ht : T ∈ classical.canonical
  hw : p ∈ Icc (0:ℝ) 34.5
  ha : a ∈ jumps T
  hp : p ∈ jumps T
  hq : q ∈ jumps T
  hn : MatrixProof.Next T a p
  hm : MatrixProof.Next T p q
  hG : Actual (hit G)

/-- What the table says about the neighbours of the cut `p`, for one source interval. -/
structure Known (s : Spot G T a p q) (k : Ctx) : Prop where
  pos : k.c.re.has p
  prev : k.l.re.has (stats T (leftN s.ht a) a p).dr
  next : k.r.re.has (stats T p q (rightN s.ht q)).dl
  width : a-leftN s.ht a ≤ rd k.K
  lgap : rd k.gl ≤ μ T a p-μ T (leftN s.ht a) a
  rgap : rd k.gr ≤ rightGap s.ht p q
  tau : k.tau.re.has (τ p)
  src : ∃ y, k.piece.re.has y ∧
    averageForce classical T p-(stats T a p q).dr+τ p = forwardQ (stats T a p q)*y

/-- Node, weight, scale, and the two table entries of one mesh bound. -/
structure Hint where
  n : ℕ
  w : ℕ
  s : ℤ
  e : ℕ
  d : ℕ

def Hint.fits (h : Hint) (t : Tabs) (g : IS) : Bool :=
  decide (0 < h.s ∧ h.n < 180 ∧ h.w ≤ 512 ∧ h.e < t.count ∧ h.d < t.count ∧
    (t.ent h.e).node = h.n ∧ (t.ent h.d).node = h.n+1) && (g.sub (t.ent h.e).gap && g.sub (t.ent h.d).gap)

def IB.sane (Z : IB) (k : Ctx) : Bool :=
  decide (8808038400 ≤ Z.gap.lo ∧ Z.gap.lo ≤ Z.gap.hi ∧ 0 < Z.left.lo ∧ Z.left.lo ≤ Z.left.hi ∧
    0 < Z.right.lo ∧ Z.right.lo ≤ Z.right.hi ∧ k.L₀ ≤ Z.left.lo ∧ Z.left.hi ≤ k.U₀ ∧
    k.R₀ ≤ Z.right.lo ∧ Z.right.hi ≤ k.S₀)

/-- The lower masses are below the true ones. -/
def lowTest (t : Tabs) (k : Ctx) (Z : IB) (h : Hint) : Bool :=
  let b := upx h.s (t.pu h.n h.w)
  let j := upx h.s (t.mu h.n h.w)
  decide ((b+2097152000)*t.qhi (kdn k.c.lo) ≤ t.qlo (kup (k.c.lo-Z.left.lo))*2097152000 ∧ j ≤ 2097152000 ∧
    t.qhi (kdn (k.c.lo+Z.right.lo))*2097152000 ≤ (2097152000-j)*t.qlo (kup k.c.lo))

/-- The upper masses are above the true ones. -/
def highTest (t : Tabs) (k : Ctx) (Z : IB) (h : Hint) : Bool :=
  let b := dnx h.s (t.pl h.n h.w)
  let j := dnx h.s (t.ml h.n h.w)
  let B := upx h.s (t.pu h.n h.w)
  let J := upx h.s (t.mu h.n h.w)
  decide (0 ≤ b ∧ t.qhi (kdn (k.c.hi-Z.left.hi))*2097152000 ≤ (b+2097152000)*t.qlo (kup k.c.hi) ∧
    (2097152000-j)*t.qhi (kdn k.c.hi) ≤ t.qlo (kup (k.c.hi+Z.right.hi))*2097152000 ∧
    B ≤ 14680064000000000 ∧ J ≤ 2097152000 ∧ B ≤ k.Bm)

def forceLo (t : Tabs) (k : Ctx) (Z : IB) (h h' : Hint) : ℤ :=
  meshLo h.s h.w ((t.ent h.e).col.floor k.va k.vb) ((t.ent h.d).col.floor k.va k.vb) -
  (contactUp t Z.gap.hi (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (jump k.c.lo Z.gap.lo) +
    extUp t k.E (min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) +
    outUp t Z.gap.hi (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) Z.gap.lo+1)

def forceHi (t : Tabs) (k : Ctx) (Z : IB) (h' : Hint) : ℤ :=
  meshHi h'.s h'.w ((t.ent h'.e).col.roof k.va k.vb) ((t.ent h'.d).col.roof k.va k.vb) +
  (contactUp t Z.gap.hi (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (Z.gap.lo-2097152000) +
    (farUp t k.q₁ (sep Z.gap.lo k.gl)+farUp t k.q₂ (sep Z.gap.lo k.gl+8808038400) +
      farUp t k.q₃ (sep Z.gap.lo k.gr))+1)

def frame (k : Ctx) (Z : IB) (h h' : Hint) : ForceFrame :=
  ⟨rd k.c.lo,rd k.c.hi,rd Z.gap.lo,rd Z.gap.hi,rd Z.left.lo,rd Z.left.hi,rd Z.right.lo,rd Z.right.hi,
    rd k.K,rd k.gl,rd k.gr,big h.s h.n h.w,big h'.s h'.n h'.w,small h.s h.n h.w,small h'.s h'.n h'.w⟩

/-- The sum over the scale `κ` of the survival table cancels in every mass test. -/
theorem prior_floor {κ Ql Qa : ℝ} {b qa ql : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : κ*Ql ≤ ql) (h₂ : (qa:ℝ) ≤ κ*Qa) (hb : 0 ≤ rd b)
    (h : (b+2097152000)*ql ≤ qa*2097152000) : rd b ≤ (Qa-Ql)/Ql := by
  have h' : ((b:ℝ)+2097152000)*ql ≤ qa*2097152000 := by exact_mod_cast h
  have h₃ : (rd b+1)*ql ≤ qa := by
    unfold rd
    rw [show ((b:ℝ)/2097152000+1)*ql=((b:ℝ)+2097152000)*ql/2097152000 by ring,div_le_iff₀ (by norm_num)]
    exact h'
  rw [le_div_iff₀ hl]
  have h₄ : (rd b+1)*(κ*Ql) ≤ κ*Qa := (mul_le_mul_of_nonneg_left h₁ (by linarith only [hb])).trans (h₃.trans h₂)
  have h₅ : κ*((rd b+1)*Ql) ≤ κ*Qa := by linarith only [h₄]
  linarith only [le_of_mul_le_mul_left h₅ hκ]
theorem prior_ceiling {κ Ql Qa : ℝ} {b qa ql : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : (ql:ℝ) ≤ κ*Ql) (h₂ : κ*Qa ≤ qa) (hb : 0 ≤ rd b)
    (h : qa*2097152000 ≤ (b+2097152000)*ql) : (Qa-Ql)/Ql ≤ rd b := by
  have h' : (qa:ℝ)*2097152000 ≤ ((b:ℝ)+2097152000)*ql := by exact_mod_cast h
  have h₃ : (qa:ℝ) ≤ (rd b+1)*ql := by
    unfold rd
    rw [show ((b:ℝ)/2097152000+1)*ql=((b:ℝ)+2097152000)*ql/2097152000 by ring,le_div_iff₀ (by norm_num)]
    exact h'
  rw [div_le_iff₀ hl]
  have h₄ : κ*Qa ≤ (rd b+1)*(κ*Ql) := (h₂.trans h₃).trans (mul_le_mul_of_nonneg_left h₁ (by linarith only [hb]))
  have h₅ : κ*Qa ≤ κ*((rd b+1)*Ql) := by linarith only [h₄]
  linarith only [le_of_mul_le_mul_left h₅ hκ]
theorem next_floor {κ Ql Qr : ℝ} {j ql qr : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : (ql:ℝ) ≤ κ*Ql) (h₂ : κ*Qr ≤ qr) (hj : rd j ≤ 1)
    (h : qr*2097152000 ≤ (2097152000-j)*ql) : rd j ≤ 1-Qr/Ql := by
  have h' : (qr:ℝ)*2097152000 ≤ (2097152000-(j:ℝ))*ql := by exact_mod_cast h
  have h₃ : (qr:ℝ) ≤ (1-rd j)*ql := by
    unfold rd
    rw [show (1-(j:ℝ)/2097152000)*ql=(2097152000-(j:ℝ))*ql/2097152000 by ring,le_div_iff₀ (by norm_num)]
    exact h'
  have h₄ : κ*Qr ≤ (1-rd j)*(κ*Ql) := (h₂.trans h₃).trans (mul_le_mul_of_nonneg_left h₁ (by linarith only [hj]))
  have h₅ : κ*Qr ≤ κ*((1-rd j)*Ql) := by linarith only [h₄]
  linarith only [(div_le_iff₀ hl).mpr (le_of_mul_le_mul_left h₅ hκ)]
theorem next_ceiling {κ Ql Qr : ℝ} {j ql qr : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : κ*Ql ≤ ql) (h₂ : (qr:ℝ) ≤ κ*Qr) (hj : rd j ≤ 1)
    (h : (2097152000-j)*ql ≤ qr*2097152000) : 1-Qr/Ql ≤ rd j := by
  have h' : (2097152000-(j:ℝ))*ql ≤ (qr:ℝ)*2097152000 := by exact_mod_cast h
  have h₃ : (1-rd j)*ql ≤ (qr:ℝ) := by
    unfold rd
    rw [show (1-(j:ℝ)/2097152000)*ql=(2097152000-(j:ℝ))*ql/2097152000 by ring,div_le_iff₀ (by norm_num)]
    exact h'
  have h₄ : (1-rd j)*(κ*Ql) ≤ κ*Qr := (mul_le_mul_of_nonneg_left h₁ (by linarith only [hj])).trans (h₃.trans h₂)
  have h₅ : κ*((1-rd j)*Ql) ≤ κ*Qr := by linarith only [h₄]
  linarith only [(le_div_iff₀ hl).mpr (le_of_mul_le_mul_left h₅ hκ)]

theorem rd_one : rd 2097152000 = 1 := by norm_num [rd]

theorem Hint.valid {h : Hint} {g : IS} (ok : t.OK) (hh : h.fits t g = true) {f : ForceFrame}
    (h₁ : f.g = rd g.lo) (h₂ : f.H = rd g.hi) :
    (Stencil.mk (tn h.n) (t.ent h.e).col.re (t.ent h.d).col.re).valid f
      (big h.s h.n h.w) (small h.s h.n h.w) := by
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hs,_,hw,he,hd,hn,hm⟩,hg,hg'⟩ := hh
  have hp := rd_pos hs
  refine ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),?_,?_⟩
  · rw [mass_log hs];exact th_mem hw
  intro ρ ξ _ _ hρ hξ y hy
  rw [h₁,h₂] at hy
  have h₃ := ok.ent _ he ρ ξ hρ hξ y (IS.sub_ok hg hy)
  have h₄ := ok.ent _ hd ρ ξ hρ hξ y (IS.sub_ok hg' hy)
  rw [hn] at h₃
  rw [hm,tn_succ] at h₄
  exact ⟨h₃,h₄⟩

/-- The integer mass tests make the frame valid, and the cut lies in it. -/
theorem frame_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) :
    (frame k Z h h').valid ∧ (frame k Z h h').hit (leftN s.ht a) a p q (μ T p q-μ T a p)
      (μ T a p-μ T (leftN s.ht a) a) (rightGap s.ht p q) := by
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  simp only [IB.sane,decide_eq_true_eq] at h₀
  simp only [lowTest,decide_eq_true_eq] at h₃
  simp only [highTest,decide_eq_true_eq] at h₄
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  obtain ⟨b₁,j₁,j₂⟩ := h₃
  obtain ⟨B₀,B₁,J₁,B₂,J₂,B₃⟩ := h₄
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  -- masses
  have eb : big h.s h.n h.w ≤ rd (upx h.s (t.pu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have ej : small h.s h.n h.w ≤ rd (upx h.s (t.mu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have eB : big h'.s h'.n h'.w ≤ rd (upx h'.s (t.pu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have eJ : small h'.s h'.n h'.w ≤ rd (upx h'.s (t.mu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have fB : rd (dnx h'.s (t.pl h'.n h'.w)) ≤ big h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.pl _ _ hn' hw') sp'.le)
  have fJ : rd (dnx h'.s (t.ml h'.n h'.w)) ≤ small h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.ml _ _ hn' hw') sp'.le)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pB : 0 < big h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have pJ : 0 < small h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have J₃ : small h'.s h'.n h'.w ≤ 1 := eJ.trans ((rd_mono J₂).trans rd_one.le)
  have g₂ : (4.2:ℝ) ≤ rd Z.gap.lo := le_trans (by norm_num [rd]) (rd_mono g₀)
  have g₃ : (0:ℝ) ≤ rd Z.gap.hi := by linarith only [g₂,rd_mono g₁]
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  -- the frame is valid
  have valid : (frame k Z h h').valid := by
    refine ⟨g₂,(rd_pos l₀).le,(rd_pos r₀).le,pb,pj,?_,J₃,?_,?_,?_,?_⟩
    · exact eB.trans ((rd_mono B₂).trans (by norm_num [rd]))
    · refine eb.trans ?_
      have h₅ := (hq (k.c.lo-Z.left.lo)).1
      rw [rd_sub] at h₅
      exact prior_floor hκ (Q _) (hq k.c.lo).2 h₅ (pb.le.trans eb) b₁
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
      have h₅ := (hq (k.c.hi-Z.left.hi)).2
      rw [rd_sub] at h₅
      exact (prior_ceiling hκ (Q _) (hq k.c.hi).1 h₅ (rd_nonneg B₀) B₁).trans fB
    · refine ej.trans ?_
      have h₅ := (hq (k.c.lo+Z.right.lo)).2
      rw [rd_add] at h₅
      exact next_floor hκ (Q _) (hq k.c.lo).1 h₅ ((rd_mono j₁).trans rd_one.le) j₂
    · refine le_trans ?_ fJ
      have h₅ := (hq (k.c.hi+Z.right.hi)).1
      rw [rd_add] at h₅
      exact next_ceiling hκ (Q _) (hq k.c.hi).2 h₅ (fJ.trans J₃) J₁
  -- the cut is in the frame
  have hit : (frame k Z h h').hit (leftN s.ht a) a p q (μ T p q-μ T a p)
      (μ T a p-μ T (leftN s.ht a) a) (rightGap s.ht p q) :=
    ⟨kn.pos,hz.1,hz.2.2.2.2.1,hz.2.2.2.2.2,kn.width,kn.lgap,kn.rgap⟩
  exact ⟨valid,hit⟩

/-- The integer force bound of a box is a bound for the actual average force. -/
theorem force_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (num : k.Num) (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) :
    (IS.mk (forceLo t k Z h h') (forceHi t k Z h')).re.has (averageForce classical T p) := by
  have ho := orientations_of_passages all_passages103
  have h₀' := h₀
  have h₁' := h₁
  have h₂' := h₂
  have h₃' := h₃
  have h₄' := h₄
  have hv := Hint.valid (f:=frame k Z h h') ok h₁ rfl rfl
  have hv' := Hint.valid (f:=frame k Z h h') ok h₂ rfl rfl
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  simp only [IB.sane,decide_eq_true_eq] at h₀
  simp only [lowTest,decide_eq_true_eq] at h₃
  simp only [highTest,decide_eq_true_eq] at h₄
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  obtain ⟨b₁,j₁,j₂⟩ := h₃
  obtain ⟨B₀,B₁,J₁,B₂,J₂,B₃⟩ := h₄
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  -- masses
  have eb : big h.s h.n h.w ≤ rd (upx h.s (t.pu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have ej : small h.s h.n h.w ≤ rd (upx h.s (t.mu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have eB : big h'.s h'.n h'.w ≤ rd (upx h'.s (t.pu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have eJ : small h'.s h'.n h'.w ≤ rd (upx h'.s (t.mu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have fB : rd (dnx h'.s (t.pl h'.n h'.w)) ≤ big h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.pl _ _ hn' hw') sp'.le)
  have fJ : rd (dnx h'.s (t.ml h'.n h'.w)) ≤ small h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.ml _ _ hn' hw') sp'.le)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pB : 0 < big h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have pJ : 0 < small h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have J₃ : small h'.s h'.n h'.w ≤ 1 := eJ.trans ((rd_mono J₂).trans rd_one.le)
  have g₂ : (4.2:ℝ) ≤ rd Z.gap.lo := le_trans (by norm_num [rd]) (rd_mono g₀)
  have g₃ : (0:ℝ) ≤ rd Z.gap.hi := by linarith only [g₂,rd_mono g₁]
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  obtain ⟨valid,hit⟩ := frame_ok ok s kn hz h₀' h₁' h₂' h₃' h₄'
  have main := stencil_force s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm valid
    (rd_pos l₀) (rd_pos r₀) hit hv hv'
  -- the variances
  have va := num.left (rd Z.left.lo) (rd Z.left.hi) (rd_mono L₀) (rd_mono U₀) (rd_pos l₀) (rd_mono l₁)
  have vb := num.right (rd Z.right.lo) (rd Z.right.hi) (rd_mono R₀) (rd_mono S₀) (rd_pos r₀) (rd_mono r₁)
  -- the mesh sums
  have m₁ : rd (meshLo h.s h.w ((t.ent h.e).col.floor k.va k.vb) ((t.ent h.d).col.floor k.va k.vb)) ≤
      (Stencil.mk (tn h.n) (t.ent h.e).col.re (t.ent h.d).col.re).floor (frame k Z h h')
        (big h.s h.n h.w) (small h.s h.n h.w) := by
    unfold Stencil.floor lowMesh
    rw [mass_root hs,mass_log hs]
    exact mesh_lo hs hw (IC.floor_ok _ va.1 va.2 vb.1 vb.2) (IC.floor_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ : (Stencil.mk (tn h'.n) (t.ent h'.e).col.re (t.ent h'.d).col.re).roof (frame k Z h h')
        (big h'.s h'.n h'.w) (small h'.s h'.n h'.w) ≤
      rd (meshHi h'.s h'.w ((t.ent h'.e).col.roof k.va k.vb) ((t.ent h'.d).col.roof k.va k.vb)) := by
    unfold Stencil.roof highMesh
    rw [mass_root hs',mass_log hs']
    exact mesh_hi hs' hw' (IC.roof_ok _ va.1 va.2 vb.1 vb.2) (IC.roof_ok _ va.1 va.2 vb.1 vb.2)
  -- the remote terms
  have hBJ : big h'.s h'.n h'.w+small h'.s h'.n h'.w ≤
      rd (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) := by rw [rd_add];exact add_le_add eB eJ
  have hbj : big h.s h.n h.w+small h.s h.n h.w ≤
      rd (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) := by rw [rd_add];exact add_le_add eb ej
  have sl (a : ℤ) : 8.4 ≤ rd (sep Z.gap.lo a) := by rw [sep_ok];exact le_max_left _ _
  have eps : (10:ℝ)^(-11:ℤ) ≤ rd 1 := by norm_num [rd]
  have hB₃ : big h'.s h'.n h'.w ≤ rd k.Bm := eB.trans (rd_mono B₃)
  have d₁ : (frame k Z h h').deducted ≤ rd (contactUp t Z.gap.hi
      (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (jump k.c.lo Z.gap.lo) +
      extUp t k.E (min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) +
      outUp t Z.gap.hi (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) Z.gap.lo+1) := by
    have c₁ := contact_ok (d:=jump k.c.lo Z.gap.lo) ok g₃ (add_pos pB pJ).le hBJ (by
      rw [jump_ok];exact le_max_of_le_left (by split <;> norm_num))
    have c₂ := ext_ok (D:=min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) ok num.E (by
      rw [rd_min];exact le_min (sl _) (sl _))
    have c₃ := out_ok ok g₃ (add_pos pb pj).le hbj g₂
    rw [jump_ok] at c₁
    rw [rd_min,sep_ok,sep_ok] at c₂
    rw [rd_add,rd_add,rd_add]
    unfold ForceFrame.deducted
    dsimp only [frame]
    linarith only [c₁,c₂,c₃,eps]
  have d₂ : (frame k Z h h').added ≤ rd (contactUp t Z.gap.hi
      (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (Z.gap.lo-2097152000) +
      (farUp t k.q₁ (sep Z.gap.lo k.gl)+farUp t k.q₂ (sep Z.gap.lo k.gl+8808038400) +
        farUp t k.q₃ (sep Z.gap.lo k.gr))+1) := by
    have c₁ := contact_ok (d:=Z.gap.lo-2097152000) ok g₃ (add_pos pB pJ).le hBJ (by
      rw [rd_sub,rd_one];linarith only [g₂])
    have n₁ : 0 ≤ priorRatio (rd k.c.hi-rd Z.left.lo-rd k.K) (rd k.c.hi-rd Z.left.lo) := by
      have wide : leftN s.ht a < a := (leftN_spec s.ht a).2.1
      have hK : 0 ≤ rd k.K := by linarith only [wide,kn.width]
      exact div_nonneg (sub_nonneg.mpr (tail_anti (by linarith only [hK]))) (Q _).le
    have c₂ := far_ok (q:=k.q₁) (D:=sep Z.gap.lo k.gl) (R:=priorRatio (rd k.c.hi-rd Z.left.lo-rd k.K)
      (rd k.c.hi-rd Z.left.lo)*(1+big h'.s h'.n h'.w)) ok ((Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB₃) n₁)).trans (num.far _ (rd_mono L₀))) (sl _)
    have c₃ := far_ok (q:=k.q₂) (D:=sep Z.gap.lo k.gl+8808038400) ok num.top (by
      rw [rd_add];linarith only [sl k.gl,show (0:ℝ) ≤ rd 8808038400 by norm_num [rd]])
    have c₄ := far_ok (q:=k.q₃) (D:=sep Z.gap.lo k.gr) (R:=big h'.s h'.n h'.w*
      ratioQ (rd k.c.lo) (rd k.c.lo+rd Z.right.lo)) ok ((Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hB₃ (div_pos (Q _) (Q _)).le)).trans (num.next _ (rd_mono R₀))) (sl _)
    rw [rd_add,show rd 8808038400=4.2 by norm_num [rd],sep_ok] at c₃
    rw [sep_ok] at c₂ c₄
    rw [rd_sub,rd_one] at c₁
    have c₅ := add_le_add (add_le_add c₁ (add_le_add (add_le_add c₂ c₃) c₄)) eps
    rw [rd_add,rd_add (contactUp _ _ _ _),rd_add (_+_) (farUp _ k.q₃ _),rd_add (farUp _ k.q₁ _)]
    exact c₅
  constructor
  · change rd (forceLo t k Z h h') ≤ _
    unfold forceLo
    rw [rd_sub]
    refine le_trans ?_ main.1
    exact sub_le_sub m₁ d₁
  change _ ≤ rd (forceHi t k Z h')
  unfold forceHi
  rw [rd_add]
  exact main.2.trans (add_le_add m₂ d₂)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end
