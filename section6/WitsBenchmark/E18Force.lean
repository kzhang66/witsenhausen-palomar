/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Shape

@[expose] public section

/-! Claim E.18. The force with a complex phase and a truncated observation line. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Shape
variable {m : ℕ} (S : Shape m) {U : Set ℂ} {B : ℝ}

def slopeK (e t : ℂ) : ℂ := e*(1+e*t/2)*bell t
def costK (e t : ℂ) : ℂ := e^2*bell t

/-- Cell part and cut part of the force at one observation. -/
def cellRow (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ :=
  S.dens i x z*(2*S.ell i x z)*slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def cutRow (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ :=
  costK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def cutMass (k : Fin m) (x : ℂ) : ℂ :=
  (rootTwo:ℂ)/5*Complex.exp (-(S.input k.castSucc x 1^2/50))
def line (x : ℂ) (y : ℝ) : ℂ :=
  (∑ i, ∫ z in (-1:ℝ)..1, S.cellRow i x y z) +
    ∑ k : Fin m, S.cutMass k x*S.speed k x*(S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))

/-- Quadratic effort part of the force. -/
def gapC (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ := S.signal i x z-(S.input i x z-S.shift x)
def effort (x : ℂ) : ℂ :=
  (∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) +
    ∑ k : Fin m, S.cutMass k x*S.speed k x*
      (0.04*S.gapC k.castSucc x 1^2-0.04*S.gapC k.succ x (-1)^2)

/-- The truncated force. -/
def force (B : ℝ) (x : ℂ) : ℂ := S.effort x+∫ y in (-B)..B, S.line x y

variable {S}

section holo
variable {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} {f g : ℂ → P → ℂ}

theorem slopeK_holo (hf : Holo V f) (hg : Holo V g) :
    Holo V (fun x p => slopeK (f x p) (g x p)) := by
  refine ((hf.mul ((Holo.const 1).add ((hf.mul hg).mul (Holo.const (2:ℂ)⁻¹)))).mul
    (bell_holo hg)).congr fun x p _ => ?_
  rw [slopeK,div_eq_mul_inv]

theorem costK_holo (hf : Holo V f) (hg : Holo V g) :
    Holo V (fun x p => costK (f x p) (g x p)) := (hf.pow 2).mul (bell_holo hg)
end holo

theorem Good.fit_lift (h : S.Good U B) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.fit x p.1) :=
  h.fit_holo.comp (u := (Prod.fst : ℝ × ℝ → ℝ)) continuous_fst

theorem Good.obs (_ : S.Good U B) : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
    (fun _ p => ((p.1:ℝ):ℂ)) :=
  Holo.param (Complex.continuous_ofReal.comp continuous_fst)

theorem Good.cellRow_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.cellRow i x p.1 p.2) :=
  ((h.lift (h.dens_holo i)).mul ((Holo.const 2).mul (h.lift (h.holoE i)))).mul
    (slopeK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i))))

theorem Good.cutRow_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.cutRow i x p.1 p.2) :=
  costK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i)))

theorem Good.cutRow_at (h : S.Good U B) (i : Fin (m+1)) (z : ℝ) :
    Holo (region U B) (fun x y => S.cutRow i x y z) :=
  (h.cutRow_holo i).comp (u := fun y : ℝ => (y,z)) (by fun_prop)

theorem Good.at_point (_ : S.Good U B) {f : ℂ → ℝ → ℂ}
    (hf : Holo (U ×ˢ (univ : Set ℝ)) f) (z : ℝ) : DifferentiableOn ℂ (fun x => f x z) U :=
  (hf.2 z).mono fun _ hx => ⟨hx,mem_univ _⟩

theorem Good.cutMass_diff (h : S.Good U B) (k : Fin m) : DifferentiableOn ℂ (S.cutMass k) U :=
  (((h.at_point (h.holoX k.castSucc) 1).pow 2).div_const 50).neg.cexp.const_mul _

theorem Good.line_holo (h : S.Good U B) : Holo (region U B) S.line := by
  refine Holo.add (Holo.sum fun i _ => Holo.integral (region_open h.isOpen B)
    (h.cellRow_holo i) (-1) 1) (Holo.sum fun k _ => ?_)
  have h₁ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
      Holo (region U B) (fun x _ => f x) := h.flat hf fun _ hq => hq.1
  exact ((h₁ (h.cutMass_diff k)).mul (h₁ (h.holoV k))).mul
    ((h.cutRow_at _ 1).sub (h.cutRow_at _ (-1)))

theorem Good.effort_diff (h : S.Good U B) : DifferentiableOn ℂ S.effort U := by
  have hp : IsOpen {q : ℂ × Unit | q.1 ∈ U} := h.isOpen.preimage continuous_fst
  have up {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) :
      Holo {q : ℂ × (Unit × ℝ) | (q.1,q.2.1) ∈ {q : ℂ × Unit | q.1 ∈ U}}
        (fun x p => f x p.2) :=
    (hf.comp (u := (Prod.snd : Unit × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq,mem_univ _⟩
  have hg (i) : Holo (U ×ˢ (univ : Set ℝ)) (S.gapC i) :=
    (h.holoR i).sub ((h.holoX i).sub (h.flat h.holoS fun _ hq => hq.1))
  have h₁ (i) : DifferentiableOn ℂ
      (fun x => ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) U :=
    (Holo.integral hp (F := fun x p => S.dens i x p.2*(2*S.ell i x p.2)*(0.04*S.gapC i x p.2))
      (((up (h.dens_holo i)).mul ((Holo.const 2).mul (up (h.holoE i)))).mul
        ((Holo.const 0.04).mul (up (hg i)))) (-1) 1).2 ()
  refine (DifferentiableOn.fun_sum fun i _ => h₁ i).add (DifferentiableOn.fun_sum fun k _ => ?_)
  exact ((h.cutMass_diff k).mul (h.holoV k)).mul
    ((((h.at_point (hg _) 1).pow 2).const_mul _).sub (((h.at_point (hg _) (-1)).pow 2).const_mul _))

theorem Good.force_diff (h : S.Good U B) : DifferentiableOn ℂ (S.force B) U := by
  refine h.effort_diff.add fun x hx => DifferentiableAt.differentiableWithinAt ?_
  have hs (y : ℝ) (hy : y ∈ uIcc (-B) B) (x) (hx : x ∈ U) : (x,y) ∈ region U B := by
    rw [uIcc_of_le (by linarith [h.low])] at hy
    exact ⟨hx,Or.inl (lt_of_le_of_lt (abs_le.mpr hy) (by linarith))⟩
  refine holo_integral_at h.isOpen (h.line_holo.1.mono fun q hq => hs q.2 hq.2 q.1 hq.1)
    (fun y hy => (h.line_holo.2 y).mono fun x hx => hs y hy x hx) hx

/-! Bounds. -/

theorem bell_norm (z : ℂ) : ‖bell z‖ = rootTwo*Real.exp (-(z.re^2/2)+z.im^2/2) := by
  rw [bell,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,Complex.norm_exp]
  congr 2
  rw [Complex.neg_re,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,Complex.mul_re]
  ring

theorem small_exp {t : ℝ} (ht : t ≤ 0.001) : Real.exp t ≤ 1.002 := by
  refine (Real.exp_le_exp.mpr ht).trans ?_
  have h := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.001 by norm_num) (by norm_num)
  exact h.trans (by norm_num)

theorem Good.dens_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.dens i x z‖ ≤ 0.51 := by
  have he : ‖Complex.exp (-(S.input i x z^2/50))‖ ≤ 1.002 := by
    rw [Complex.norm_exp]
    apply small_exp
    rw [Complex.neg_re,show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,
      Complex.mul_re]
    have h₁ : (S.input i x z).im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact h.inputIm i x hx z hz)
    nlinarith only [h₁,sq_nonneg (S.input i x z).re]
  rw [dens,norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,
    Complex.norm_ofNat]
  have h₂ := mul_le_mul root_upper he (norm_nonneg _) (by norm_num)
  refine (mul_le_mul (div_le_div_of_nonneg_right (h.lengthUp i x hx) (by norm_num)) h₂
    (mul_nonneg root_pos.le (norm_nonneg _)) (by norm_num)).trans (by norm_num)

theorem Good.cutMass_bound (h : S.Good U B) (k : Fin m) {x : ℂ} (hx : x ∈ U) :
    ‖S.cutMass k x‖ ≤ 0.081 := by
  have hz : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have he : ‖Complex.exp (-(S.input k.castSucc x 1^2/50))‖ ≤ 1.002 := by
    rw [Complex.norm_exp]
    apply small_exp
    rw [Complex.neg_re,show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,
      Complex.mul_re]
    have h₁ : (S.input k.castSucc x 1).im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact h.inputIm _ x hx 1 hz)
    nlinarith only [h₁,sq_nonneg (S.input k.castSucc x 1).re]
  rw [cutMass,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,
    Complex.norm_ofNat]
  refine (mul_le_mul (div_le_div_of_nonneg_right root_upper (by norm_num)) he (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem Good.signal_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.signal i x z‖ ≤ 46.03 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith only [h.signalRe i x hx z hz,h.signalIm i x hx z hz]

theorem Good.error_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} {y : ℝ}
    (hx : (x,y) ∈ region U B) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖S.signal i x z-S.fit x y‖ ≤ 201 := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [h.signal_bound i hx.1 hz,h.fit_bound hx]

theorem Good.distance (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (y : ℝ)
    (hx : x ∈ U) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖(y:ℂ)-S.signal i x z‖ ≤ |y|+46.03 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [h.signal_bound i hx hz]

theorem slopeK_bound {e t : ℂ} {a β : ℝ} (he : ‖e‖ ≤ 201) (ht : ‖t‖ ≤ a)
    (hβ : ‖bell t‖ ≤ β) : ‖slopeK e t‖ ≤ 201*(1+201*a/2)*β := by
  have ha : 0 ≤ a := (norm_nonneg t).trans ht
  rw [slopeK,norm_mul,norm_mul]
  have h₁ : ‖1+e*t/2‖ ≤ 1+201*a/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul he ht (norm_nonneg _) (by norm_num)]
  exact mul_le_mul (mul_le_mul he h₁ (norm_nonneg _) (by norm_num)) hβ (norm_nonneg _)
    (by positivity)

theorem costK_bound {e t : ℂ} {β : ℝ} (he : ‖e‖ ≤ 201) (hβ : ‖bell t‖ ≤ β) :
    ‖costK e t‖ ≤ 201^2*β := by
  rw [costK,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 2) hβ (norm_nonneg _) (by norm_num)

/-- One observation contributes at most a polynomial times the largest density. -/
theorem Good.line_bound (h : S.Good U B) {x : ℂ} {y β : ℝ} (hx : (x,y) ∈ region U B)
    (hβ : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖bell (y-S.signal i x z)‖ ≤ β) :
    ‖S.line x y‖ ≤ 7e6*(|y|+47)*β := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have hy := abs_nonneg y
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hb : 0 ≤ β := (norm_nonneg _).trans (hβ 0 1 h1)
  have h₁ : ‖∑ i, ∫ z in (-1:ℝ)..1, S.cellRow i x y z‖ ≤
      ((m+1:ℕ):ℝ)*(2*(0.51*20*(201*(1+201*(|y|+46.03)/2)*β))) := by
    refine cells_bound fun i z hz => ?_
    rw [cellRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    refine mul_le_mul (mul_le_mul (h.dens_bound i hx.1 hz) ?_ (by positivity) (by norm_num))
      (slopeK_bound (h.error_bound i hx hz) (h.distance i y hx.1 hz) (hβ i z hz))
      (norm_nonneg _) (by norm_num)
    linarith only [h.ellUp i x hx.1 z hz]
  have h₂ : ‖∑ k : Fin m, S.cutMass k x*S.speed k x*
      (S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))‖ ≤ m*(0.081*10*(2*(201^2*β))) := by
    refine cut_bound fun k => ?_
    rw [norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (h.cutMass_bound k hx.1) (h.speedUp k x hx.1) (norm_nonneg _)
      (by norm_num)) ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    have ha := costK_bound (h.error_bound k.castSucc hx h1) (hβ k.castSucc 1 h1)
    have hc := costK_bound (h.error_bound k.succ hx h2) (hβ k.succ (-1) h2)
    unfold cutRow
    linarith only [ha,hc]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 2*(0.51*20*(201*(1+201*(|y|+46.03)/2)*β)) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 0.081*10*(2*(201^2*β)) by positivity)
  refine (add_le_add h₃ h₄).trans ?_
  have h₅ := mul_nonneg hy hb
  linarith only [h₅,hb]

theorem Good.bell_flat (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (y : ℝ) (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖bell (y-S.signal i x z)‖ ≤ 0.401 := by
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₁ : (S.signal i x z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i x hx z hz)
  have he : Real.exp (-((y-(S.signal i x z).re)^2/2)+(S.signal i x z).im^2/2) ≤ 1.002 :=
    small_exp (by nlinarith only [h₁,sq_nonneg (y-(S.signal i x z).re)])
  exact (mul_le_mul root_upper he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem Good.gap_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.gapC i x z‖ ≤ 102 := by
  have h₁ : ‖S.input i x z‖ ≤ 50.1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith only [h.inputRe i x hx z hz,h.inputIm i x hx z hz]
  refine (norm_sub_le _ _).trans ?_
  have h₂ := norm_sub_le (S.input i x z) (S.shift x)
  linarith only [h.signal_bound i hx hz,h₁,h₂,h.shiftUp x hx]

theorem Good.effort_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.effort x‖ ≤ 1e6 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h₁ : ‖∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)‖ ≤
      ((m+1:ℕ):ℝ)*(2*(0.51*20*(0.04*102))) := by
    refine cells_bound fun i z hz => ?_
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,
      show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
    exact mul_le_mul (mul_le_mul (h.dens_bound i hx hz)
      (by linarith only [h.ellUp i x hx z hz]) (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left (h.gap_bound i hx hz) (by norm_num)) (by positivity) (by norm_num)
  have h₂ : ‖∑ k : Fin m, S.cutMass k x*S.speed k x*
      (0.04*S.gapC k.castSucc x 1^2-0.04*S.gapC k.succ x (-1)^2)‖ ≤
      m*(0.081*10*(2*(0.04*102^2))) := by
    refine cut_bound fun k => ?_
    rw [norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (h.cutMass_bound k hx) (h.speedUp k x hx) (norm_nonneg _)
      (by norm_num)) ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,norm_pow,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
    have ha := pow_le_pow_left₀ (norm_nonneg _) (h.gap_bound k.castSucc hx h1) 2
    have hc := pow_le_pow_left₀ (norm_nonneg _) (h.gap_bound k.succ hx h2) 2
    linarith only [ha,hc]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  norm_num at hn ⊢
  linarith only [hn,hm]

/-- The truncated complex force is small compared with the allowance 1e15. -/
theorem Good.force_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.force B x‖ ≤ 1e12 := by
  have hB := h.high
  have h0 := h.low
  have h₁ : ‖∫ y in (-B)..B, S.line x y‖ ≤ 7e6*107*0.401*|B-(-B)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le (by linarith only [h0])] at hy
    have hy' : |y| ≤ B := abs_le.mpr ⟨hy.1.le,hy.2⟩
    have hr : (x,y) ∈ region U B := ⟨hx,Or.inl (by simp only; linarith only [hy'])⟩
    refine (h.line_bound hr fun i z hz => h.bell_flat i y hx hz).trans ?_
    linarith only [hy',hB]
  rw [abs_of_nonneg (by linarith only [h0])] at h₁
  refine (norm_add_le _ _).trans ((add_le_add (h.effort_bound hx) h₁).trans ?_)
  linarith only [hB]

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
