/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Sector
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Claim E.18. One family of cells with a complex phase. The posterior has a
nonzero denominator on the whole phase region for every retained observation, and
for every observation on a thin neighborhood of the real phases. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

def rootTwo : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem root_pos : 0 < rootTwo := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem root_upper : rootTwo ≤ 0.4 := by
  have h : (2.5:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [Real.pi_gt_d2]
  unfold rootTwo
  rw [inv_le_comm₀ (by linarith only [h]) (by norm_num)]
  exact le_trans (by norm_num) h

/-- Complex data of a trial: inputs, signals and signal velocities on each cell,
cell lengths, the translation, and the velocities of the interior cuts. -/
structure Shape (m : ℕ) where
  input : Fin (m+1) → ℂ → ℝ → ℂ
  signal : Fin (m+1) → ℂ → ℝ → ℂ
  ell : Fin (m+1) → ℂ → ℝ → ℂ
  length : Fin (m+1) → ℂ → ℂ
  shift : ℂ → ℂ
  speed : Fin m → ℂ → ℂ

variable {m : ℕ}

/-- The geometric facts on an open set of complex phases. -/
structure Shape.Good (S : Shape m) (U : Set ℂ) (B : ℝ) : Prop where
  isOpen : IsOpen U
  size : m+1 ≤ 14
  holoX : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.input i)
  holoR : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.signal i)
  holoE : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.ell i)
  holoL : ∀ i, DifferentiableOn ℂ (S.length i) U
  holoS : DifferentiableOn ℂ S.shift U
  holoV : ∀ i, DifferentiableOn ℂ (S.speed i) U
  inputRe : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.input i x z).re| ≤ 50
  inputIm : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.input i x z).im| ≤ 0.1
  signalRe : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).re| ≤ 46
  signalIm : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).im| ≤ 0.03
  signalNear : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).im| ≤ 0.7*|x.im|
  lengthRe : ∀ i, ∀ x ∈ U, 3.4 ≤ (S.length i x).re
  lengthIm : ∀ i, ∀ x ∈ U, |(S.length i x).im| ≤ 0.1
  lengthUp : ∀ i, ∀ x ∈ U, ‖S.length i x‖ ≤ 12.6
  ellUp : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, ‖S.ell i x z‖ ≤ 10
  shiftUp : ∀ x ∈ U, ‖S.shift x‖ ≤ 5
  speedUp : ∀ i, ∀ x ∈ U, ‖S.speed i x‖ ≤ 10
  high : B ≤ 60
  low : 0 ≤ B
  cover : ∀ y : ℝ, |y| ≤ B+1/20 → ∃ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1,
    |y-(S.signal i x z).re| ≤ 17

/-- Phases and observations at which the complex posterior is controlled. -/
def region (U : Set ℂ) (B : ℝ) : Set (ℂ × ℝ) :=
  {q | q.1 ∈ U ∧ (|q.2| < B+1/20 ∨ |q.1.im| * (|q.2|+46) < 1/2)}

theorem region_open {U : Set ℂ} (hU : IsOpen U) (B : ℝ) : IsOpen (region U B) := by
  refine IsOpen.inter (hU.preimage continuous_fst)
    (IsOpen.union (?_ : IsOpen {q : ℂ × ℝ | |q.2| < B+1/20}) (?_ : IsOpen {q : ℂ × ℝ | |q.1.im| * (|q.2|+46) < 1/2}))
  · exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  exact isOpen_lt ((continuous_abs.comp (Complex.continuous_im.comp continuous_fst)).mul
    ((continuous_abs.comp continuous_snd).add continuous_const)) continuous_const

namespace Shape
variable (S : Shape m)

def bell (z : ℂ) : ℂ := (rootTwo:ℂ)*Complex.exp (-(z^2/2))
def dens (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  S.length i x/10*((rootTwo:ℂ)*Complex.exp (-(S.input i x z^2/50)))
def weight (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ := S.dens i x z*bell (y-S.signal i x z)
def total (x : ℂ) (y : ℝ) : ℂ := ∑ i, ∫ z in (-1:ℝ)..1, S.weight i x y z
def moment (x : ℂ) (y : ℝ) : ℂ := ∑ i, ∫ z in (-1:ℝ)..1, S.weight i x y z*S.signal i x z
def fit (x : ℂ) (y : ℝ) : ℂ := S.moment x y/S.total x y

theorem weight_eq (i : Fin (m+1)) (x : ℂ) (y z : ℝ) :
    S.weight i x y z = ((rootTwo^2/10:ℝ):ℂ)*
      (S.length i x*Complex.exp (expo (S.input i x z) (S.signal i x z) y)) := by
  unfold weight dens bell expo
  rw [Complex.exp_add]
  push_cast
  ring

theorem weight_norm (i : Fin (m+1)) (x : ℂ) (y z : ℝ) :
    ‖S.weight i x y z‖ = rootTwo^2/10*
      (‖S.length i x‖*Real.exp (expo (S.input i x z) (S.signal i x z) y).re) := by
  have hp := root_pos
  rw [weight_eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    abs_of_pos (by positivity)]

variable {S} {U : Set ℂ} {B : ℝ}

theorem Good.lift (_ : S.Good U B) {f : ℂ → ℝ → ℂ} (h : Holo (U ×ˢ (univ : Set ℝ)) f) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => f x p.2) :=
  (h.comp (u := (Prod.snd : ℝ × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq.1,mem_univ _⟩

theorem Good.flat (_ : S.Good U B) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f U)
    {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} (hV : ∀ q ∈ V, q.1 ∈ U) :
    Holo V (fun x _ => f x) :=
  ⟨h.continuousOn.comp continuous_fst.continuousOn hV,fun p => h.mono fun x hx => hV (x,p) hx⟩

theorem bell_holo {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} {f : ℂ → P → ℂ}
    (h : Holo V f) : Holo V (fun x p => bell (f x p)) := by
  have h' := ((h.pow 2).mul (Holo.const (2:ℂ)⁻¹)).neg.exp
  refine ((Holo.const (rootTwo:ℂ)).mul h').congr fun x p _ => ?_
  rw [bell,div_eq_mul_inv]

theorem Good.dens_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.dens i) := by
  have h₁ := h.flat (h.holoL i) (V := U ×ˢ (univ : Set ℝ)) (fun q hq => hq.1)
  have h₂ := (((h.holoX i).pow 2).mul (Holo.const (50:ℂ)⁻¹)).neg.exp
  refine ((h₁.mul (Holo.const (10:ℂ)⁻¹)).mul ((Holo.const (rootTwo:ℂ)).mul h₂)).congr
    fun x p _ => ?_
  rw [dens,div_eq_mul_inv,div_eq_mul_inv]

theorem Good.weight_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.weight i x p.1 p.2) := by
  have hy : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
      (fun _ p => ((p.1:ℝ):ℂ)) :=
    Holo.param (Complex.continuous_ofReal.comp continuous_fst)
  exact (h.lift (h.dens_holo i)).mul (bell_holo (hy.sub (h.lift (h.holoR i))))

theorem Good.total_holo (h : S.Good U B) : Holo (region U B) S.total :=
  Holo.sum fun i _ => Holo.integral (region_open h.isOpen B) (h.weight_holo i) (-1) 1

theorem Good.moment_holo (h : S.Good U B) : Holo (region U B) S.moment :=
  Holo.sum fun i _ => Holo.integral (region_open h.isOpen B)
    ((h.weight_holo i).mul (h.lift (h.holoR i))) (-1) 1

theorem Good.weight_cont (h : S.Good U B) {x : ℂ} (hx : x ∈ U) (y : ℝ) (i : Fin (m+1)) :
    Continuous (S.weight i x y) := by
  have h₀ {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) : Continuous (f x) :=
    hf.1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩
  have h₁ := h₀ (h.dens_holo i)
  have h₂ := h₀ (h.holoR i)
  unfold weight bell
  fun_prop

theorem Good.posterior (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    0 < ‖S.total x y‖ ∧
      ‖S.moment x y‖ ≤ 154*‖S.total x y‖ := by
  obtain ⟨hU,hy⟩ := hx
  have hR (i) (z) (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.signal i x z‖ ≤ 46.03 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith only [h.signalRe i x hU z hz,h.signalIm i x hU z hz]
  have hκ₀ : 0 < rootTwo^2/10 := by have := root_pos; positivity
  have hp (i z) := S.weight_norm i x y z
  -- a retained mass and the size of the exceptional weights
  have key : ∃ s κ q : ℝ, 0 ≤ κ ∧ 0 < q ∧ s = 0.6 ∧ 2*((m+1:ℕ):ℝ)*κ ≤ 0.6*q ∧
      (∃ i, ∀ z ∈ Icc (-1:ℝ) 1, q ≤ ‖S.weight i x y z‖) ∧
      ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, |y-(S.signal i x z).re| * |(S.signal i x z).im| ≤ 0.63 ∨
        1.6*‖S.weight i x y z‖ ≤ κ := by
    rcases hy with hy|hy
    · obtain ⟨i₀,hi₀⟩ := h.cover y hy.le
      refine ⟨0.6,rootTwo^2/10*(1.6*(12.6*Real.exp (0.001-21^2/2))),
        rootTwo^2/10*(3.4*Real.exp (-50-17^2/2)),by positivity,by positivity,rfl,?_,
        ⟨i₀,fun z hz => ?_⟩,fun i z hz => ?_⟩
      · have hg := gap_exp
        have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
        have he := Real.exp_pos (0.001-21^2/2)
        have h₁ : 2*((m+1:ℕ):ℝ)*(1.6*(12.6*Real.exp (0.001-21^2/2))) ≤
            0.6*(3.4*Real.exp (-50-17^2/2)) := by
          generalize Real.exp (0.001-21^2/2) = a at he hg ⊢
          generalize Real.exp (-50-17^2/2) = b at hg ⊢
          generalize ((m+1:ℕ):ℝ) = n at hn ⊢
          have h₂ := mul_le_mul_of_nonneg_right hn he.le
          linarith only [h₂,hg,he]
        calc _ = rootTwo^2/10*(2*((m+1:ℕ):ℝ)*(1.6*(12.6*Real.exp (0.001-21^2/2)))) := by ring
          _ ≤ rootTwo^2/10*(0.6*(3.4*Real.exp (-50-17^2/2))) :=
            mul_le_mul_of_nonneg_left h₁ hκ₀.le
          _ = _ := by ring
      · rw [hp]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.exp_pos _).le
          (norm_nonneg _)) hκ₀.le
        · exact (h.lengthRe i₀ x hU).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        exact Real.exp_le_exp.mpr (expo_lower (h.inputRe i₀ x hU z hz) (hi₀ x hU z hz))
      rcases le_or_gt |y-(S.signal i x z).re| 21 with hc|hc
      · left
        exact (mul_le_mul hc (h.signalIm i x hU z hz) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      right
      rw [hp]
      have hs : (21:ℝ)^2 ≤ (y-(S.signal i x z).re)^2 := by
        rw [←sq_abs (y-_)]
        exact pow_le_pow_left₀ (by norm_num) hc.le 2
      have he : Real.exp (expo (S.input i x z) (S.signal i x z) y).re ≤
          Real.exp (0.001-21^2/2) :=
        Real.exp_le_exp.mpr ((expo_upper (h.inputIm i x hU z hz) (h.signalIm i x hU z hz)).trans
          (by linarith only [hs]))
      have h₁ := mul_le_mul (h.lengthUp i x hU) he (Real.exp_pos _).le (by norm_num)
      calc _ = rootTwo^2/10*(1.6*(‖S.length i x‖*
            Real.exp (expo (S.input i x z) (S.signal i x z) y).re)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hκ₀.le
    -- thin neighborhood of the real phases
    let i₀ : Fin (m+1) := 0
    have hc : ContinuousOn (fun z => ‖S.weight i₀ x y z‖) (Icc (-1) 1) :=
      (h.weight_cont hU y i₀).norm.continuousOn
    obtain ⟨z₀,hz₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
    have hq : 0 < ‖S.weight i₀ x y z₀‖ := by
      rw [hp]
      have := h.lengthRe i₀ x hU
      have h' : 0 < ‖S.length i₀ x‖ := by
        linarith only [this,(le_abs_self _).trans (Complex.abs_re_le_norm (S.length i₀ x))]
      exact mul_pos hκ₀ (mul_pos h' (Real.exp_pos _))
    refine ⟨0.6,0,_,le_rfl,hq,rfl,by simp only [mul_zero]; positivity,
      ⟨i₀,fun z hz => hmin hz⟩,fun i z hz => Or.inl ?_⟩
    have h₁ : |y-(S.signal i x z).re| ≤ |y|+46 :=
      (abs_sub _ _).trans (by linarith only [h.signalRe i x hU z hz])
    refine (mul_le_mul h₁ (h.signalNear i x hU z hz) (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hy]
  obtain ⟨s,κ,q,hκ,hq,hs,hg,hi,hpt⟩ := key
  have hc (i) : ContinuousOn (S.weight i x y) (Icc (-1) 1) := (h.weight_cont hU y i).continuousOn
  have hr (i) (z) (hz : z ∈ Icc (-1:ℝ) 1) :
      0.6*‖S.weight i x y z‖-κ ≤ (S.weight i x y z).re := by
    rcases hpt i z hz with hh|hh
    · rw [weight_eq,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hκ₀]
      have := sector_point (h.lengthRe i x hU) (h.lengthIm i x hU)
        (expo_angle (h.inputRe i x hU z hz) (h.inputIm i x hU z hz) hh)
      have := mul_le_mul_of_nonneg_left this hκ₀.le
      linarith only [this,hκ]
    have := (abs_le.mp (Complex.abs_re_le_norm (S.weight i x y z))).1
    linarith only [this,hh]
  have h₁ := sector_lower hc (by norm_num : (0:ℝ) ≤ 0.6) hq.le hr hi (by exact_mod_cast hg)
  have h₂ := mean_upper (R := fun i z => S.signal i x z) hc (fun i z hz => hR i z hz)
  constructor
  · unfold total
    linarith only [h₁.1,h₁.2,hq]
  unfold total moment
  linarith only [h₁.1,h₂,h₁.2,hq]

theorem Good.total_ne (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    S.total x y ≠ 0 := norm_pos_iff.mp (h.posterior hx).1

theorem Good.fit_bound (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    ‖S.fit x y‖ ≤ 154 := by
  rw [fit,norm_div,div_le_iff₀ (h.posterior hx).1]
  exact (h.posterior hx).2

theorem Good.fit_holo (h : S.Good U B) : Holo (region U B) S.fit :=
  h.moment_holo.div h.total_holo fun _ _ hq => h.total_ne hq

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
