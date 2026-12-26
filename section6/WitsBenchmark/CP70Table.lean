/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP69Pruning
public import WitsBenchmark.V14OuterSlope

@[expose] public section

-- V14NewGramAbstractChangedRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {Q : Fin (m+1) → ℝ} {l u : ℝ}

theorem detector (s t : ℂ) (y u : ℝ) (q : Bool) :
    ‖testFactor q s y u - testFactor q t y u‖ ≤ ‖s-t‖*(1+|y-u|) := by
  cases q
  · simp only [testFactor,Bool.false_eq_true,if_false,sub_sub_sub_cancel_left,norm_sub_rev t s]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [abs_nonneg (y-u)])
  simp only [testFactor,if_true,add_sub_add_left_eq_sub,←sub_mul,sub_sub_sub_cancel_left]
  rw [norm_mul,norm_sub_rev t s,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem endpoint_change {s t : ℂ} (hs : ‖s‖ ≤ 45.4) (ht : ‖t‖ ≤ 45.4)
    (hu : |u| ≤ 45.4) (y : ℝ) :
    ‖endpointFactor s y u - endpointFactor t y u‖ ≤ ‖s-t‖*(100*(1+|y-u|)) := by
  have hu' : ‖(u:ℂ)‖ ≤ 45.4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have he : ‖((u:ℂ)-s)+((u:ℂ)-t)‖ ≤ 182 :=
    (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hu' hs))
      ((norm_sub_le _ _).trans (add_le_add hu' ht))).trans (by norm_num))
  rw [show endpointFactor s y u - endpointFactor t y u =
    (t-s)*(1+(((u:ℂ)-s)+((u:ℂ)-t))*((y:ℂ)-u)/2) by unfold endpointFactor;ring]
  rw [norm_mul,norm_sub_rev t s]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (y-u)),abs_nonneg (y-u)]

theorem phi_real_norm (y u : ℝ) : ‖complexPhi ((y:ℂ)-u)‖ = gauss (y-u) := by
  rw [←Complex.ofReal_sub,real_phi,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_positive _)]

theorem Frame.gradient_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4) :
    ‖gradient p C a r true u y - gradient p C a r false u y‖ ≤
      5e-11 * Logistic.profile (y-u) := by
  rw [gradient,gradient,←sub_mul,norm_mul,phi_real_norm]
  refine (mul_le_mul_of_nonneg_right (endpoint_change (h.precise_mean hy true)
    (h.precise_mean hy false) hu y) (bell_positive _).le).trans ?_
  have he : ‖mean p C a r y true - mean p C a r y false‖ * 100 ≤
      5e-11 * Real.exp (0.004 * |y-u|) := by
    linarith only [h.mean_error g hm hy,Real.one_le_exp_iff.mpr
      (by positivity : (0:ℝ) ≤ 0.004*|y-u|)]
  unfold Logistic.profile
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 1+|y-u|))
      (bell_positive (y-u)).le).trans_eq (by ring))
  exact le_of_eq (by ring)

theorem Frame.product_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) (q : Bool) (hu : |u| ≤ 45.4) :
    ‖product p C a r true k Q l i q u y - product p C a r false k Q l i q u y‖ ≤
      5e-11 * Logistic.profile (y-u) := by
  let R := fun d => relative p C a r y d k Q l i
  let D := fun d => testFactor q (mean p C a r y d) y u
  let P := complexPhi ((y:ℂ)-u)
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hz : |(y:ℂ).im| ≤ 0.083 := by norm_num
  have hs : ‖R false‖ ≤ 1e14*Real.exp (0.004*|y-u|) :=
    h.relative_size hm hz false k hq hp (by linarith only [hl]) i hu
  have ht : ‖R true - R false‖ ≤ 1e-13*Real.exp (0.004*|y-u|) :=
    (h.relative_change g hm hy k hq hl i).le.trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by positivity)))
  have hd : ‖D true‖ ≤ 256*(1+|y-u|) := factors
    ((h.precise_mean hy true).trans (by norm_num)) hz hu q
  have he : ‖D true-D false‖ ≤ 1e-25*(1+|y-u|) := (detector _ _ y u q).trans
    (mul_le_mul_of_nonneg_right (h.mean_error g hm hy).le (by positivity))
  have hi : ‖P‖ = gauss (y-u) := phi_real_norm _ _
  have hn := bell_positive (y-u)
  change ‖D true * P * R true - D false * P * R false‖ ≤ _
  rw [show D true * P * R true - D false * P * R false =
    D true * P * (R true - R false) + (D true-D false) * P * R false by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,hi]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hd hn.le) ht (norm_nonneg _)
    (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_right he hn.le) hs (norm_nonneg _)
    (by positivity))).trans ?_
  have hh := (Logistic.profile_pos (y-u)).le
  unfold Logistic.profile at hh ⊢
  linarith only [hh]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractOnGrid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}


theorem retained (hH : 125 ≤ (H:ℝ)) (hi : i ∈ mesh H) :
    |place H i| ≤ 57 := by
  have h₀ : 0 < (H:ℝ) := by linarith only [hH]
  rw [mesh,Finset.mem_Icc] at hi
  rw [place,abs_div,abs_of_pos h₀,div_le_iff₀ h₀,abs_le]
  exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

variable [NeZero n]

theorem Admissible.inside_real (h : Admissible b e) (hH : 125 ≤ (H:ℝ))
    (hi : i ∈ mesh H) : |realY b e (place H i)| ≤ 57.45 := by
  have he := h.shift (by norm_num : |(0:ℝ)| ≤ 0.070) (place H i)
  rw [zero] at he
  linarith only [he,retained hH hi,
    abs_sub_abs_le_abs_sub (realY b e (place H i)) (place H i)]

theorem Admissible.replace (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) {u : ℝ}
    {F : ℂ → ℂ} {f : ℝ → ℝ}
    (he : ∀ y : ℝ, |y| ≤ 57.45 → ‖F y - (f y:ℂ)‖ ≤ 5e-11 * profile (y-u)) :
    |observation (sample b e (fun y => (F y).re)) H - observation (sample b e f) H| < 3e-10 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hs := h.observation_profile hH u
  refine lt_of_le_of_lt ?_
    ((mul_lt_mul_of_pos_left hs (by norm_num : (0:ℝ) < 5e-11)).trans_eq (by norm_num))
  rw [observation,observation,observation,←sub_div,abs_div,abs_of_pos hp,
    ←Finset.sum_sub_distrib,←mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) hp.le
  intro i hi
  have hj : 0 < (jac b e (place H i)).re := by
    have hh := (h.progress (by norm_num : |(0:ℝ)| ≤ 0.070) (place H i)).1
    simp only [speed,line,Complex.ofReal_zero,zero_mul,add_zero] at hh
    linarith only [hh]
  have hh := (Complex.abs_re_le_norm _).trans (he _ (h.inside_real hH hi))
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  rw [sample,sample,sample,←mul_sub,abs_mul,abs_of_pos hj,mul_left_comm (5e-11:ℝ)]
  exact mul_le_mul_of_nonneg_left hh hj.le

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractReplacement
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ}

def Replaced (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (F : ℂ → ℂ) (f : ℝ → ℝ) :=
  |observation (sample b e (fun y => (F y).re)) H - ∫ y, f y| < 2.03e-8

def ReplacedRows (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Replaced b e H (gradient p C a r true (val (C i) a x-r))
      (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool),
      Replaced b e H (product p C a r true (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))
        (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem replace_test (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Accurate b e r H f)
    (he : ∀ y : ℝ, |y| ≤ 57.45 → ‖F y - (f (y+r):ℂ)‖ ≤ 5e-11 * profile (y-u)) :
    Replaced b e H F f := by
  have hs := h.replace hH (f:=fun y => f (y+r)) he
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hs ht).trans_eq (by norm_num))

theorem Frame.replace_rows (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hj : V13.Flow.Joined C) (hb : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Tests p C a r sel A l b e H)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 1.7e-8 ≤ l j) :
    ReplacedRows p C a r sel A l b e H := by
  intro t hw i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t hw x hx a h.time).1.le
  obtain ⟨hs,hp⟩ := ht t hw i x hx
  refine ⟨replace_test hb hH hs (u:=val (C i) a x-r) ?_,?_⟩
  · intro y hy
    rw [←h.gradient_real]
    exact h.gradient_change g hm hy hu
  intro j q
  apply replace_test hb hH (hp j q) (u:=val (C i) a x-r)
  intro y hy
  rw [←h.product_real hj]
  exact h.product_change g hm hy (sel j) (Q:=fun k => A k j) (fun k => hA k j) (hl j) i q hu

theorem replace12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 := by
  exact (frame12 hp hl hr k hv ha).replace_rows (graph12 hl hr k hv ha) (by decide)
    (short_grid hl hr k hv.cap).join g (by norm_num) (actual12 hp hl hr k hv ha g)
    (coeff12 k) (fun j => (le_trans (by norm_num) (sharp12 k j)))

theorem replaceWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 := by
  exact (frameWide hp hθ hv ha).replace_rows (graphWide hθ hv ha) (by decide)
    (wide_grid hθ hv.cap).join g (by norm_num) (actualWide hp hθ k hv ha g)
    (coeffWide k) (sharpWide k)

theorem replaceLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 := by
  exact (frameLocal hp hθ hv ha).replace_rows (graphLocal hθ hv ha) (by decide)
    (local_grid hθ hv.cap).join g (by norm_num) (actualLocal hp hθ hv ha g)
    coeffLocal sharpLocal

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractMasked
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def keptTest (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) (Q : Fin (m+1) → ℝ)
    (l : ℝ) (i : Fin (m+1)) (q : Bool) (u : ℝ) :=
  mask (K i) (testFactor q (partialMean p C a r y K) y u * complexPhi ((y:ℂ)-u) *
    keptRelative p C a r y K k Q l i)

def keptGradient (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) (u : ℝ) :=
  mask (K i) (endpointFactor (partialMean p C a r y K) y u * complexPhi ((y:ℂ)-u))

theorem Frame.kept_mean (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) : ‖partialMean p C a r y K‖ ≤ 46 := by
  have he := norm_sub_norm_le (partialMean p C a r y K) (mean p C a r y true)
  rw [norm_sub_rev] at he
  linarith only [he,h.partial_mean hm hy hd,h.precise_mean hy true]

theorem test_diff {s t : ℂ} (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4) (q : Bool)
    (hd : ‖s-t‖ ≤ 1e-42) :
    ‖testFactor q s y u - testFactor q t y u‖ ≤ 1.04e-40 := by
  have he := (abs_sub y u).trans (add_le_add hy hu)
  refine (detector _ _ y u q).trans ?_
  exact (mul_le_mul hd (add_le_add le_rfl he) (by positivity) (by norm_num)).trans (by norm_num)

theorem phi_le_one (y u : ℝ) : ‖complexPhi ((y:ℂ)-u)‖ ≤ 1 := by
  rw [phi_real_norm,gauss]
  exact mul_le_one₀ (by unfold unitFactor;linarith only [Gap.Lift.normal_high]) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg (y-u)]))

theorem Frame.real_column (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1) (hl : 1.7e-8 ≤ l)
    (i : Fin (m+1)) (hu : |u| ≤ 45.4) :
    ‖relative p C a r y true k Q l i‖ ≤ 2e14 := by
  have he := (abs_sub y u).trans (add_le_add hy hu)
  have hp : Real.exp (0.004*|y-u|) ≤ 2 := by
    refine (Real.exp_le_exp.mpr (by linarith only [he] : 0.004*|y-u| ≤ 0.45)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hs : ‖relative p C a r y true k Q l i‖ ≤ 1e14*Real.exp (0.004*|y-u|) :=
    h.relative_size hm (by norm_num) true k hq (by linarith only [hl]) (by linarith only [hl]) i hu
  linarith only [hs,hp]

theorem Frame.kept_test (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1) (hl : 1.7e-8 ≤ l)
    (i : Fin (m+1)) (q : Bool) (hu : |u| ≤ 45.4) (hu' : K i = false → 26.3 ≤ |y-u|) :
    ‖product p C a r true k Q l i q u y - keptTest p C a r y K k Q l i q u‖ ≤ 1e-24 := by
  let R := relative p C a r y true k Q l i
  let W := keptRelative p C a r y K k Q l i
  let D := testFactor q (mean p C a r y true) y u
  let T := testFactor q (partialMean p C a r y K) y u
  let P := complexPhi ((y:ℂ)-u)
  have hp : ‖P‖ ≤ 1 := phi_le_one _ _
  have hs : ‖R‖ ≤ 2e14 := h.real_column hm hy k hq hl i hu
  have hv {s : ℂ} (hh : ‖s‖ ≤ 46) : ‖testFactor q s y u‖ ≤ 27000 := by
    have hz : |(y:ℂ).im| ≤ 0.083 := by norm_num
    refine (factors (hh.trans (by norm_num)) hz hu q).trans ?_
    rw [Complex.ofReal_re]
    linarith only [(abs_sub y u).trans (add_le_add hy hu)]
  change ‖D * P * R - mask (K i) (T * P * W)‖ ≤ _
  cases hi : K i with
  | false =>
    have hh : ‖P‖ ≤ 1e-145 := (phi_real_norm y u).trans_le (gaussian_drop (hu' hi)).2.le
    have ht : ‖D‖ ≤ 27000 := hv ((h.precise_mean hy true).trans (by norm_num))
    simp only [mask,Bool.false_eq_true,if_false,sub_zero,norm_mul]
    exact (mul_le_mul (mul_le_mul ht hh (norm_nonneg _) (by norm_num))
      hs (norm_nonneg _) (by norm_num)).trans (by norm_num)
  | true =>
    have ht : ‖T‖ ≤ 27000 := hv (h.kept_mean hm hy hd)
    have he : ‖D-T‖ ≤ 1.04e-40 := test_diff hy hu q (h.partial_mean hm hy hd).le
    have hw : ‖R-W‖ ≤ 1e-30 := (h.kept_relative hm hy hd k hq hl i).le
    rw [mask,if_pos rfl,show D*P*R-T*P*W = T*P*(R-W)+(D-T)*P*R by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact (add_le_add (mul_le_mul (mul_le_mul ht hp (norm_nonneg _) (by norm_num))
      hw (norm_nonneg _) (by norm_num)) (mul_le_mul
        (mul_le_mul he hp (norm_nonneg _) (by norm_num)) hs (norm_nonneg _) (by norm_num))).trans
          (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractLost
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


theorem endpoint_diff {s t : ℂ} (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4)
    (hs : ‖s‖ ≤ 46) (ht : ‖t‖ ≤ 46) (hd : ‖s-t‖ ≤ 1e-42) :
    ‖endpointFactor s y u - endpointFactor t y u‖ ≤ 1e-38 := by
  have hu' : ‖(u:ℂ)‖ ≤ 45.4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have he : ‖((u:ℂ)-s)+((u:ℂ)-t)‖ ≤ 184 :=
    (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hu' hs))
      ((norm_sub_le _ _).trans (add_le_add hu' ht))).trans (by norm_num))
  rw [show endpointFactor s y u - endpointFactor t y u =
    (t-s)*(1+(((u:ℂ)-s)+((u:ℂ)-t))*((y:ℂ)-u)/2) by unfold endpointFactor;ring]
  rw [norm_mul,norm_sub_rev t s]
  refine (mul_le_mul hd (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  have hh := mul_le_mul he ((abs_sub y u).trans (add_le_add hy hu))
    (abs_nonneg _) (by norm_num)
  linarith only [hh]

theorem Frame.kept_gradient (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) (hu : |u| ≤ 45.4)
    (hu' : K i = false → 26.3 ≤ |y-u|) :
    ‖gradient p C a r true u y - keptGradient p C a r y K i u‖ ≤ 1e-24 := by
  rw [gradient,keptGradient]
  cases hi : K i with
  | false =>
    have he := (phi_real_norm y u).trans_le (gaussian_drop (hu' hi)).2.le
    have hs : ‖endpointFactor (mean p C a r y true) y u‖ ≤ 27000000 := by
      refine (endpoint ((h.precise_mean hy true).trans (by norm_num)) (by norm_num) hu).trans ?_
      rw [Complex.ofReal_re]
      linarith only [(abs_sub y u).trans (add_le_add hy hu)]
    simp only [mask,Bool.false_eq_true,if_false,sub_zero,norm_mul]
    exact (mul_le_mul hs he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  | true =>
    rw [mask,if_pos rfl,←sub_mul,norm_mul]
    exact (mul_le_mul (endpoint_diff hy hu ((h.precise_mean hy true).trans (by norm_num))
      (h.kept_mean hm hy hd) (h.partial_mean hm hy hd).le) (phi_le_one _ _)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPruned
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}


def clipped (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (F : ℝ → ℂ) (x : ℝ) :=
  (Logistic.jac b e x).re * (F x).re

def Pruned (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (F : ℝ → ℂ) (f : ℝ → ℝ) :=
  |observation (clipped b e F) H - ∫ y, f y| < 2.04e-8

def PrunedRows (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Pruned b e H (fun s => keptGradient p C a r (realY b e s) (K s) i (val (C i) a x-r))
      (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool),
      Pruned b e H (fun s => keptTest p C a r (realY b e s) (K s)
        (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))
        (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem cost {G : ℝ → ℂ} (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (he : ∀ x : ℝ, |realY b e x| ≤ 57.45 → ‖F (realY b e x) - G x‖ ≤ 1e-24) :
    |observation (sample b e (fun y => (F y).re)) H - observation (clipped b e G) H| < 1e-18 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hn : (mesh H).card = 114*H+1 := by rw [mesh,Int.card_Icc];omega
  rw [observation,observation,←sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2e-24:ℝ)) ?_).trans_lt ?_
  · intro i hi
    have hj := (Complex.abs_re_le_norm _).trans
      (h.jacobian (by norm_num [Logistic.band] : (place H i:ℂ) ∈ Logistic.band)).2.2.le
    have hh := (Complex.abs_re_le_norm _).trans (he _ (h.inside_real hH hi))
    rw [Complex.sub_re] at hh
    rw [sample,clipped,←mul_sub,abs_mul]
    exact (mul_le_mul hj hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Finset.sum_const,hn,nsmul_eq_mul]
  push_cast
  linarith only [hH]

theorem prune {G : ℝ → ℂ} (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Replaced b e H F f)
    (he : ∀ x : ℝ, |realY b e x| ≤ 57.45 → ‖F (realY b e x) - G x‖ ≤ 1e-24) :
    Pruned b e H G f := by
  have hs := cost h hH he
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hs ht).trans_le (by norm_num))

theorem Frame.prune_rows (h : Frame p C r a) (hm : m ≤ 12)
    (hb : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : ReplacedRows p C a r sel A l b e H)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 1.7e-8 ≤ l j)
    (hd : ∀ s, Distant C a r (realY b e s) (K s)) :
    PrunedRows p C a r sel A l b e H K := by
  intro t hw i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t hw x hx a h.time).1.le
  obtain ⟨hs,hp⟩ := ht t hw i x hx
  refine ⟨prune hb hH hs ?_,?_⟩
  · intro s hy
    exact h.kept_gradient hm hy (hd s) i hu (fun hi => hd s i hi t hw x hx)
  intro j q
  apply prune hb hH (hp j q)
  intro s hy
  exact h.kept_test hm hy (hd s) (sel j) (Q:=fun k => A k j) (fun k => hA k j)
    (hl j) i q hu (fun hi => hd s i hi t hw x hx)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractDerivative
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


theorem sharp (hy : 1 ≤ y) (hx : |x| ≤ y) (k : ℕ) :
    |aux k x| ≤ (k:ℝ)*cheb (k-1) y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simp [aux,cheb]
  | more k h₀ _ =>
    have hh : aux (k+2) x = aux k x + 2*cheb (k+1) x := by
      rw [aux,aux_identity];ring
    rw [hh,show k+2-1=k+1 by omega]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    have hm : Monotone (fun n => cheb n y) :=
      monotone_nat_of_le_succ (fun n => (cheb_progress hy n).2)
    have ht := mul_le_mul_of_nonneg_left
      (show cheb (k-1) y ≤ cheb (k+1) y from hm (by omega)) (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [h₀,ht,cheb_majorant hy hx (k+1)]

def rate (x : ℝ) (u : α → ℝ) (k : ℕ) : List α → ℝ
  | [] => 0
  | c::cs => k*aux k x*u c + rate x u (k+1) cs

def fee (a : Axis) (v : α → ℕ) (k : ℕ) : List α → ℕ
  | [] => 0
  | c::cs => k*k*a.weight (k-1)*v c + fee a v (k+1) cs

theorem differential (k : ℕ) (u : α → ℝ) (C : List α) (x : ℝ) :
    HasDerivAt (fun t => evaluate t u k C) (rate x u k C) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih => exact ((cheb_derivative k x).mul_const (u c)).add (ih (k+1))

theorem rate_bound (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hc : ∀ c ∈ C, |u c| ≤ (v c:ℝ)/(D:ℝ)) (hn : C.length+k ≤ a.depth+1) :
    |rate x u k C| ≤ (fee a v k C:ℝ)/((a.scale*D:ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [rate,fee]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [rate,fee,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (k:=k+1) (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (by omega))
    have hi := Axis.bound hd ha (x:=a.value) (by rw [abs_of_nonneg (zero_le_one.trans ha)])
      (k:=k-1) (by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha (k-1)).1)] at hi
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hu := (sharp ha hx k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      (hc c List.mem_cons_self) (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring

theorem nested (k : ℕ) (C : Outer.Polynomial) (x z : ℝ) :
    HasDerivAt (fun t => evaluate z (evaluate t ordinate 0) k C)
      (evaluate z (fun c => rate x ordinate 0 c) k C) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih =>
    exact ((differential 0 ordinate c x).const_mul (cheb k z)).add (ih (k+1))

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractPace
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


variable {m : ℕ} {R L : List ℤ} {P : Outer.Polynomial} {q : ℝ}

def translated (R : List ℤ) (P : Outer.Polynomial) :=
  minus (P.headD []) R :: P.tail

theorem translate_eq (R : List ℤ) (P : Outer.Polynomial) (t z : ℝ) :
    Outer.trial (translated R P) t z = Outer.trial P t z - curve R t := by
  have hh := center_sub P t z
  rw [Outer.trial,translated,evaluate,cheb,one_mul]
  change curve (minus (P.headD []) R) t + _ = _
  rw [curve_minus]
  change Outer.center P t - curve R t + _ = _
  linarith only [hh]

def cutCheck (a : Axis) (m : ℕ) (L : List ℤ) :=
  decide (L.length ≤ a.depth+1 ∧ fee a Int.natAbs 0 L * m < 13400 * (a.scale*scale))

def phaseCheck (a : Axis) (m : ℕ) (R : List ℤ) (P : Outer.Polynomial) :=
  let T := translated R P
  decide (T.length ≤ endA.depth+1 ∧ (∀ c ∈ T, c.length ≤ a.depth+1) ∧
    summed endA (fee a Int.natAbs 0) 0 T * m < 3900 * (endA.scale*(a.scale*scale)))

theorem cut_rate (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hq : |q| ≤ (m:ℝ)/10000) (hc : cutCheck a m L = true) :
    |rate x ordinate 0 L * q| < 1.34 := by
  simp only [cutCheck,decide_eq_true_eq] at hc
  have hp : 0 < a.scale*scale := by unfold Axis.scale scale; positivity
  rw [abs_mul]
  refine (mul_le_mul (rate_bound hd ha hx (k:=0) (C:=L)
    (u:=ordinate) (fun c _ => ordinate_le c) hc.1) hq (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
  have he : (fee a Int.natAbs 0 L:ℝ)*m < 13400*((a.scale*scale:ℕ):ℝ) := by exact_mod_cast hc.2
  linarith only [he]

theorem signal_rate (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hq : |q| ≤ (m:ℝ)/10000) (hc : phaseCheck a m R P = true) (hz : |z| ≤ 1) :
    |evaluate z (fun c => rate x ordinate 0 c) 0 (translated R P) * q| < 0.39 := by
  simp only [phaseCheck,decide_eq_true_eq] at hc
  obtain ⟨hn,hc,ht⟩ := hc
  have hp : 0 < endA.scale*(a.scale*scale) := by
    unfold Axis.scale scale endA
    positivity
  have he (c) (hr : c ∈ translated R P) :
      |rate x ordinate 0 c| ≤ (fee a Int.natAbs 0 c:ℝ)/((a.scale*scale:ℕ):ℝ) :=
    rate_bound hd ha hx (fun t _ => ordinate_le t) (hc c hr)
  rw [abs_mul]
  refine (mul_le_mul (evaluate_bound (a:=endA) (k:=0) (by decide)
    (by norm_num [endA,Axis.value]) (show |z| ≤ endA.value by simpa [endA,Axis.value] using hz)
    he hn) hq (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
  have hh : (summed endA (fee a Int.natAbs 0) 0 (translated R P):ℝ)*m <
      3900*((endA.scale*(a.scale*scale):ℕ):ℝ) := by exact_mod_cast ht
  linarith only [hh]

def Slow (f : ℝ → ℝ) (x L : ℝ) := ∃ v : ℝ, HasDerivAt f v x ∧ |v| < L

theorem cut_slow {A : ℝ → ℝ} (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |A x| ≤ a.value)
    (he : HasDerivAt A q x) (hq : |q| ≤ (m:ℝ)/10000) (hc : cutCheck a m L = true) :
    Slow (fun s => curve L (A s)) x 1.34 :=
  ⟨_,(differential 0 ordinate L _).comp x he,cut_rate hd ha hx hq hc⟩

theorem signal_slow {A : ℝ → ℝ} (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |A x| ≤ a.value)
    (he : HasDerivAt A q x) (hq : |q| ≤ (m:ℝ)/10000) (hc : phaseCheck a m R P = true)
    (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial P (A s) z - curve R (A s)) x 0.39 := by
  simp_rw [←translate_eq]
  exact ⟨_,(nested 0 (translated R P) _ z).comp x he,signal_rate hd ha hx hq hc hz⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractCertified
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


variable {θ : ℝ}

theorem fast12 : ∀ i, phaseCheck phaseA 6071 r12 (Arc.cells i) = true := by decide +kernel
theorem fastWide : ∀ i, phaseCheck phaseB 62500 rWide (Wide13.cells i) = true := by decide +kernel
theorem fastLocal : ∀ i, phaseCheck phaseB 2500000 rLocal (Local13.cells i) = true := by decide +kernel

theorem slow12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (i : Fin 12) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Arc.cells i) (Arc.argument s) z - s) θ 0.39 := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have he := signal_slow (by decide) (by norm_num [phaseA,Axis.value]) ht (Arc.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fast12 i) hz
  simpa only [shift12] using he

theorem slowWide (hθ : |θ-phase| ≤ 0.12) (i : Fin 13) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Wide13.cells i) (Wide13.argument s) z - (s-phase)) θ 0.39 := by
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
  have he := signal_slow (by decide) (by norm_num [phaseB,Axis.value]) ht (Wide13.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fastWide i) hz
  simpa only [shiftWide] using he

theorem slowLocal (hθ : |θ-phase| ≤ 0.002) (i : Fin 13) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Local13.cells i) (Local13.argument s) z - (s-phase)) θ 0.39 := by
  have ht : |Local13.argument θ| ≤ phaseB.value :=
    (small_argument (hθ.trans (by norm_num))).trans (by norm_num [phaseB,Axis.value])
  have he := signal_slow (by decide) (by norm_num [phaseB,Axis.value]) ht (Local13.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fastLocal i) hz
  simpa only [shiftLocal] using he

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractDecision
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {t θ' : ℝ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ}

def representative (c : Cell) (r : ℝ) :=
  RealCell c r 0 (mapped (left c 0) (right c 0) (ruleNode 24))

theorem nominal {z : ℝ} (h : 0 < c.r - c.l) :
    coordinate c (mapped (left c 0) (right c 0) z) = z := by
  unfold coordinate mapped span left right cut
  simp only [zero_mul,add_zero]
  field_simp
  ring

theorem Frame.approach (h : Frame p C r a) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
    |RealCell (C i) r a x - representative (C i) r| < 0.75 := by
  obtain ⟨j,hj⟩ := h.bounds.variation
  have ht₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hh := hj i 0 ht₀ _ (node_inside (h.envelope.width.moved ht₀ i).1 24) 0
  rw [zero_mul,add_zero] at hh
  change |representative (C i) r - j i| < _ at hh
  have he := hj i t ht x hx a
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  obtain ⟨hu,hv⟩ := abs_lt.mp hh
  obtain ⟨hm,hn⟩ := abs_le.mp (h.envelope.travel h.time i)
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hu,hv,hm,hn]

def Predictor (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) (M : Fin (m+1) → ℝ) :=
  ∀ i, |M i-N i θ₀| ≤ 1e-6

def Selection (M : Fin (m+1) → ℝ) (K : ℝ → Fin (m+1) → Bool) :=
  ∀ x i, K x i = false → 27.59999 ≤ |x - M i|

theorem phase_span {L R : ℝ} {f : ℝ → ℝ} (hs : ∀ x ∈ Icc L R, Pace.Slow f x 0.39)
    (h : θ ∈ Icc L R) (h' : θ' ∈ Icc L R) (hw : |θ-θ'| ≤ 0.0525) :
    |f θ-f θ'| ≤ 0.39*0.0525 := by
  have hd : ∀ x ∈ Icc L R, DifferentiableAt ℝ f x := fun x hx =>
    (hs x hx).choose_spec.1.differentiableAt
  have hr : ∀ x ∈ Icc L R, ‖deriv f x‖ ≤ 0.39 := by
    intro x hx
    obtain ⟨v,hv,hm⟩ := hs x hx
    rw [hv.deriv,Real.norm_eq_abs]
    exact hm.le
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hr (convex_Icc _ _) h' h
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem Frame.separate (h : Frame p C r a) (hb : Logistic.Admissible b e)
    {N : Fin (m+1) → ℝ → ℝ} {M : Fin (m+1) → ℝ} {K : ℝ → Fin (m+1) → Bool}
    {L R : ℝ} (hs : ∀ i x, x ∈ Icc L R → Pace.Slow (N i) x 0.39)
    (hh : θ ∈ Icc L R) (h' : θ' ∈ Icc L R) (hw : |θ-θ'| ≤ 0.0525)
    (he : ∀ i, representative (C i) r = N i θ) (hm : Predictor N θ' M)
    (hk : Selection M K) (x : ℝ) :
    Distant C a r (Logistic.realY b e x) (K x) := by
  intro i hi t ht z hz
  have h₁ := Logistic.shifted hb.spaced hb.small x
  have h₂ := h.approach ht hz
  rw [he] at h₂
  have h₃ := phase_span (hs i) hh h' hw
  have h₄ := hm i
  have h₅ := hk x i hi
  have h₆ := abs_sub_le x (Logistic.realY b e x) (M i)
  rw [abs_sub_comm x (Logistic.realY b e x)] at h₆
  have h₇ := abs_sub_le (Logistic.realY b e x) (RealCell (C i) r a z) (M i)
  have h₈ := abs_sub_le (RealCell (C i) r a z) (N i θ) (M i)
  have h₉ := abs_sub_le (N i θ) (N i θ') (M i)
  rw [abs_sub_comm (N i θ') (M i)] at h₉
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPanorama
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}

variable {θ' : ℝ}

def node12 (i : Fin 12) (s : ℝ) :=
  Outer.trial (Arc.cells i) (Arc.argument s) (ruleNode 24) - s

def nodeWide (i : Fin 13) (s : ℝ) :=
  Outer.trial (Wide13.cells i) (Wide13.argument s) (ruleNode 24) - (s-phase)

def nodeLocal (i : Fin 13) (s : ℝ) :=
  Outer.trial (Local13.cells i) (Local13.argument s) (ruleNode 24) - (s-phase)

theorem Frame.represents (h : Frame p C r a) {P : Outer.Polynomial} {s : ℝ} (i : Fin (m+1))
    (he : ∀ x, (C i).u x = Outer.trial P s (coordinate (C i) x)) :
    representative (C i) r = Outer.trial P s (ruleNode 24)-r := by
  have hu := h.envelope.distance i
  rw [representative,RealCell,val,zero_mul,add_zero,he,nominal (by linarith only [hu])]

theorem interval {u θ : ℝ} : θ ∈ Icc (phase-u) (phase+u) ↔ |θ-phase| ≤ u := by
  rw [mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

variable [NeZero d]

theorem pruned12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 12 → ℝ} {K : ℝ → Fin 12 → Bool}
    (h' : θ' ∈ Icc (0:ℝ) 3.355) (hw : |θ-θ'| ≤ 0.0525)
    (hm : Predictor node12 θ' M) (hk : Selection M K) :
    PrunedRows p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 K := by
  have h := frame12 hp hl hr k hv ha
  have hd := h.separate g (N:=node12)
    (fun i t ht => Pace.slow12 ht.1 ht.2 i (nodes 24).2.le)
    (show θ ∈ Icc (0:ℝ) 3.355 from ⟨hl,hr⟩) h' hw
    (fun i => h.represents (P:=Arc.cells i) (s:=Arc.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replace12 hp hl hr k hv ha g)
    (coeff12 k) (fun j => (le_trans (by norm_num) (sharp12 k j))) hd

theorem prunedWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 13 → ℝ} {K : ℝ → Fin 13 → Bool}
    (h' : |θ'-phase| ≤ 0.12) (hw : |θ-θ'| ≤ 0.0525)
    (hm : Predictor nodeWide θ' M) (hk : Selection M K) :
    PrunedRows p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 K := by
  have h := frameWide hp hθ hv ha
  have hd := h.separate g (N:=nodeWide)
    (fun i t ht => Pace.slowWide (interval.mp ht) i (nodes 24).2.le)
    (interval.mpr hθ) (interval.mpr h') hw
    (fun i => h.represents (P:=Wide13.cells i) (s:=Wide13.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replaceWide hp hθ k hv ha g)
    (coeffWide k) (sharpWide k) hd

theorem prunedLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 13 → ℝ} {K : ℝ → Fin 13 → Bool}
    (h' : |θ'-phase| ≤ 0.002)
    (hm : Predictor nodeLocal θ' M) (hk : Selection M K) :
    PrunedRows p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 K := by
  have h := frameLocal hp hθ hv ha
  have hw : |θ-θ'| ≤ 0.0525 := (abs_sub_le θ phase θ').trans
    ((add_le_add hθ (show |phase-θ'| ≤ 0.002 by rwa [abs_sub_comm])).trans (by norm_num))
  have hd := h.separate g (N:=nodeLocal)
    (fun i t ht => Pace.slowLocal (interval.mp ht) i (nodes 24).2.le)
    (interval.mpr hθ) (interval.mpr h') hw
    (fun i => h.represents (P:=Local13.cells i) (s:=Local13.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replaceLocal hp hθ hv ha g)
    coeffLocal sharpLocal hd

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractValues
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def allowance : ℝ := 6e-7

def testSum (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (q : Bool) (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  observation (clipped b e (fun s => keptTest p C a r (realY b e s) (K s)
    (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))) H

def sumSlope (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (i : Fin (m+1)) (x : ℝ) :=
  0.04*(val (C i) a x-x) +
    observation (clipped b e (fun s => keptGradient p C a r (realY b e s) (K s)
      i (val (C i) a x-r))) H

def sumG (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  0.04 * (A i j/l j) - testSum p C a r sel A l b e H K true j i x

def sumPrice (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  0.04 * (val (C i) a x-x) * (A i j/l j) - testSum p C a r sel A l b e H K false j i x

theorem PrunedRows.slope_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
    |rowSlope 0.04 (postAt C (dens p) a) x (val (C i) a x) -
      sumSlope p C a r b e H K i x| ≤ allowance := by
  rw [rowSlope,sumSlope,add_sub_add_left_eq_sub,abs_sub_comm]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).1).le (by norm_num [allowance])

theorem PrunedRows.g_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) (j : Fin n) :
    |gcol p C sel A l a j i x - sumG p C a r sel A l b e H K j i x| ≤ allowance := by
  let f := observationIntegrand p C a (column sel A l j) i true (val (C i) a x)
  have he : (∫ z, rD C (dens p) a (column sel A l j) i (val (C i) a x) z) =
      ∫ y, f y := integral_add_left_eq_self f (val (C i) a x)
  rw [gcol,slopeRate,he,sumG]
  change |0.04*(A i j/l j) - (∫ y, f y) -
    (0.04*(A i j/l j) - testSum p C a r sel A l b e H K true j i x)| ≤ allowance
  rw [sub_sub_sub_cancel_left]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).2 j true).le (by norm_num [allowance])

theorem PrunedRows.price_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) (j : Fin n) :
    |priceRate C (dens p) 0.04 a (column sel A l j) i x -
      sumPrice p C a r sel A l b e H K j i x| ≤ allowance := by
  let f := observationIntegrand p C a (column sel A l j) i false (val (C i) a x)
  have he : (∫ z, rE C (dens p) a (column sel A l j) i (val (C i) a x) z) =
      ∫ y, f y := integral_add_left_eq_self f (val (C i) a x)
  rw [V13.Flow.priceRate,he,sumPrice]
  change |0.04*(val (C i) a x-x)*(A i j/l j) - (∫ y, f y) -
    (0.04*(val (C i) a x-x)*(A i j/l j) -
      testSum p C a r sel A l b e H K false j i x)| ≤ allowance
  rw [sub_sub_sub_cancel_left]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).2 j false).le (by norm_num [allowance])

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractJump
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def sumJump (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (k : Fin m) :=
  let i := k.castSucc
  let z := k.succ
  let x := left (C z) a
  let w := column sel A l j
  0.04*(val (C z) a x-val (C i) a x)*w.2 k +
    sumPrice p C a r sel A l b e H K j i x - sumPrice p C a r sel A l b e H K j z x +
    w.2 k*(sumSlope p C a r b e H K i x*deriv (C i).u x -
      sumSlope p C a r b e H K z x*deriv (C z).u x)

def jumpError (C : Fin (m+1) → Cell) (a : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (k : Fin m) :=
  let x := left (C k.succ) a
  2 * allowance + |(column sel A l j).2 k| * (allowance * |deriv (C k.castSucc).u x| +
      allowance * |deriv (C k.succ).u x|)

theorem price_diff {v w f g F G h j H J u z : ℝ} (hf : |f-F| ≤ allowance)
    (hg : |g-G| ≤ allowance) (hh : |h-H| ≤ allowance) (hj : |j-J| ≤ allowance) :
    |v+f-g+w*(h*u-j*z) - (v+F-G+w*(H*u-J*z))| ≤
      2*allowance + |w| * (allowance*|u|+allowance*|z|) := by
  rw [show v+f-g+w*(h*u-j*z) - (v+F-G+w*(H*u-J*z)) =
      ((f-F)-(g-G)) + w*((h-H)*u-(j-J)*z) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · linarith only [hf,hg]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

theorem PrunedRows.jump_ok (h : PrunedRows p C a r sel A l b e H K)
    (hs : V13.Flow.Joined C) (hw : Trial.Widths C) (ha : a ∈ Icc (0:ℝ) 1)
    (j : Fin n) (k : Fin m) :
    |bcol p C sel A l a j k - sumJump p C a r sel A l b e H K j k| ≤
      jumpError C a sel A l j k := by
  have hl : left (C k.succ) a ∈ Icc (left (C k.castSucc) a) (right (C k.castSucc) a) := by
    rw [←common_cut hs]
    exact right_mem_Icc.mpr (hw.moved ha k.castSucc).1.le
  have hr := left_mem_Icc.mpr (hw.moved ha k.succ).1.le
  unfold bcol jumpRate sumJump jumpError
  exact price_diff (h.price_ok ha hl j) (h.price_ok ha hr j)
    (h.slope_ok ha hl) (h.slope_ok ha hr)

def finiteCuts (p : Parameters) (C : Fin (m+1) → Cell) (t a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (R : Fin n → Fin n → ℝ) :=
  ∀ i j, let w := dens p (left (C (sel i).succ) t)/l i
         let mid := w * sumJump p C a r sel A l b e H K j (sel i)
         let rad := |w| * jumpError C a sel A l j (sel i)
         if i = j then R i j ≤ mid - rad else |mid| + rad ≤ R i j

theorem PrunedRows.cuts (h : PrunedRows p C a r sel A l b e H K)
    (hs : V13.Flow.Joined C) (hw : Trial.Widths C) (ha : a ∈ Icc (0:ℝ) 1)
    {R : Fin n → Fin n → ℝ} (hc : finiteCuts p C t a r sel A l b e H K R) :
    Cuts (boundary p C sel A l t a) R := by
  intro i j
  let w := dens p (left (C (sel i).succ) t)/l i
  have he := mul_le_mul_of_nonneg_left (h.jump_ok hs hw ha j (sel i)) (abs_nonneg w)
  rw [←abs_mul,mul_sub] at he
  specialize hc i j
  simp only [boundary]
  dsimp only at hc
  by_cases hh : i = j
  · rw [if_pos hh] at hc ⊢
    unfold w at he
    linarith only [hc,(abs_le.mp he).1]
  rw [if_neg hh] at hc ⊢
  refine le_trans ?_ hc
  have hu := abs_add_le (w * sumJump p C a r sel A l b e H K j (sel i))
    (w*bcol p C sel A l a j (sel i) - w * sumJump p C a r sel A l b e H K j (sel i))
  rw [add_comm,sub_add_cancel] at hu
  exact hu.trans (add_le_add le_rfl he)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractTable
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}

variable {P : MovingPanels.Panel} {N : Fin (m+1) → ℝ → ℝ} {θ₀ : ℝ}

/-- The midpoint and radius data for the finite bulk sums, including
    the observation allowance in the reported radius. -/
def bulkFits (S : Samples n ((m+1)*48)) (w : Site m → ℝ) (g : Site m → Fin n → ℝ) :=
  ∀ k, 0 ≤ S.mass k ∧ |w k - S.mass k| ≤ S.dev k ∧
    ∀ j, |g k j - S.mid k j| + allowance ≤ S.radius k j

theorem PrunedRows.fits (h : PrunedRows p C a r sel A l b e H K)
    (hw : Trial.Widths C) (ht : t ∈ Icc (0:ℝ) 1)
    {S : Samples n ((m+1)*48)}
    (hf : bulkFits S (mass p C t) (samples C t (sumG p C a r sel A l b e H K))) :
    Fits S (mass p C t) (samples C t (gcol p C sel A l a)) := by
  intro k
  refine ⟨(hf k).1,(hf k).2.1,?_⟩
  intro j
  have hi := node_inside (hw.moved ht (ix k).1).1 (ix k).2
  have he : |samples C t (gcol p C sel A l a) k j -
      samples C t (sumG p C a r sel A l b e H K) k j| ≤ allowance :=
    h.g_ok ht hi j
  have hh := (hf k).2.2 j
  rw [add_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add he le_rfl).trans hh)

/-- All numerical premises concern only finite sums, the actual polynomial
    endpoint derivatives, and inequalities on numerical data. -/
def Table (p : Parameters) (P : MovingPanels.Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) (r : ℝ)
    (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) (d H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    let A : Fin (m+1) → Fin n → ℝ := qentry P
    ∃ (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (M : Fin (m+1) → ℝ)
      (K : ℝ → Fin (m+1) → Bool) (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
      Logistic.Admissible b e ∧ Predictor N θ₀ M ∧ Selection M K ∧
      S.lift = samples C t (qcol A l) ∧
      bulkFits S (mass p C t) (samples C t (sumG p C a r sel A l b e H K)) ∧
      finiteCuts p C t a r sel A l b e H K R ∧ Recorded P S R

theorem Table.covers (h : Table p P l sel C r N θ₀ d H) (hs : V13.Flow.Joined C)
    (hw : Trial.Widths C)
    (hr : ∀ a ∈ Icc (0:ℝ) 1, ∀ (b : Fin d → ℝ) (e : Fin (d+1) → ℝ)
      (M : Fin (m+1) → ℝ) (K : ℝ → Fin (m+1) → Bool),
      Logistic.Admissible b e → Predictor N θ₀ M → Selection M K →
      PrunedRows p C a r sel (qentry P) l b e H K) :
    Coverage p P l sel C := by
  intro t ht a ha
  obtain ⟨b,e,M,K,S,R,hb,hm,hk,he,hf,hc,hp⟩ := h t ht a ha
  have hd := hr a ha b e M K hb hm hk
  exact ⟨S,R,he,hd.fits hw ht hf,hd.cuts hs hw ha hc,hp⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractConsequences
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def mid12 (k : Fin 32) : ℝ := (k.val+0.5)*3.355/32
def midWide (k : Fin 4) : ℝ := phase-0.12+(k.val+0.5)*0.06

theorem Table.twelve {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (h : Table p (MovingPanels.twelve k) (arcLambda k) shortSel (shortTrial k θ v)
      θ node12 (mid12 k) 10 125) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have hh : mid12 k ∈ Icc (0:ℝ) 3.355 :=
    short_range k (by unfold mid12;linarith) (by unfold mid12;linarith)
  have hw : |θ-mid12 k| ≤ 0.0525 := by
    rw [abs_le]
    unfold mid12
    constructor <;> linarith only [hl,hr]
  refine Matrix.twelve hp hv k hl hr (h.covers (short_grid ha hb k hv.cap).join
    (short_widths ha hb k hv) ?_)
  intro a ha' b e M K g hm hk
  exact pruned12 hp ha hb k hv ha' g hh hw hm hk

theorem Table.thirteen {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1))
    (h : Table p (MovingPanels.thirteen k) (wideLambda k) longSel (wideTrial θ v)
      (θ-phase) nodeWide (midWide k) 11 140) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have hh : |midWide k-phase| ≤ 0.12 := by
    have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hk,Nat.cast_nonneg (α:=ℝ) k.val]
  have hw : |θ-midWide k| ≤ 0.0525 := by
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hl,hr]
  refine Matrix.thirteen hp hθ hv k hl hr (h.covers (wide_grid hθ hv.cap).join
    (wide_width hθ hv) ?_)
  intro a ha b e M K g hm hk
  exact prunedWide hp hθ k hv ha g hh hw hm hk

theorem Table.central {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    (hv : Long v)
    (h : Table p MovingPanels.panel_local_0 Common.lam longSel (localTrial θ v)
      (θ-phase) nodeLocal phase 11 140) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  refine Matrix.central hp hθ hv (h.covers (local_grid hθ hv.cap).join (local_width hθ hv) ?_)
  intro a ha b e M K g hm hk
  exact prunedLocal hp hθ hv ha g (by norm_num) hm hk

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end
