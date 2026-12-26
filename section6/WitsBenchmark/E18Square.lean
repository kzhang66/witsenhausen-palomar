/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Moment

@[expose] public section

/-! Claim E.18. The squared gradient norm and the squared jumps extend
holomorphically, with the size 1e15 and an omitted part below 1e-30. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

def clamp (B y : ℝ) : ℝ := max (-B) (min B y)
theorem clamp_cont (B : ℝ) : Continuous (clamp B) := by unfold clamp; fun_prop
theorem clamp_abs {B : ℝ} (h : 0 ≤ B) (y : ℝ) : |clamp B y| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [h]) (min_le_left _ _)⟩
theorem clamp_same {B y : ℝ} (h : y ∈ Icc (-B) B) : clamp B y = y := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ} {I : Set ℝ}

/-- The truncated rows of a cell. -/
def rowT (S : Shape m) (B : ℝ) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  rowP (S.fit x) B (S.input i x z-S.shift x) (S.signal i x z)
def costT (S : Shape m) (B : ℝ) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  costP (S.fit x) B (S.input i x z-S.shift x) (S.signal i x z)

/-- The squared gradient, and the squared jumps away from the cut `p`. -/
def squareT (S : Shape m) (B : ℝ) (x : ℂ) : ℂ :=
  ∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*S.rowT B i x z^2
def jumpT (S : Shape m) (B : ℝ) (p : Fin m) (x : ℂ) : ℂ :=
  ∑ k : Fin m, if k = p then 0 else
    S.cutMass k x*(S.costT B k.castSucc x 1-S.costT B k.succ x (-1))^2
def squareC (S : Shape m) (x : ℂ) : ℂ :=
  ∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*S.rowC i x z^2
def jumpC (S : Shape m) (p : Fin m) (x : ℂ) : ℂ :=
  ∑ k : Fin m, if k = p then 0 else
    S.cutMass k x*(S.costC k.castSucc x 1-S.costC k.succ x (-1))^2

theorem Good.fit_clamp (h : S.Good U B) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ U ×ˢ (univ : Set ℝ)}
      (fun x p => S.fit x (clamp B p.2)) :=
  (h.fit_holo.comp (u := fun p : ℝ × ℝ => clamp B p.2)
    ((clamp_cont B).comp continuous_snd)).mono fun q hq =>
      ⟨hq.1,Or.inl (lt_of_le_of_lt (clamp_abs h.low _) (by linarith))⟩

theorem Good.signal_first (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ U ×ˢ (univ : Set ℝ)} (fun x p => S.signal i x p.1) :=
  (h.holoR i).comp (u := (Prod.fst : ℝ × ℝ → ℝ)) continuous_fst

theorem clamp_param (B : ℝ) {V : Set (ℂ × (ℝ × ℝ))} :
    Holo V (fun _ p => ((clamp B p.2:ℝ):ℂ)) :=
  Holo.param (Complex.continuous_ofReal.comp ((clamp_cont B).comp continuous_snd))

theorem Good.gap_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (fun x z => S.signal i x z-(S.input i x z-S.shift x)) :=
  (h.holoR i).sub ((h.holoX i).sub (h.flat h.holoS fun _ hq => hq.1))

theorem Good.rowT_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.rowT B i) := by
  have h₁ := Holo.integral (h.isOpen.prod isOpen_univ)
    (slopeK_holo ((h.signal_first i).sub h.fit_clamp)
      ((clamp_param B).sub (h.signal_first i))) (-B) B
  refine (((Holo.const 0.04).mul (h.gap_holo i)).add h₁).congr fun x z _ => ?_
  rw [rowT,rowP]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith only [h.low])] at hy
  simp only
  rw [clamp_same hy]

theorem Good.costT_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.costT B i) := by
  have h₁ := Holo.integral (h.isOpen.prod isOpen_univ)
    (costK_holo ((h.signal_first i).sub h.fit_clamp)
      ((clamp_param B).sub (h.signal_first i))) (-B) B
  refine (((Holo.const 0.04).mul ((h.gap_holo i).pow 2)).add h₁).congr fun x z _ => ?_
  rw [costT,costP]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith only [h.low])] at hy
  simp only
  rw [clamp_same hy]

theorem Good.squareT_diff (h : S.Good U B) : DifferentiableOn ℂ (S.squareT B) U := by
  have hp : IsOpen {q : ℂ × Unit | q.1 ∈ U} := h.isOpen.preimage continuous_fst
  have up {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) :
      Holo {q : ℂ × (Unit × ℝ) | (q.1,q.2.1) ∈ {q : ℂ × Unit | q.1 ∈ U}}
        (fun x p => f x p.2) :=
    (hf.comp (u := (Prod.snd : Unit × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq,mem_univ _⟩
  exact DifferentiableOn.fun_sum fun i _ => (Holo.integral hp
    ((up (h.dens_holo i)).mul ((up (h.rowT_holo i)).pow 2)) (-1) 1).2 ()

theorem Good.jumpT_diff (h : S.Good U B) (p : Fin m) : DifferentiableOn ℂ (S.jumpT B p) U := by
  refine DifferentiableOn.fun_sum fun k _ => ?_
  by_cases hk : k = p
  · simp only [if_pos hk]; exact differentiableOn_const 0
  simp only [if_neg hk]
  exact (h.cutMass_diff k).mul (((h.at_point (h.costT_holo _) 1).sub
    (h.at_point (h.costT_holo _) (-1))).pow 2)

theorem Good.input_size (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.input i x z-S.shift x‖ ≤ 60 := by
  refine (norm_sub_le _ _).trans ?_
  have h₁ := Complex.norm_le_abs_re_add_abs_im (S.input i x z)
  linarith only [h₁,h.inputRe i x hx z hz,h.inputIm i x hx z hz,h.shiftUp x hx]

theorem Good.fit_window (h : S.Good U B) {x : ℂ} (hx : x ∈ U) (y : ℝ) (hy : y ∈ Icc (-B) B) :
    ‖S.fit x y‖ ≤ 154 :=
  h.fit_bound ⟨hx,Or.inl (lt_of_le_of_lt (abs_le.mpr hy) (by linarith))⟩

theorem Good.rowT_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.rowT B i x z‖ ≤ 7.3e4 ∧ ‖S.costT B i x z‖ ≤ 8.1e4 := by
  have hr := (h.signalRe i x hx z hz).trans (by norm_num : (46:ℝ) ≤ 47)
  have hi := (h.signalIm i x hx z hz).trans (by norm_num : (0.03:ℝ) ≤ 0.8)
  have hX := h.input_size i hx hz
  exact ⟨rowP_bound h.low (h.fit_window hx) hr hi (hX.trans (by norm_num)),
    costP_bound h.low (h.fit_window hx) hr hi hX⟩

theorem Good.squareT_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.squareT B x‖ ≤ 1e15 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have h₁ : ‖S.squareT B x‖ ≤ ((m+1:ℕ):ℝ)*(2*(0.51*7.3e4^2)) := by
    refine cells_bound fun i z hz => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul (h.dens_bound i hx hz)
      (pow_le_pow_left₀ (norm_nonneg _) (h.rowT_bound i hx hz).1 2) (by positivity) (by norm_num)
  refine h₁.trans ((mul_le_mul_of_nonneg_right hn (by norm_num)).trans (by norm_num))

theorem Good.jumpT_bound (h : S.Good U B) (p : Fin m) {x : ℂ} (hx : x ∈ U) :
    ‖S.jumpT B p x‖ ≤ 1e15 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h₁ : ‖S.jumpT B p x‖ ≤ m*(0.081*(2*8.1e4)^2) := by
    refine cut_bound fun k => ?_
    split
    · rw [norm_zero]; norm_num
    rw [norm_mul,norm_pow]
    refine mul_le_mul (h.cutMass_bound k hx) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (by positivity) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    linarith only [(h.rowT_bound k.castSucc hx h1).2,(h.rowT_bound k.succ hx h2).2]
  refine h₁.trans ((mul_le_mul_of_nonneg_right hm (by norm_num)).trans (by norm_num))

/-! ### Real phases -/

theorem Good.Inner.fit_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Continuous (S.fit x) :=
  h.fit_holo.1.comp_continuous (f := fun y : ℝ => ((x:ℂ),y)) (by fun_prop) (hi.real_region hx)

theorem Good.Inner.row_close {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖S.rowC i x z-S.rowT B i x z‖ ≤ 1e-37 ∧ ‖S.costC i x z-S.costT B i x z‖ ≤ 1e-37 :=
  row_tail hi.wide h.high (hi.fit_cont hx) (fun y => h.fit_bound (hi.real_region hx y))
    (hi.edge i x (hi.mem hx) z hz) (h.signalIm i x (hi.mem hx) z hz)

theorem square_close {a b M e : ℝ} {u v : ℂ} (h : ‖u-v‖ ≤ e) (hv : ‖v‖ ≤ M) (he : e ≤ 1)
    (hc : a = ‖u^2-v^2‖) (hb : b = e*(2*M+1)) : a ≤ b := by
  have h₀ : u^2-v^2 = (u-v)*(u-v+2*v) := by ring
  rw [hc,hb,h₀,norm_mul]
  refine mul_le_mul h ?_ (norm_nonneg _) ((norm_nonneg _).trans h)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [h,hv,he]

theorem Good.Inner.rowC_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : ContinuousOn (S.rowC i x) (Icc (-1) 1) := by
  have hc := hi.pair_cont hx (h.slope_holo i)
  have h₁ : ContinuousOn (fun z : ℝ => ∫ y : ℝ,
      slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)) (Icc (-1) 1) := by
    refine continuousOn_of_dominated (bound := fun y => 1e6*Real.exp (B-|y|)) (fun z hz => ?_)
      (fun z hz => ae_of_all _ fun y => (hi.cell_dom hx y i hz).1)
      ((dom_integrable h.low).const_mul 1e6) (ae_of_all _ fun y => ?_)
    · exact (hc.comp (g := _) (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable
    exact (hc.comp (g := _) (f := fun z : ℝ => (y,z)) (by fun_prop)).continuousOn
  have h₂ : Continuous (fun z : ℝ => 0.04*S.gapC i x z) :=
    continuous_const.mul ((h.gap_holo i).1.comp_continuous (f := fun z : ℝ => ((x:ℂ),z))
      (by fun_prop) fun _ => ⟨hi.mem hx,mem_univ _⟩)
  exact h₂.continuousOn.add h₁

theorem Good.dens_cont (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (S.dens i x) :=
  (h.dens_holo i).1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩

theorem Good.rowT_cont (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (S.rowT B i x) :=
  (h.rowT_holo i).1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩

theorem Good.Inner.square_omitted {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    ‖S.squareC x-S.squareT B x‖ ≤ 1e-30 := by
  have hU := hi.mem hx
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hd (i) := h.dens_cont i hU
  have h₁ : S.squareC x-S.squareT B x = ∑ i, ∫ z in (-1:ℝ)..1,
      S.dens i x z*(S.rowC i x z^2-S.rowT B i x z^2) := by
    rw [squareC,squareT,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
    rw [←intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun z _ => (mul_sub _ _ _).symm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      exact (hd i).continuousOn.mul ((hi.rowC_cont hx i).pow 2)
    exact ((hd i).mul ((h.rowT_cont i hU).pow 2)).intervalIntegrable _ _
  rw [h₁]
  refine (cells_bound (C := 0.51*(1e-37*(2*7.3e4+1))) fun i z hz => ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (h.dens_bound i hU hz) (square_close (hi.row_close hx i hz).1
      (h.rowT_bound i hU hz).1 (by norm_num) rfl rfl) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hn (by norm_num)).trans (by norm_num)

theorem Good.Inner.jump_omitted {h : S.Good U B} (hi : h.Inner I) (p : Fin m) {x : ℝ} (hx : x ∈ I) :
    ‖S.jumpC p x-S.jumpT B p x‖ ≤ 1e-30 := by
  have hU := hi.mem hx
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  rw [jumpC,jumpT,←Finset.sum_sub_distrib]
  refine (cut_bound (C := 0.081*(2e-37*(2*(2*8.1e4)+1))) fun k => ?_).trans ?_
  · split
    · rw [sub_zero,norm_zero]; norm_num
    rw [←mul_sub,norm_mul]
    refine mul_le_mul (h.cutMass_bound k hU) (square_close (u := S.costC k.castSucc x 1-S.costC k.succ x (-1))
      (v := S.costT B k.castSucc x 1-S.costT B k.succ x (-1)) ?_ ?_ (by norm_num) rfl rfl)
      (norm_nonneg _) (by norm_num)
    · rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith only [(hi.row_close hx k.castSucc h1).2,(hi.row_close hx k.succ h2).2]
    refine (norm_sub_le _ _).trans ?_
    linarith only [(h.rowT_bound k.castSucc hU h1).2,(h.rowT_bound k.succ hU h2).2]
  exact (mul_le_mul_of_nonneg_right hm (by norm_num)).trans (by norm_num)

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
