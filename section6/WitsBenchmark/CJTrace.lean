/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CJStrip
public import WitsBenchmark.CJReference

@[expose] public section

/-! The paragraph "Jump heights": a point of agreement on each side of the exceptional interval, for every length
`ell` in (0, .2], and the comparison of both one-sided limits of an optimum with those of the benchmark. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U : ℝ → ℝ} {x a b q ℓ r u v B : ℝ}

theorem off_int (ht : T ∈ classical.canonical) (hd : narrow d) :
    Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
  have hm : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi := ((integrable_const (μ:=classical.source) (3*76^2:ℝ)).add
    (classical.source_moment.1.const_mul 3)).add (ht.1.effort.const_mul 3)
  apply hi.mono' (hm.pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb : I94 x^2 ≤ 76^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  simp only [Pi.add_apply]
  by_cases h : x ∈ mid \ moved (align d)
  · rw [offStrip,indicator_of_mem h,firstError]
    linarith only [hb,sq_nonneg (I94 x+x),sq_nonneg (I94 x+(T x-x)),sq_nonneg (x-(T x-x)),
      show 3*I94 x^2+3*x^2+3*(T x-x)^2-(I94 x-T x)^2 =
        (I94 x+x)^2+(I94 x+(T x-x))^2+(x-(T x-x))^2 by ring]
  rw [offStrip,indicator_of_notMem h,zero_pow two_ne_zero]
  linarith only [sq_nonneg x,sq_nonneg (T x-x)]

/-- On an interval of length `ell` outside the strips, where the source density is at least `q`,
    the two signals differ somewhere by less than `epsilon / sqrt (ell q)`. -/
theorem close_point (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (hl : 0 < ℓ) (hq : 0 < q) (hlen : b-a = ℓ)
    (hs : ∀ x ∈ Ioo a b, q ≤ dens classical x ∧ x ∈ mid \ moved (align d)) :
    ∃ x ∈ Ioo a b, |I94 x - T x| < 1.47e-9/Real.sqrt (ℓ*q) := by
  have hint := off_int ht hd
  obtain ⟨hi,heq⟩ := Gain.to_density (p:=classical) hint
  have hlt : ∫ x, offStrip T (align d) x ^ 2 ∂classical.source < 1.47e-9^2 :=
    (Real.sqrt_lt' (by norm_num)).mp hb
  have hA : 0 < ℓ*q := mul_pos hl hq
  let e := 1.47e-9/Real.sqrt (ℓ*q)
  have he : 0 < e := div_pos (by norm_num) (Real.sqrt_pos.mpr hA)
  have hsq : ℓ*(q*e^2) = 1.47e-9^2 := by
    have h : e^2 = 1.47e-9^2/(ℓ*q) := by
      rw [div_pow,Real.sq_sqrt hA.le]
    rw [h]
    field_simp
  by_contra! hn
  have hf : IntegrableOn (fun _ => q * e^2) (Ioo a b) :=
    integrableOn_const (ne_of_lt ((by rw [Real.volume_Ioo];finiteness)))
  have hu := setIntegral_mono_on hf hi.integrableOn measurableSet_Ioo (fun x hx => by
    have hh := hs x hx
    rw [offStrip,indicator_of_mem hh.2,firstError]
    exact mul_le_mul hh.1
      (by simpa only [sq_abs] using pow_le_pow_left₀ he.le (hn x hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hv := integral_mono_measure (Measure.restrict_le_self (s:=Ioo a b) (μ:=volume))
    (.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,hlen,max_eq_left hl.le,hsq] at hu
  exact (not_le_of_gt hlt) (hu.trans (hv.trans heq.le))

theorem dens_pos (x : ℝ) : 0 < dens classical x :=
  gaussianPDFReal_pos _ _ _ classical.Vpos

/-- `epsilon / sqrt (ell f(a_i+w_i+ell))`. -/
def separation (i : Fin 6) (ℓ : ℝ) := 1.47e-9/Real.sqrt (ℓ*dens classical (cut i+width i+ℓ))
/-- The error of each one-sided limit in the paragraph on the jump heights. -/
def tolerance (i : Fin 6) (ℓ : ℝ) := separation i ℓ + 0.12*(ℓ+width i)

theorem ray_point (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) (hlen : b-a = ℓ)
    (hs : ∀ x ∈ Ioo a b, |x-cut i| ≤ ℓ+width i ∧
      (x < min (cut i) (location d s i) ∨ max (cut i) (location d s i) < x)) :
    ∃ x ∈ Ioo a b, |outward I94 s x - outward T s x| < separation i ℓ := by
  have hx (y : ℝ) (hy : y ∈ Ioo a b) : dens classical (cut i+width i+ℓ) ≤ dens classical (mirror s y) ∧
      mirror s y ∈ mid \ moved (align d) := by
    obtain ⟨h₁,h₂⟩ := hs y hy
    have h₃ : |y-cut i| ≤ 0.21 := by linarith only [h₁,(cut_range i).2.2,hl']
    have hp : 0 < y := by linarith only [(abs_le.mp h₃).1,(cut_range i).1]
    refine ⟨Inward.dens_in ?_,no_overlap hd s i h₃ h₂⟩
    rw [mirror_abs,abs_of_pos hp]
    exact le_trans (by linarith only [(abs_le.mp h₁).2]) (le_abs_self _)
  cases s
  · have hlen' : -a- -b = ℓ := by linarith only [hlen]
    obtain ⟨y,hy,hu⟩ := close_point ht hd hb hl (dens_pos _) hlen' (fun y hy => by
      have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
      simpa only [mirror,Bool.false_eq_true,if_false,neg_neg] using hx (-y) hk)
    refine ⟨-y,⟨by linarith only [hy.2],by linarith only [hy.1]⟩,?_⟩
    simp only [outward,mirror,Bool.false_eq_true,if_false,neg_neg]
    rwa [neg_sub_neg,abs_sub_comm]
  exact close_point ht hd hb hl (dens_pos _) hlen (fun y hy => hx y hy)

/-- Both intervals of the paragraph: immediately to the left and to the right of the interval
    between the two switches. -/
theorem both_points (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) :
    (∃ x ∈ Ioo (left d s i - ℓ) (left d s i), |outward I94 s x - outward T s x| < separation i ℓ ∧
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i) ∧
    (∃ y ∈ Ioo (right d s i) (right d s i + ℓ), |outward I94 s y - outward T s y| < separation i ℓ ∧
      |y-cut i| ≤ ℓ+width i ∧ |y-location d s i| ≤ ℓ+width i) := by
  have hw := abs_le.mp (location_close hd s i)
  have hw' := (abs_nonneg _).trans (location_close hd s i)
  have hL (x : ℝ) (hx : x ∈ Ioo (left d s i - ℓ) (left d s i)) :
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i := by
    rw [mem_Ioo,left,min_def] at hx
    rw [abs_le,abs_le]
    split at hx <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',hl]
  have hR (x : ℝ) (hx : x ∈ Ioo (right d s i) (right d s i + ℓ)) :
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i := by
    rw [mem_Ioo,right,max_def] at hx
    rw [abs_le,abs_le]
    split at hx <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',hl]
  constructor
  · obtain ⟨x,hx,hh⟩ := ray_point ht hd hb s i hl hl' (by ring) (fun x hx => ⟨(hL x hx).1,.inl hx.2⟩)
    exact ⟨x,hx,hh,hL x hx⟩
  obtain ⟨x,hx,hh⟩ := ray_point ht hd hb s i hl hl' (by ring) (fun x hx => ⟨(hR x hx).1,.inr hx.1⟩)
  exact ⟨x,hx,hh,hR x hx⟩

/-- Off the switches the slope bound gives `slow` on both sides of switch `i`. -/
theorem slow_near (hd : narrow d) (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B)
    (s : Bool) (i : Fin 6) (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) :
    slow (outward T s) (left d s i - ℓ) (location d s i) ∧
    slow (outward T s) (location d s i) (right d s i + ℓ) := by
  have hi := abs_le.mp (location_close hd s i)
  have hr := cut_range i
  have key (x : ℝ) (hx : |x-cut i| ≤ 0.21) (hu : x ≤ 40.9) (hn : x ≠ location d s i) :
      DifferentiableAt ℝ (outward T s) x ∧ |deriv (outward T s) x| ≤ 0.074 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hx
    have hp : 0 < x := by linarith only [ha,hr.1]
    have hne : ∀ t j, mirror s x ≠ signedCut d t j := by
      intro t j he
      have hj := abs_le.mp (location_close hd t j)
      have hrj := cut_range j
      have hts : t = s := by
        cases t <;> cases s <;> simp only [signedCut,mirror,if_true,Bool.false_eq_true,if_false] at he ⊢ <;>
          first | rfl | linarith only [he,hj.1,hrj.1,hrj.2.2,hp]
      subst t
      have he' : x = location d s j := by
        cases s <;> simp only [signedCut,mirror,if_true,Bool.false_eq_true,if_false] at he
        · linarith only [he]
        exact he
      rcases cut_dist i j with h|h|h
      · subst j
        exact hn he'
      · linarith only [h,he',hj.1,hrj.2.2,hb]
      linarith only [h,he',hj.2,hrj.2.2,ha]
    have hm : mirror s x ∈ Ioo (-B) B := by
      cases s <;> simp only [mirror,if_true,Bool.false_eq_true,if_false,mem_Ioo] <;>
        constructor <;> linarith only [hp,hu,hB]
    obtain ⟨hD,hS⟩ := h _ hm hne
    cases s
    · have hh : HasDerivAt (outward T false) (-(deriv T (-x) * (-1))) x :=
        (hD.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
      refine ⟨hh.differentiableAt,?_⟩
      rw [hh.deriv,mul_neg_one,neg_neg]
      exact hS
    exact ⟨hD,hS⟩
  have hc : cut i ≤ 40.38 := by
    fin_cases i <;> norm_num [cut,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]
  constructor
  · intro x hx
    rw [mem_Ioo,left,min_def] at hx
    refine key x (abs_le.mpr ?_) ?_ hx.2.ne
    · split at hx <;> constructor <;> linarith only [hx.1,hx.2,hi.1,hi.2,hr.2.2,hl,hl']
    linarith only [hx.2,hi.2,hr.2.2,hc]
  intro x hx
  rw [mem_Ioo,right,max_def] at hx
  refine key x (abs_le.mpr ?_) ?_ hx.1.ne'
  · split at hx <;> constructor <;> linarith only [hx.1,hx.2,hi.1,hi.2,hr.2.2,hl,hl']
  split at hx <;> linarith only [hx.2,hi.2,hr.2.2,hc,hl']

/-- Each one-sided limit of the optimum at its switch differs from the corresponding one-sided limit
    of the benchmark at its own switch by less than
    `epsilon / sqrt (ell f(a_i+w_i+ell)) + .12 (ell+w_i)`, for every `ell` in `(0, .2]`. -/
theorem one_sided (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2)
    (hu : Tendsto (outward T s) (𝓝[<] (location d s i)) (𝓝 u))
    (hv : Tendsto (outward T s) (𝓝[>] (location d s i)) (𝓝 v)) :
    |u-Reference.branch (sourcePiece i.castSucc) (cut i)| < tolerance i ℓ ∧
    |v-Reference.branch (sourcePiece i.succ) (cut i)| < tolerance i ℓ := by
  obtain ⟨⟨x,hx,hex,hxc,hxl⟩,⟨y,hy,hey,hyc,hyl⟩⟩ := both_points ht hd hb s i hl hl'
  obtain ⟨hs₁,hs₂⟩ := slow_near hd h hB s i hl hl'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  have hp : ℓ+width i ≤ 0.21 := by linarith only [hl',(cut_range i).2.2]
  have hx₀ : x < cut i ∧ x < location d s i := lt_min_iff.mp hx.2
  have hy₀ : cut i < y ∧ location d s i < y := max_lt_iff.mp hy.1
  have hxl' : x ∈ Ioo (left d s i - ℓ) (location d s i) := ⟨hx.1,hx₀.2⟩
  have hyr : y ∈ Ioo (location d s i) (right d s i + ℓ) := ⟨hy₀.2,hy.2⟩
  have h₅ := hs₁.bound hxl' (Ioo_mem_nhdsLT (hxl'.1.trans hxl'.2)) nhdsWithin_le_nhds hu
  have h₆ := hs₂.bound hyr (Ioo_mem_nhdsGT (hyr.1.trans hyr.2)) nhdsWithin_le_nhds hv
  have fin (j : Fin 7) (w z : ℝ) (hz : z ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1)
      (he : cut i ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1)
      (e₁ : |outward I94 s z - outward T s z| < separation i ℓ) (e₂ : |z-cut i| ≤ ℓ+width i)
      (e₃ : |z-location d s i| ≤ ℓ+width i)
      (e₄ : |w-outward T s z| ≤ 0.074*|location d s i-z|) :
      |w-Reference.branch (sourcePiece j) (cut i)| < tolerance i ℓ := by
    rw [reference_outward,reference_cell j hz,abs_sub_comm] at e₁
    have hk := branch_change (piece_safe j) (Ioo_subset_Icc_self hz) he
    have hm := abs_sub_le w (outward T s z) (Reference.branch (sourcePiece j) z)
    have hn := abs_sub_le w (Reference.branch (sourcePiece j) z) (Reference.branch (sourcePiece j) (cut i))
    rw [abs_sub_comm (location d s i)] at e₄
    unfold tolerance
    linarith only [e₁,e₂,e₃,e₄,hk,hm,hn,abs_nonneg (z-cut i)]
  constructor
  · refine fin i.castSucc u x ⟨?_,hx₀.1.trans_eq h₂.symm⟩ ⟨h₃.le,h₂.ge⟩ hex hxc hxl h₅
    linarith only [(piece_room i).1,(abs_le.mp hxc).1,hp]
  refine fin i.succ v y ⟨h₁.trans_lt hy₀.1,?_⟩ ⟨h₁.le,h₄.le⟩ hey hyc hyl h₆
  linarith only [(piece_room i).2,(abs_le.mp hyc).2,hp]

/-- The numerical evaluation with `ell = .0001` for `i ≤ 4`, `.01` for `i = 5` and `.2` for `i = 6`. -/
theorem separation_span (i : Fin 6) : separation i (span i) < probeError i := by
  obtain ⟨hl,_,he,hd,ht⟩ := sample_table i
  have hp := density_sample i (x:=cut i+width i+span i) (by
    have hw : 0 ≤ width i := by fin_cases i <;> norm_num [width,Matrix.cons_val]
    rw [abs_of_nonneg (by linarith only [(cut_range i).1,hl,hw])])
  have hA : 0 < span i*dens classical (cut i+width i+span i) := mul_pos hl (dens_pos _)
  rw [separation,div_lt_iff₀ (Real.sqrt_pos.mpr hA)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt hA.le]
  refine ht.trans_le ?_
  have := mul_le_mul_of_nonneg_left hp (show 0 ≤ span i*(probeError i)^2 by positivity)
  linarith only [this]

theorem tolerance_heights (i : Fin 6) : 2*tolerance i (span i) + rounding i < heightError i := by
  have h := (numerical_margin i).1
  have hs := separation_span i
  unfold traceError at h
  unfold tolerance
  linarith only [h,hs]

/-- The heights of the table, obtained only from the two limit comparisons above. -/
theorem heights (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B) (s : Bool) (i : Fin 6) :
    (∀ ℓ, 0 < ℓ → ℓ ≤ 0.2 → |gain T d s i - refHeight i| < 2*tolerance i ℓ) ∧
    |gain T d s i - target i| < heightError i := by
  obtain ⟨u,v,hu,hv,he⟩ := traces_actual ht s (location d s i)
  have hh : ∀ ℓ, 0 < ℓ → ℓ ≤ 0.2 → |gain T d s i - refHeight i| < 2*tolerance i ℓ := by
    intro ℓ hl hl'
    obtain ⟨h₁,h₂⟩ := one_sided ht hd hb h hB s i hl hl' hu hv
    rw [gain,signedCut,←he,refHeight,abs_lt]
    constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,(abs_lt.mp h₂).1,(abs_lt.mp h₂).2]
  refine ⟨hh,?_⟩
  have h₁ := hh (span i) (sample_table i).1 (sample_table i).2.1
  have h₂ := abs_sub_le (gain T d s i) (refHeight i) (target i)
  linarith only [h₁,h₂,refHeight_error i,tolerance_heights i]

end Wits.Gaussian.V14.Inward.Jumps.Printed
