/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Square
public import WitsBenchmark.E18Arc

@[expose] public section

/-! Claim E.18. The gradient rows on the enlarged source strips: complex phases with a
real cell coordinate up to 1.15, and real phases with a complex cell coordinate in the
ellipse of parameter 5.8. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

/-- A norm certificate with complex cell functions. -/
theorem poly_size {F G : ℕ → ℂ} {A : ℕ} {g : ℕ → ℕ}
    (hF : ∀ k, ‖F k‖*10^6 ≤ 1*((mark A k).t₀:ℝ)) (hG : ∀ k, ‖G k‖*10^6 ≤ g k) (k : ℕ)
    (p : Outer.Polynomial) :
    ‖polyC F G k p‖*(10^6*grain) ≤ wide Mark.t₀ A g k p := by
  induction p generalizing k with
  | nil => simp [polyC,wide]
  | cons l p ih =>
    have h₁ := ih (k+1)
    have h₂ := norm_add_le (G k*dotC F 0 l) (polyC F G (k+1) p)
    rw [norm_mul] at h₂
    have h₃ := gauge_norm.dot hF 0 l
    rw [one_mul,←grain_cast] at h₃
    have h₄ : 0 ≤ ‖dotC F 0 l‖*(grain:ℝ) := by positivity
    have h₅ := mul_le_mul (hG k) h₃ h₄ (Nat.cast_nonneg _)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 10^6*(grain:ℝ) by positivity)
    rw [polyC,wide]
    push_cast
    linarith only [h₁,h₅,h₆]

def withoutFirst : Outer.Polynomial → Outer.Polynomial
  | _::p => []::p
  | [] => []

/-- The certificate of a tracked strip. `R` is ten times the size of the signal. -/
def stripCheck (a b : ℤ) (A R : ℕ) (p : Outer.Polynomial) : Bool :=
  formed p &&
    decide (10*(10^12*(centre a p).natAbs+
      wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (centered b p)) ≤ R*(10^6*grain)) &&
    decide (wide Mark.d₀ A (fun k => (mark 115 k).t₀) 0 (centered b p) ≤ 10^6*grain) &&
    decide (10*wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p) ≤ 8*(10^6*grain))

theorem unit_pos : (0:ℝ) < 10^6*grain := by have := grain_pos; positivity

theorem grain_down {N c : ℝ} {n : ℕ} {e : ℝ} (h : N*(10^6*(grain:ℝ)) ≤ c*n)
    (hc : 0 ≤ c) (hn : (n:ℝ) ≤ e*(10^6*grain)) : N ≤ c*e := by
  have hp := unit_pos
  refine le_of_mul_le_mul_right (h.trans ?_) hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hc

section certificate
variable {a b : ℤ} {A R : ℕ} {p : Outer.Polynomial} {x ζ : ℂ}

theorem T_size' {A : ℕ} (hζ : ‖ζ‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖T k ζ‖*10^6 ≤ (mark A k).t₀ :=
  (mark_ok hζ k).1

theorem strip_size (h : stripCheck a b A R p = true) (hx : ‖x‖ ≤ (A:ℝ)/100) (hζ : ‖ζ‖ ≤ 3.44) :
    ‖polyC (fun k => T k x) (fun k => T k ζ) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))‖ ≤ (R:ℝ)/10 := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,-⟩,-⟩ := h
  rw [signal_split a b x _ (by simp [T]) h₁]
  have h₃ := poly_size (T_size hx) (T_size' (A := 344) (hζ.trans (by norm_num))) 0 (centered b p)
  have h₄ : ‖(Outer.ordinate (centre a p):ℂ)‖*(10^6*grain) = 10^12*((centre a p).natAbs:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,grain_cast,←ordinate_abs]
    ring
  have h₅ : 10*(10^12*((centre a p).natAbs:ℝ)+
      (wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (centered b p):ℝ)) ≤ R*(10^6*(grain:ℝ)) := by
    have h₆ := (Nat.cast_le (α := ℝ)).mpr h₂
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h₆
    exact h₆
  have hp := unit_pos
  refine le_of_mul_le_mul_right ?_ hp
  have h₆ := mul_le_mul_of_nonneg_right (norm_add_le (Outer.ordinate (centre a p):ℂ)
    (polyC (fun k => T k x) (fun k => T k ζ) 0 (centered b p))) hp.le
  linarith only [h₃,h₄,h₅,h₆]

/-- Complex phase and real cell coordinate. -/
theorem strip_im_phase (h : stripCheck a b A R p = true) (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ}
    (hz : |z| ≤ 1.15) : |(polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))).im| ≤ |x.im| := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,-⟩,h₂⟩,-⟩ := h
  rw [signal_split a b x _ (by simp [T]) h₁,Complex.add_im,Complex.ofReal_im,zero_add,T_fun]
  have hγ (k : ℕ) : |Outer.cheb k z| * 10^6 ≤ ((mark 115 k).t₀:ℝ) := by
    have h₃ : ‖(z:ℂ)‖ ≤ ((115:ℕ):ℝ)/100 := by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
    have h₄ := T_size' h₃ k
    rwa [T_real,Complex.norm_real,Real.norm_eq_abs] at h₄
  have h₃ := gauge_im.poly (T_imag hx) hγ (by norm_num) 0 (centered b p)
  rw [←grain_cast] at h₃
  have h₄ : ((wide Mark.d₀ A (fun k => (mark 115 k).t₀) 0 (centered b p):ℕ):ℝ) ≤
      1*(10^6*(grain:ℝ)) := by rw [one_mul]; exact_mod_cast h₂
  simpa using grain_down h₃ (abs_nonneg _) h₄

theorem dot_real_im (x : ℝ) (k : ℕ) (l : List ℤ) : (dotC (fun k => T k x) k l).im = 0 := by
  rw [dot_real,Complex.ofReal_im]

/-- Real phase and complex cell coordinate. -/
theorem strip_im_cell (h : stripCheck a b A R p = true) {x : ℝ} (hx : ‖(x:ℂ)‖ ≤ (A:ℝ)/100)
    (hζ : ‖ζ‖ ≤ 3.44) : |(polyC (fun k => T k x) (fun k => T k ζ) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))).im| ≤ 0.8 := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨-,h₂⟩ := h
  have h₃ := poly_size (T_size hx) (T_size' (A := 344) (hζ.trans (by norm_num))) 0 (withoutFirst p)
  have h₄ : ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ)).im = 0 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_im]
  have h₅ : (polyC (fun k => T k x) (fun k => T k ζ) 0 p).im =
      (polyC (fun k => T k x) (fun k => T k ζ) 0 (withoutFirst p)).im := by
    cases p with
    | nil => rfl
    | cons l p =>
      have h₆ : T 0 ζ = 1 := by simp [T]
      simp only [withoutFirst,polyC,h₆,one_mul,Complex.add_im,dot_real_im]
  rw [Complex.sub_im,h₄,sub_zero,h₅]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h₆ : ((wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p):ℕ):ℝ) ≤
      0.8*(10^6*(grain:ℝ)) := by
    have h₇ : (10:ℝ)*(wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p):ℕ) ≤
        8*(10^6*(grain:ℝ)) := by exact_mod_cast h₂
    linarith only [h₇]
  simpa using grain_down (c := 1) (by rw [one_mul]; exact h₃) zero_le_one h₆
end certificate

namespace Trial
variable {m : ℕ} {t : Trial m} {A E K L V R : ℕ} {p q B : ℝ} {I : Set ℝ}

/-- The signal and the translated input at a complex cell coordinate. -/
def signalZ (t : Trial m) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  polyC (fun k => T k x) (fun k => T k ζ) 0 (t.cells i)-t.shape.shift x
def inputZ (t : Trial m) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  ((1-ζ)*dotC (fun k => T k x) 0 (t.cuts i.castSucc)+
    (1+ζ)*dotC (fun k => T k x) 0 (t.cuts i.succ))/2-t.shape.shift x
def rowZ (t : Trial m) (B : ℝ) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  rowP (t.shape.fit x) B (t.inputZ i x ζ) (t.signalZ i x ζ)

theorem rowZ_real (i : Fin (m+1)) (x : ℂ) (z : ℝ) : t.rowZ B i x z = t.shape.rowT B i x z := rfl

theorem inputZ_size (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) {x ζ : ℂ}
    (hx : x ∈ box p q) (hζ : ‖ζ‖ ≤ 3.44) (i : Fin (m+1)) : ‖t.inputZ i x ζ‖ ≤ 230 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hg := grain_pos
  have hcut (j) : ‖dotC (fun k => T k x) 0 (t.cuts j)‖ ≤ 50 := by
    have h := (unpack h).2.1 j
    simp only [cutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine (dot_norm hn h.1).trans_eq ?_
    push_cast
    field_simp
  have hsh : ‖t.shape.shift x‖ ≤ 5 := by
    change ‖(Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)‖ ≤ 5
    refine (norm_add_le _ _).trans (le_trans ?_ hs.shift)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  have h₁ : ‖1-ζ‖ ≤ 4.44 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hζ])
  have h₂ : ‖1+ζ‖ ≤ 4.44 := (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hζ])
  have h₃ := mul_le_mul h₁ (hcut i.castSucc) (norm_nonneg _) (by norm_num)
  have h₄ := mul_le_mul h₂ (hcut i.succ) (norm_nonneg _) (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  have h₅ := norm_add_le ((1-ζ)*dotC (fun k => T k x) 0 (t.cuts i.castSucc))
    ((1+ζ)*dotC (fun k => T k x) 0 (t.cuts i.succ))
  rw [norm_mul,norm_mul] at h₅
  linarith only [h₃,h₄,h₅,hsh]

section strip
variable (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
  (hg : t.shape.Good (box p q) B) {i : Fin (m+1)}
  (hi : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B) (hq : q ≤ 0.8)
include h hs hg hi hR hq

theorem strip_real_size : (R:ℝ)/10 ≤ 47 := by linarith only [hR,hg.high]

/-- Bound on a strip row at complex phases. -/
theorem strip_phase_bound {x : ℂ} (hx : x ∈ box p q) {z : ℝ} (hz : |z| ≤ 1.15) :
    ‖t.shape.rowT B i x z‖ ≤ 1e5 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hζ : ‖(z:ℂ)‖ ≤ 3.44 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
  rw [←rowZ_real]
  refine (rowP_bound hg.low (hg.fit_window hx) ?_ ?_ (inputZ_size h hs hx hζ i)).trans (by norm_num)
  · exact ((Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)).trans
      (strip_real_size h hs hg hi hR hq)
  exact (strip_im_phase hi hn hz).trans (hx.2.le.trans hq)

/-- Bound on a strip row at a real phase and complex cell coordinates. -/
theorem strip_cell_bound {x : ℝ} (hx : (x:ℂ) ∈ box p q) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 3.44) :
    ‖t.rowZ B i x ζ‖ ≤ 1e5 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  refine (rowP_bound hg.low (hg.fit_window hx) ?_ ?_ (inputZ_size h hs hx hζ i)).trans (by norm_num)
  · exact ((Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)).trans
      (strip_real_size h hs hg hi hR hq)
  exact strip_im_cell hi hn hζ

/-- The omitted observations of a strip row at a real phase. -/
theorem strip_omitted (hi' : hg.Inner I) {x : ℝ} (hx : x ∈ I) {z : ℝ} (hz : |z| ≤ 1.15) :
    ‖t.shape.rowC i x z-t.shape.rowT B i x z‖ ≤ 1e-37 := by
  have hU := hi'.mem hx
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hU
  have hζ : ‖(z:ℂ)‖ ≤ 3.44 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
  refine (row_tail hi'.wide hg.high (hi'.fit_cont hx) (fun y => hg.fit_bound (hi'.real_region hx y))
    ?_ ?_).1
  · have := (Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)
    exact (add_le_add this le_rfl).trans hR
  refine (strip_im_phase hi hn hz).trans ?_
  rw [Complex.ofReal_im,abs_zero]
  norm_num
end strip

/-- A strip row is entire in the cell coordinate. -/
theorem rowZ_diff (hg : t.shape.Good (box p q) B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ box p q) :
    Differentiable ℂ (t.rowZ B i x) := by
  have hT (k : ℕ) : Differentiable ℂ (T k) := fun z => (T_deriv k z).differentiableAt
  have hG : Holo (univ : Set (ℂ × ℝ)) (fun ζ _ => t.signalZ i x ζ) := by
    refine (Holo.sub (V := univ) (poly_holo (F := fun k _ _ => T k x) (G := fun k ζ _ => T k ζ)
      (fun k => Holo.const _) (fun k => Holo.entire (hT k)) 0 (t.cells i)) (Holo.const _))
  have hS : Differentiable ℂ (t.signalZ i x) := fun ζ =>
    ((hG.2 0) ζ (mem_univ _)).differentiableAt (by simp)
  have hX : Differentiable ℂ (t.inputZ i x) := by unfold inputZ; fun_prop
  have hf : Continuous (fun y : ℝ => t.shape.fit x (clamp B y)) :=
    hg.fit_holo.1.comp_continuous (f := fun y : ℝ => (x,clamp B y))
      (continuous_const.prodMk (clamp_cont B)) fun y =>
        ⟨hx,Or.inl (lt_of_le_of_lt (clamp_abs hg.low _) (by linarith))⟩
  have hK : Holo (univ : Set (ℂ × ℝ)) (fun ζ y =>
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ)) :=
    Shape.slopeK_holo (hG.sub (Holo.param hf)) ((Holo.param
      (Complex.continuous_ofReal.comp (clamp_cont B))).sub hG)
  have hI : Differentiable ℂ (fun ζ => ∫ y in (-B)..B,
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ)) :=
    fun ζ => holo_integral_at isOpen_univ (hK.1.mono (subset_univ _))
      (fun y _ => (hK.2 y).mono fun _ _ => mem_univ _) (mem_univ ζ)
  have he : t.rowZ B i x = fun ζ => 0.04*(t.signalZ i x ζ-t.inputZ i x ζ)+∫ y in (-B)..B,
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ) := by
    funext ζ
    rw [rowZ,rowP]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith only [hg.low])] at hy
    beta_reduce
    rw [clamp_same hy]
  rw [he]
  exact ((hS.sub hX).const_mul _).add hI

end Trial

theorem arc_strips (i : Fin 12) (h : i ≠ 0 ∧ i ≠ 11) :
    stripCheck arcTrial.a arcTrial.b 107 416 (arcTrial.cells i) = true := by
  have hh : ∀ i : Fin 12, i ≠ 0 ∧ i ≠ 11 →
      stripCheck arcTrial.a arcTrial.b 107 416 (arcTrial.cells i) = true := by decide +kernel
  exact hh i h
theorem wide_strips (i : Fin 13) :
    stripCheck wideTrial.a wideTrial.b 122 454 (wideTrial.cells i) = true := by
  have hh : ∀ i : Fin 13,
      stripCheck wideTrial.a wideTrial.b 122 454 (wideTrial.cells i) = true := by decide +kernel
  exact hh i

end Wits.Gaussian.V14.Interpolation.Extension
