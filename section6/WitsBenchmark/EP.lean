/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ED

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 6: one cell of the true source against the tabulated one. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
/-- the true rule `m,u` lies in the box around the table `μ,d` with cell centres `C`, cell masses `M` -/
structure Src (m u μ d : Fin 13 → Fin 48 → ℝ) (C M σ : Fin 13 → ℝ) : Prop where
  m0 : ∀ c j, 0 < m c j
  μ0 : ∀ c j, 0 < μ c j
  M0 : ∀ c, 0 < M c
  du : ∀ c j, |u c j-C c-d c j| ≤ σ c
  dm : ∀ c j, |m c j-M c*μ c j| ≤ 0.00471*(M c*μ c j)
  dd : ∀ c j, |d c j|+σ c ≤ 0.1375
  s0 : ∀ c, 0 ≤ σ c
  s1 : ∀ c, σ c ≤ 0.00088
  hull : ∀ c, |C c| ≤ 44.75
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ : Fin 13 → ℝ} {y x : ℝ}
def Po (μ d : Fin 13 → Fin 48 → ℝ) (c : Fin 13) (x : ℝ) (r : ℕ) : ℝ := ∑ j, μ c j*(cc (d c j)*Ex (x*d c j))*d c j^r
def eta (s x : ℝ) : ℝ := etaR s 0.1375 x
def eps (s x : ℝ) : ℝ := 1.00471*(1+eta s x)-1
theorem eta_pos {s : ℝ} (h : 0 ≤ s) (x : ℝ) : 0 < eta s x := by unfold eta etaR; positivity
theorem eta_small {s : ℝ} (h : 0 ≤ s) (h₁ : s ≤ 0.00088) (hx : |x| ≤ 8.85) : eta s x ≤ 0.02 := by
  unfold eta etaR
  have h₂ : s*(|x|+0.1375) ≤ 0.00088*(8.85+0.1375) := by gcongr
  have h₃ : (|x| *0.1375)^7 ≤ (8.85*0.1375)^7 := by gcongr
  norm_num at h₂ h₃ ⊢; linarith
theorem atom8 {s t t' : ℝ} (hx : |x| ≤ 8.85) (h₁ : s ≤ 0.00088) (ht : |t-t'| ≤ s) (ht' : |t'|+s ≤ 0.1375) :
    0 < cc t'*Ex (x*t') ∧ |gg (x-t)-gg x*(cc t'*Ex (x*t'))| ≤ eta s x*(gg x*(cc t'*Ex (x*t'))) := by
  have h₀ : 0 ≤ s := (abs_nonneg _).trans ht
  have h := atom (x:=x) (δ:=0.1375) (by nlinarith) ht ht' le_rfl (by
    have : s*(|x|+0.1375) ≤ 0.00088*(8.85+0.1375) := by gcongr
    linarith)
  refine ⟨h.1,?_⟩
  rw [gg_shift,← mul_sub,abs_mul,abs_of_pos (gg_pos x)]
  refine (mul_le_mul_of_nonneg_left h.2 (gg_pos x).le).trans (le_of_eq ?_)
  unfold eta; ring
theorem cell_real (h : Src m u μ d C M σ) (c : Fin 13) (hx : |x| ≤ 8.85) (hy : y = C c+x) :
    0 < Po μ d c x 0 ∧ |Wt m u y c/(M c*gg x)-Po μ d c x 0| ≤ eps (σ c) x*Po μ d c x 0 ∧
    |Am m u C y c-Po μ d c x 1/Po μ d c x 0| ≤ σ c+eps (σ c) x*(0.1375+|Po μ d c x 1/Po μ d c x 0|)/(1-eps (σ c) x) ∧
    |Bm m u C y c-Po μ d c x 2/Po μ d c x 0| ≤ 2*0.1375*σ c+eps (σ c) x*0.1375^2/(1-eps (σ c) x) := by
  have hM := h.M0 c
  have hg := gg_pos x
  have hη := eta_pos (h.s0 c) x
  have hη' := eta_small (h.s0 c) (h.s1 c) hx
  have hd (j : Fin 48) : |d c j| ≤ 0.1375 := by linarith [h.dd c j,h.s0 c]
  have hu (j : Fin 48) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  let w (j : Fin 48) : ℝ := m c j*gg (y-u c j)/(M c*gg x)
  let w' (j : Fin 48) : ℝ := μ c j*(cc (d c j)*Ex (x*d c j))
  have hw' (j : Fin 48) : 0 < w' j := mul_pos (h.μ0 c j) (atom8 hx (h.s1 c) (h.du c j) (h.dd c j)).1
  have hw (j : Fin 48) : |w j-w' j| ≤ eps (σ c) x*w' j := by
    have h₁ := atom8 hx (h.s1 c) (h.du c j) (h.dd c j)
    have h₂ := h.dm c j
    have hq := h₁.1
    set q := cc (d c j)*Ex (x*d c j)
    have hy' : y-u c j = x-(u c j-C c) := by rw [hy]; ring
    have h₃ : |gg (y-u c j)/gg x-q| ≤ eta (σ c) x*q := by
      rw [hy',show gg (x-(u c j-C c))/gg x-q = (gg (x-(u c j-C c))-gg x*q)/gg x by field_simp,abs_div,abs_of_pos hg,div_le_iff₀ hg]
      refine h₁.2.trans (le_of_eq (by ring))
    have h₄ : |m c j/M c-μ c j| ≤ 0.00471*μ c j := by
      rw [show m c j/M c-μ c j = (m c j-M c*μ c j)/M c by field_simp,abs_div,abs_of_pos hM,div_le_iff₀ hM]
      exact h₂.trans (le_of_eq (by ring))
    have h₅ := three (c:=1) (c':=1) (r:=0) (h.μ0 c j).le hq.le zero_le_one h₄ h₃ (by simp) (by norm_num) hη.le le_rfl
    have e : w j = m c j/M c*(gg (y-u c j)/gg x)*1 := by simp only [w]; field_simp
    rw [e,show w' j = μ c j*q*1 by simp only [w',mul_one,q]]
    refine h₅.trans (le_of_eq ?_)
    unfold eps; ring
  have he0 : 0 ≤ eps (σ c) x := by unfold eps; linarith
  have he1 : eps (σ c) x < 1 := by unfold eps; linarith
  have hs : ∑ j, w j = Wt m u y c/(M c*gg x) := by simp only [w,Wt,sum_div]
  have hs' : ∑ j, w' j = Po μ d c x 0 := by simp only [w',Po,pow_zero,mul_one]
  have hP : 0 < Po μ d c x 0 := by rw [← hs']; exact sum_pos (fun j _ => hw' j) univ_nonempty
  have hrat (f : Fin 48 → ℝ) : (∑ j, w j*f j)/(∑ j, w j) = (∑ j, m c j*gg (y-u c j)*f j)/Wt m u y c := by
    have hz : M c*gg x ≠ 0 := (mul_pos hM hg).ne'
    have hW := (Wt_pos (u:=u) (y:=y) h.m0 c).ne'
    rw [hs,show ∑ j, w j*f j = (∑ j, m c j*gg (y-u c j)*f j)/(M c*gg x) by
      rw [sum_div]; exact sum_congr rfl fun j _ => by simp only [w]; ring]
    field_simp
  refine ⟨hP,?_,?_,?_⟩
  · have := (mean_close (f:=fun _ => 0) (f':=fun _ => 0) (τ:=0) (ρ:=0) (A':=0) hw' hw he0 he1 (by simp) (by simp) (by simp)).2.1
    rwa [hs,hs'] at this
  · have := (mean_close (f:=fun j => u c j-C c) (f':=fun j => d c j) (τ:=σ c) (ρ:=0.1375+|Po μ d c x 1/Po μ d c x 0|)
      (A':=Po μ d c x 1/Po μ d c x 0) hw' hw he0 he1 (h.du c) (by rw [hs']; simp only [Po,pow_one,w'])
      (fun j => (abs_sub _ _).trans (add_le_add (hd j) le_rfl))).2.2.2
    rwa [hrat] at this
  · have hsq (j : Fin 48) : |(u c j-C c)^2-d c j^2| ≤ 2*0.1375*σ c := by
      rw [sq_sub_sq,abs_mul,mul_comm]
      have := abs_add_le (u c j-C c) (d c j)
      calc |u c j-C c-d c j| *|u c j-C c+d c j| ≤ σ c*(0.1375+0.1375) :=
            mul_le_mul (h.du c j) (this.trans (add_le_add (hu j) (hd j))) (abs_nonneg _) (h.s0 c)
        _ = _ := by ring
    have hd2 (j : Fin 48) : 0 ≤ d c j^2 ∧ d c j^2 ≤ 0.1375^2 := ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2⟩
    have hB : 0 ≤ Po μ d c x 2/Po μ d c x 0 ∧ Po μ d c x 2/Po μ d c x 0 ≤ 0.1375^2 := by
      constructor
      · exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw' j).le (hd2 j).1) hP.le
      · rw [div_le_iff₀ hP,← hs',mul_sum]
        exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd2 j).2 (hw' j).le
    have := (mean_close (f:=fun j => (u c j-C c)^2) (f':=fun j => d c j^2) (τ:=2*0.1375*σ c) (ρ:=0.1375^2)
      (A':=Po μ d c x 2/Po μ d c x 0) hw' hw he0 he1 hsq (by rw [hs']; simp only [Po,w'])
      (fun j => abs_le.mpr ⟨by linarith [(hd2 j).1,hB.2],by linarith [(hd2 j).2,hB.1]⟩)).2.2.2
    rwa [hrat] at this
/-- edge density over the cell weight -/
theorem edge_real (h : Src m u μ d C M σ) (c : Fin 13) (hx : |x| ≤ 8.85) (hy : y = C c+x) {t t' : ℝ}
    (ht : |t-C c-t'| ≤ σ c) (ht' : |t'|+σ c ≤ 0.1375) :
    |gg (y-t)*M c/Wt m u y c-cc t'*Ex (x*t')/Po μ d c x 0| ≤
      cc t'*Ex (x*t')/Po μ d c x 0*(eta (σ c) x+eps (σ c) x)/(1-eps (σ c) x) := by
  obtain ⟨hP,h₁,-,-⟩ := cell_real h c hx hy
  have h₂ := atom8 hx (h.s1 c) ht ht'
  rw [show x-(t-C c) = y-t by rw [hy]; ring] at h₂
  have hM := h.M0 c
  have hg := gg_pos x
  have hη := eta_pos (h.s0 c) x
  have hη' := eta_small (h.s0 c) (h.s1 c) hx
  have he0 : 0 ≤ eps (σ c) x := by unfold eps; linarith
  have he1 : eps (σ c) x < 1 := by unfold eps; linarith
  have hW := Wt_pos (u:=u) (y:=y) h.m0 c
  have hq := h₂.1
  set q := cc t'*Ex (x*t')
  set P := Po μ d c x 0
  set e := eps (σ c) x
  set n := eta (σ c) x
  set W := Wt m u y c/(M c*gg x) with hWd
  have hW' : 0 < W := by positivity
  have hWl : (1-e)*P ≤ W := by linarith [(abs_le.mp h₁).1]
  have hG : |gg (y-t)/gg x-q| ≤ n*q := by
    rw [show gg (y-t)/gg x-q = (gg (y-t)-gg x*q)/gg x by field_simp,abs_div,abs_of_pos hg,div_le_iff₀ hg]
    exact h₂.2.trans (le_of_eq (by ring))
  rw [show gg (y-t)*M c/Wt m u y c = gg (y-t)/gg x/W by rw [hWd]; field_simp; (try ring)]
  set g := gg (y-t)/gg x
  rw [show g/W-q/P = ((g-q)*P-q*(W-P))/(W*P) by field_simp; (try ring),abs_div,abs_of_pos (mul_pos hW' hP),div_le_iff₀ (mul_pos hW' hP)]
  have h₃ : |(g-q)*P-q*(W-P)| ≤ n*q*P+q*(e*P) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos hP]; exact mul_le_mul_of_nonneg_right hG hP.le
    · rw [abs_mul,abs_of_pos hq]; exact mul_le_mul_of_nonneg_left h₁ hq.le
  refine h₃.trans ?_
  have h1e : 1-e ≠ 0 := by linarith
  have h₄ : q/P*(n+e)/(1-e)*(W*P) = q*(n+e)*(W/(1-e)) := by
    rw [div_mul_eq_mul_div,div_eq_iff h1e,div_mul_eq_mul_div,mul_div_assoc',div_mul_cancel₀ _ h1e,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hP.ne']; ring
  rw [h₄]
  have h₅ : P ≤ W/(1-e) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc n*q*P+q*(e*P) = q*(n+e)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
end
end Wits.Gaussian.V14.Red.EP
