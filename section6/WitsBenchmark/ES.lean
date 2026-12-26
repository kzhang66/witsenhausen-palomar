/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EU

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 10: a node between two cells, and a node beyond the outermost cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
/-- quotient of two approximations -/
theorem quot_err {g q W P n e : ℝ} (hq : 0 < q) (hP : 0 < P) (hG : |g-q| ≤ n*q) (h₁ : |W-P| ≤ e*P) (hn : 0 ≤ n) (he0 : 0 ≤ e) (he1 : e < 1) :
    |g/W-q/P| ≤ q/P*(n+e)/(1-e) := by
  have hWl : (1-e)*P ≤ W := by linarith [(abs_le.mp h₁).1]
  have hW' : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hP) hWl
  rw [show g/W-q/P = ((g-q)*P-q*(W-P))/(W*P) by field_simp; (try ring),abs_div,abs_of_pos (mul_pos hW' hP),div_le_iff₀ (mul_pos hW' hP)]
  have h₃ : |(g-q)*P-q*(W-P)| ≤ n*q*P+q*(e*P) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos hP]; exact mul_le_mul_of_nonneg_right hG hP.le
    · rw [abs_mul,abs_of_pos hq]; exact mul_le_mul_of_nonneg_left h₁ hq.le
  refine h₃.trans ?_
  have h₀ : q/P*(W*P) = q*W := by rw [div_mul_eq_mul_div,div_eq_iff hP.ne']; ring
  have h₄ : q/P*(n+e)/(1-e)*(W*P) = q*(n+e)*(W/(1-e)) := by
    rw [show q/P*(n+e)/(1-e)*(W*P) = q/P*(W*P)*(n+e)/(1-e) by ring,h₀]; ring
  rw [h₄]
  have h₅ : P ≤ W/(1-e) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc n*q*P+q*(e*P) = q*(n+e)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
/-- the leading factor of the ratio of two cell weights -/
theorem lm_ok {G₁ G₂ R : ℝ} {p₁ p₂ MR : ℕ} (h₁ : 1 ≤ p₁) (hg₁ : |G₁*2^100-p₁| ≤ (p₁:ℝ)/10^10) (hg₂ : |G₂*2^100-p₂| ≤ (p₂:ℝ)/10^10)
    (hR : |R*S-MR| ≤ (MR:ℝ)/2^20) :
    (⟨Nat.div (Nat.mul p₂ MR) p₁,0,Nat.add (Nat.shiftRight (Nat.div (Nat.mul p₂ MR) p₁) 16) 3⟩ : B3).Holds (G₂/G₁*R) := by
  have hp₁ : (1:ℝ) ≤ p₁ := by exact_mod_cast h₁
  have hd := div_le' (Nat.mul p₂ MR) p₁ h₁
  set q := Nat.div (Nat.mul p₂ MR) p₁
  have hq : (q:ℝ) ≤ 2^16*((Nat.shiftRight q 16:ℕ):ℝ)+2^16 := by
    have : Nat.shiftRight q 16 = q/2^16 := Nat.shiftRight_eq_div_pow _ _
    rw [this]
    have := Nat.lt_div_mul_add (a:=q) (b:=2^16) (by norm_num)
    have h : ((q:ℕ):ℝ) < ((q/2^16*2^16+2^16:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  unfold Holds B3.c
  push_cast [Nat.mul_eq,Nat.add_eq] at hd ⊢
  have a₁ := abs_le.mp hg₁; have a₂ := abs_le.mp hg₂; have a₃ := abs_le.mp hR
  have hG₁ : 0 < G₁*2^100 := by linarith
  have b₁ : (p₁:ℝ)*(1-1/10^10) ≤ G₁*2^100 := by linarith
  have b₁' : G₁*2^100 ≤ (p₁:ℝ)*(1+1/10^10) := by linarith
  have hp₂ : (0:ℝ) ≤ p₂ := Nat.cast_nonneg _
  have hMR : (0:ℝ) ≤ MR := Nat.cast_nonneg _
  have b₂ : (p₂:ℝ)*(1-1/10^10) ≤ G₂*2^100 := by linarith
  have b₂' : G₂*2^100 ≤ (p₂:ℝ)*(1+1/10^10) := by linarith
  have b₃ : (MR:ℝ)*(1-1/2^20) ≤ R*S := by linarith
  have b₃' : R*S ≤ (MR:ℝ)*(1+1/2^20) := by linarith
  have e : G₂/G₁*R*S = (G₂*2^100)*(R*S)/(G₁*2^100) := by
    have : G₁ ≠ 0 := by rintro rfl; simp at hG₁
    field_simp; (try ring)
  have hRS : 0 ≤ R*S := le_trans (by positivity) b₃
  have hG₂ : 0 ≤ G₂*2^100 := le_trans (by positivity) b₂
  have hpq : 0 ≤ (p₂:ℝ)*MR := by positivity
  have c₁ : G₂*2^100*(R*S) ≤ (p₂:ℝ)*MR*((1+1/10^10)*(1+1/2^20)) := by
    calc _ ≤ ((p₂:ℝ)*(1+1/10^10))*((MR:ℝ)*(1+1/2^20)) := mul_le_mul b₂' b₃' hRS (by positivity)
      _ = _ := by ring
  have c₂ : (p₂:ℝ)*MR*((1-1/10^10)*(1-1/2^20)) ≤ G₂*2^100*(R*S) := by
    calc _ = ((p₂:ℝ)*(1-1/10^10))*((MR:ℝ)*(1-1/2^20)) := by ring
      _ ≤ _ := mul_le_mul b₂ b₃ (mul_nonneg hMR (by norm_num)) hG₂
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [e,sub_zero]
  refine abs_le.mpr ⟨?_,?_⟩
  · have : (q:ℝ)-((Nat.shiftRight q 16:ℕ)+3) ≤ G₂*2^100*(R*S)/(G₁*2^100) := by
      rw [le_div_iff₀ hG₁]
      rcases le_total 0 ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3)) with h|h
      · have h₇ : ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*(1+1/10^10) ≤ q*((1-1/10^10)*(1-1/2^20)) := by linarith
        calc _ ≤ ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*((p₁:ℝ)*(1+1/10^10)) := mul_le_mul_of_nonneg_left b₁' h
          _ = (((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*(1+1/10^10))*p₁ := by ring
          _ ≤ (q*((1-1/10^10)*(1-1/2^20)))*p₁ := mul_le_mul_of_nonneg_right h₇ (by linarith)
          _ = (q*p₁)*((1-1/10^10)*(1-1/2^20)) := by ring
          _ ≤ (p₂:ℝ)*MR*((1-1/10^10)*(1-1/2^20)) := mul_le_mul_of_nonneg_right hd.1 (by norm_num)
          _ ≤ _ := c₂
      · exact (mul_nonpos_of_nonpos_of_nonneg h hG₁.le).trans (mul_nonneg hG₂ hRS)
    linarith
  · have : G₂*2^100*(R*S)/(G₁*2^100) ≤ (q:ℝ)+((Nat.shiftRight q 16:ℕ)+3) := by
      rw [div_le_iff₀ hG₁]
      calc _ ≤ (p₂:ℝ)*MR*((1+1/10^10)*(1+1/2^20)) := c₁
        _ ≤ (q*p₁+p₁)*((1+1/10^10)*(1+1/2^20)) := mul_le_mul_of_nonneg_right hd.2 (by norm_num)
        _ ≤ ((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*((p₁:ℝ)*(1-1/10^10)) := by
          have h₅ : (q:ℝ)*(1/2^16) ≤ (Nat.shiftRight q 16:ℕ)+1 := by linarith
          have h₆ : (q+1)*((1+1/10^10)*(1+1/2^20)) ≤ ((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*(1-1/10^10) := by linarith
          calc _ = (p₁:ℝ)*((q+1)*((1+1/10^10)*(1+1/2^20))) := by ring
            _ ≤ p₁*(((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*(1-1/10^10)) := mul_le_mul_of_nonneg_left h₆ (by linarith)
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b₁ (by positivity)
    linarith
section share
variable {m u : Fin 13 → Fin 48 → ℝ} {C : Fin 13 → ℝ} {y : ℝ} {l r : Fin 13}
/-- the total share of the cells which are not near -/
def Rest (m u : Fin 13 → Fin 48 → ℝ) (y : ℝ) (T : Finset (Fin 13)) : ℝ := ∑ c ∈ univ \ T, Sh m u y c
theorem Rest_pos (hm : ∀ c j, 0 < m c j) (T : Finset (Fin 13)) : 0 ≤ Rest m u y T := sum_nonneg fun c _ => (Sh_pos hm c).le
theorem two_shares (hm : ∀ c j, 0 < m c j) (hlr : l ≠ r) :
    |Sh m u y l-1/(1+Wt m u y r/Wt m u y l)| ≤ Rest m u y {l,r} ∧ |Sh m u y r-(1-1/(1+Wt m u y r/Wt m u y l))| ≤ Rest m u y {l,r} := by
  have h₁ := Sh_sum (u:=u) (y:=y) hm
  have h₂ : Rest m u y {l,r}+(Sh m u y l+Sh m u y r) = 1 := by
    rw [← h₁,← sum_sdiff (subset_univ ({l,r}:Finset (Fin 13))),sum_pair hlr]; rfl
  have hφ := Rest_pos (u:=u) (y:=y) hm {l,r}
  have hl := Wt_pos (u:=u) (y:=y) hm l
  have hr := Wt_pos (u:=u) (y:=y) hm r
  have hD := Dt_pos (u:=u) (y:=y) hm
  have h₃ : Sh m u y r = Wt m u y r/Wt m u y l*Sh m u y l := by unfold Sh; field_simp
  set U := Wt m u y r/Wt m u y l
  have hU : 0 < U := div_pos hr hl
  have h₄ : Sh m u y l = (1-Rest m u y {l,r})/(1+U) := by rw [eq_div_iff (by positivity)]; rw [h₃] at h₂; linarith
  constructor
  · rw [h₄,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 1+U),div_le_iff₀ (by positivity),show 1-Rest m u y {l,r}-1 = -Rest m u y {l,r} by ring,abs_neg,abs_of_nonneg hφ]
    nlinarith
  · rw [h₃,h₄,show U*((1-Rest m u y {l,r})/(1+U))-(1-1/(1+U)) = -(U*Rest m u y {l,r})/(1+U) by field_simp; (try ring),abs_div,abs_of_pos (by positivity : 0 < 1+U),
      div_le_iff₀ (by positivity),abs_neg,abs_of_nonneg (by positivity)]
    nlinarith
theorem Am_bound (hm : ∀ c j, 0 < m c j) (hu : ∀ c j, |u c j-C c| ≤ 0.1375) (c : Fin 13) : |Am m u C y c| ≤ 0.1375 := by
  have hW := Wt_pos (u:=u) (y:=y) hm c
  unfold Am
  rw [abs_div,abs_of_pos hW,div_le_iff₀ hW]
  unfold Wt
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_pos (mul_pos (hm c j) (gg_pos _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (hu c j) (mul_pos (hm c j) (gg_pos _)).le
theorem nu_rest (hm : ∀ c j, 0 < m c j) (hu : ∀ c j, |u c j-C c| ≤ 0.1375) (hC : ∀ c, |C c| ≤ 44.75) (T : Finset (Fin 13)) :
    |Nu m u C y l+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c)| ≤ 90*Rest m u y T := by
  rw [Nu_eq (C:=C) hm l,← sum_sdiff (subset_univ T)]
  rw [show -(∑ c ∈ univ \ T, Sh m u y c*(C c-C l+Am m u C y c)+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c))+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c) =
    -∑ c ∈ univ \ T, Sh m u y c*(C c-C l+Am m u C y c) by ring,abs_neg]
  unfold Rest; rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul,abs_of_pos (Sh_pos hm c),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Sh_pos hm c).le
  have h₁ := Am_bound (y:=y) hm hu c
  have h₂ := abs_add_le (C c-C l) (Am m u C y c)
  have h₃ := abs_sub (C c) (C l)
  linarith [hC c,hC l]
end share
/-- the three functionals of a cell -/
def fnc (m u : Fin 13 → Fin 48 → ℝ) (M UL UR : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) : Fin 3 → ℝ :=
  ![Jt m u y c,M c*((UL c-Mu m u y)*gg (y-UL c))/Dt m u y,M c*((UR c-Mu m u y)*gg (y-UR c))/Dt m u y]
/-- constants of a block between the cells `l` and `r`, seen from the sides `sl`, `sr` -/
structure PairOK (μ d : Fin 13 → Fin 48 → ℝ) (C M σ eL eR : Fin 13 → ℝ) (w : WD) (l r : Fin 13) (sl sr : ℝ) : Prop where
  ne : l ≠ r
  dl : CDok μ d (σ l) (eL l) (eR l) w.l l sl
  dr : CDok μ d (σ r) (eL r) (eR r) w.r r sr
  MR : |M r/M l*S-w.MR| ≤ (w.MR:ℝ)/2^20
  G : w.G.Holds (C r-C l)
section node
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ eL eR UL UR : Fin 13 → ℝ} {y : ℝ}
theorem lt_one {x : ℝ} {e : ℕ} (h₁ : x*S ≤ e) (h₂ : e < S) : x < 1 := by
  refine lt_of_mul_lt_mul_right ?_ S_pos.le
  rw [one_mul]; exact h₁.trans_lt (by exact_mod_cast h₂)
theorem sgB_ok {D : CD} {c : Fin 13} {s e f : ℝ} (h : CDok μ d (σ c) e f D c s) (n : ℕ) :
    (sgB D.neg (Nat.div (Nat.mul n S) 125)).Holds (s*((n:ℝ)/125)) ∧ |s*((n:ℝ)/125)| *S ≤ (Nat.add (Nat.div (Nat.mul n S) 125) 1:ℕ) := by
  have h₁ := div_le' (Nat.mul n S) 125 (by norm_num)
  rw [h.x n]
  set q := Nat.div (Nat.mul n S) 125
  push_cast [Nat.mul_eq,Nat.add_eq] at h₁ ⊢
  refine ⟨?_,by linarith⟩
  rcases h.s with h|h <;> rw [h.1,h.2] <;> unfold sgB Holds B3.c <;> push_cast <;> refine abs_le.mpr ⟨?_,?_⟩ <;> linarith
theorem jB_spec {Q : Nat → Prop} {Z : Prop} {ν x A B : ℝ} {nu xb : B3} {v : CV} {k : B3 → B3 → Nat} (h₁ : Z → nu.Holds ν) (h₂ : xb.Holds x)
    (hA : Z → v.A.Holds A) (hB : Z → v.B.Holds B) (hk : ∀ t j : B3, (Z → t.Holds (1+ν*x)) → (Z → j.Holds (1+ν*x+A*(x-ν)-B)) → Q (k t j)) :
    Q (jB nu xb v k) := by
  unfold jB
  apply fz_all; intro t ht₁ ht₂ _
  have ht : Z → t.Holds (1+ν*x) := fun z => by have := Holds.one.add ((h₁ z).mul h₂); unfold Holds at this ⊢; rwa [ht₁,ht₂]
  apply fz_all; intro j hj₁ hj₂ _
  apply hk t j ht
  intro z
  have := (ht z).add (((hA z).mul (h₂.add (h₁ z).neg)).add (hB z).neg)
  rw [show 1+ν*x+(A*(x+-ν)+-B) = 1+ν*x+A*(x-ν)-B by ring] at this
  unfold Holds at this ⊢; rwa [hj₁,hj₂]
theorem fun3_spec {Q : Nat → Prop} {Z : Prop} {D : CD} {c : Fin 13} {s x P : ℝ} {sh nu j : B3} {v : CV} {k : B3 → B3 → B3 → Nat}
    (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) (eL c) (eR c) D c s) (hL : |UL c-C c-eL c| ≤ σ c) (hR : |UR c-C c-eR c| ≤ σ c)
    (hx : y = C c+x) (h₁ : Z → sh.Holds (Sh m u y c)) (h₂ : Z → nu.Holds (Nu m u C y c))
    (h₃ : Z → j.Holds (1+Nu m u C y c*x+Am m u C y c*(x-Nu m u C y c)-Bm m u C y c)) (hv : Z → CVok m u C M y c (σ c) (eL c) (eR c) x P v)
    (hk : ∀ a0 a1 a2 : B3, (Z → a0.Holds (fnc m u M UL UR y c 0) ∧ a1.Holds (fnc m u M UL UR y c 1) ∧ a2.Holds (fnc m u M UL UR y c 2)) → Q (k a0 a1 a2)) :
    Q (fun3 D sh nu j v k) := by
  have hS := S_pos
  have hball {e τ : ℝ} {p q : ℕ} (h₁ : e*S = (p:ℝ)-q) (hτ : |τ-e| ≤ σ c) : (⟨p,q,D.sg⟩:B3).Holds τ := by
    unfold Holds; rw [show B3.c ⟨p,q,D.sg⟩ = e*S from h₁.symm,← sub_mul,abs_mul,abs_of_pos hS]
    rw [← hD.sg]; exact mul_le_mul_of_nonneg_right hτ hS.le
  unfold fun3
  apply fz_all; intro a0 ha₀ hr₀ _
  apply fz_all; intro el he₁ he₂ _
  apply fz_all; intro er hf₁ hf₂ _
  apply fz_all; intro a1 ha₁ hr₁ _
  apply fz_all; intro a2 ha₂ hr₂ _
  apply hk
  intro z
  have hv := hv z
  have e₀ := (h₁ z).mul (h₃ z)
  have hel : el.Holds (Nu m u C y c+(UL c-C c)) := by have := (h₂ z).add (hball hD.el hL); unfold Holds at this ⊢; rwa [he₁,he₂]
  have her : er.Holds (Nu m u C y c+(UR c-C c)) := by have := (h₂ z).add (hball hD.er hR); unfold Holds at this ⊢; rwa [hf₁,hf₂]
  have e₁ := (h₁ z).mul ((hv.gl _ hL).mul hel)
  have e₂ := (h₁ z).mul ((hv.gr _ hR).mul her)
  refine ⟨?_,?_,?_⟩
  · have : fnc m u M UL UR y c 0 = Sh m u y c*(1+Nu m u C y c*x+Am m u C y c*(x-Nu m u C y c)-Bm m u C y c) := by
      change Jt m u y c = _
      rw [Jt_eq (C:=C) h.m0 c,show y-C c = x by rw [hx]; ring]
    rw [this]; unfold Holds at e₀ ⊢; rwa [ha₀,hr₀]
  · have : fnc m u M UL UR y c 1 = Sh m u y c*(gg (y-UL c)*M c/Wt m u y c*(Nu m u C y c+(UL c-C c))) := by
      change M c*((UL c-Mu m u y)*gg (y-UL c))/Dt m u y = _
      rw [edge_eq (C:=C) h.m0 c (UL c) (h.M0 c)]; ring
    rw [this]; unfold Holds at e₁ ⊢; rwa [ha₁,hr₁]
  · have : fnc m u M UL UR y c 2 = Sh m u y c*(gg (y-UR c)*M c/Wt m u y c*(Nu m u C y c+(UR c-C c))) := by
      change M c*((UR c-Mu m u y)*gg (y-UR c))/Dt m u y = _
      rw [edge_eq (C:=C) h.m0 c (UR c) (h.M0 c)]; ring
    rw [this]; unfold Holds at e₂ ⊢; rwa [ha₂,hr₂]
theorem excess_ok : ∀ (L K : List ℕ), excess L K = 0 → ∀ i, L.getD i 0 ≤ K.getD i 0
  | [],_,_,i => by simp
  | a::L,K,h,i => by
    have h' : Nat.add (Nat.sub a (List.headD K 0)) (excess L (List.tailD K [])) = 0 := h
    simp only [Nat.add_eq,Nat.sub_eq] at h'
    have h₁ : a ≤ List.headD K 0 := by omega
    have h₂ := excess_ok L _ (by omega : excess L (List.tailD K []) = 0)
    cases i with
    | zero => cases K <;> simpa using h₁
    | succ i => have := h₂ i; cases K <;> simpa using this
/-- the packed node -/
def enc2 (F V W : FV) (L K : List ℕ) (p q n n' z : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul p (geo (Nat.mul n X))))
    (Nat.add (Nat.mul (Nat.pow Y 24) (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen W)))) (Nat.mul q (geo (Nat.mul n' X)))))
      (Nat.mul (Nat.pow Y 48) (Nat.add (packL X L) (Nat.add (Nat.mul (Nat.pow X 24) (packL X K)) (Nat.mul (Nat.pow X 48) z)))))
def f2 (a b : Fin 3 → ℝ) : Fin 6 → ℝ := ![a 0,a 1,a 2,b 0,b 1,b 2]
theorem nd_spec {Q : Nat → Prop} {w : WD} {l r : Fin 13} {sl sr : ℝ} {n n' T : ℕ} (h : Src m u μ d C M σ) (hw : PairOK μ d C M σ eL eR w l r sl sr)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hn : n ≤ 1100) (hn' : n' ≤ 1100)
    (hy : y = C l+sl*(n/125)) (hy' : y = C r+sr*(n'/125)) (hp : PHok (phT T n) n) (hq : PHok (phT T n') n') (hφ : Rest m u y {l,r}*S ≤ w.eF)
    (hk : ∀ F V W L K z, L.length = 24 → K.length = 24 → (z = 0 → phT T n < 2^101 → phT T n' < 2^101 →
      TestOK y (Mu m u y) (C l) (σ l) (eL l) (eR l) (sl*(n/125)) (phT T n/2^100) (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r)) F V L ∧
      TestOK y (Mu m u y) (C r) (σ r) (eL r) (eR r) (sr*(n'/125)) (phT T n'/2^100) (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r)) F W K ∧
      (∀ i : Fin 6, |f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r) i| *S ≤ w.FM.getD i 0) ∧
      (∀ a ∈ cen F, a < 2^52) ∧ (∀ a ∈ cen V, a < 2^52) ∧ (∀ a ∈ cen W, a < 2^52) ∧ (∀ a ∈ L, a < 2^225) ∧ ∀ a ∈ K, a < 2^225) →
      Q (enc2 F V W L K (phT T n) (phT T n') n n' z)) : Q (nd T w n n') := by
  have hS := S_pos
  unfold nd
  apply bnd_spec; apply bnd_spec
  generalize phT T n = p at hp hk ⊢
  generalize phT T n' = q at hq hk ⊢
  apply cellK_spec h hw.dl hn hy; intro vl hvl
  apply cellK_spec h hw.dr hn' hy'; intro vr hvr
  have hxl8 : |sl*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hw.dl.x n]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hxr8 : |sr*((n':ℝ)/125)| ≤ 8.85 := by
    rw [hw.dr.x n']; have : (n':ℝ) ≤ 1100 := by exact_mod_cast hn'
    linarith
  obtain ⟨hPl,hWl,-,-⟩ := cell_real h l hxl8 hy
  obtain ⟨hPr,hWr,-,-⟩ := cell_real h r hxr8 hy'
  have hηl := eta_pos (h.s0 l) (sl*((n:ℝ)/125))
  have hηr := eta_pos (h.s0 r) (sr*((n':ℝ)/125))
  have hεl : 0 ≤ eps (σ l) (sl*((n:ℝ)/125)) := by unfold eps; linarith
  have hεr : 0 ≤ eps (σ r) (sr*((n':ℝ)/125)) := by unfold eps; linarith
  have hgl := gg_even (hw.dl.x n)
  have hgr := gg_even (hw.dr.x n')
  have hG₁ := gg_pos (sl*((n:ℝ)/125))
  have hG₂ := gg_pos (sr*((n':ℝ)/125))
  have hshare := two_shares (u:=u) (y:=y) h.m0 hw.ne
  have hu (c j) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  have hnu := nu_rest (y:=y) (l:=l) h.m0 hu h.hull {l,r}
  rw [sum_pair hw.ne] at hnu
  have hNr : Nu m u C y r = Nu m u C y l+(C r-C l) := by unfold Nu; ring
  have hxbl := sgB_ok hw.dl n
  have hxbr := sgB_ok hw.dr n'
  have hWpl := Wt_pos (u:=u) (y:=y) h.m0 l
  have hWpr := Wt_pos (u:=u) (y:=y) h.m0 r
  have hMl := h.M0 l
  have hMr := h.M0 r
  set xl := sl*((n:ℝ)/125)
  set xr := sr*((n':ℝ)/125)
  set Pl := Po μ d l xl 0
  set Pr := Po μ d r xr 0
  unfold nd2
  apply bnd_spec
  have hlm := lm_ok hp.1 hp.2 hq.2 hw.MR
  rw [← hgl,← hgr] at hlm
  generalize Nat.div (Nat.mul q w.MR) p = lm at hlm ⊢
  apply fz_all; intro u0 hu₁ hu₂ _
  apply fz_all; intro u' hv₁ hv₂ _
  have hU : okc vl = 0 → okc vr = 0 → u'.Holds (Wt m u y r/Wt m u y l) := by
    intro z₁ z₂
    have vl' := hvl z₁
    have vr' := hvr z₂
    have h₁ : u0.Holds (gg xr/gg xl*(M r/M l)*Pr/Pl) := by
      have := (hlm.mul vr'.q).div vl'.q vl'.q0 vl'.q1; unfold Holds at this ⊢; rwa [hu₁,hu₂]
    have he1 : eps (σ l) xl < 1 := lt_one vl'.ep vl'.ep1
    have hq := quot_err hPr hPl hWr hWl hεr hεl he1
    have hρ : 0 < gg xr/gg xl*(M r/M l) := by positivity
    have h₂ : |Wt m u y r/Wt m u y l-gg xr/gg xl*(M r/M l)*Pr/Pl| ≤
        gg xr/gg xl*(M r/M l)*Pr/Pl*(eps (σ r) xr+eps (σ l) xl)/(1-eps (σ l) xl) := by
      rw [show Wt m u y r/Wt m u y l-gg xr/gg xl*(M r/M l)*Pr/Pl = gg xr/gg xl*(M r/M l)*(Wt m u y r/(M r*gg xr)/(Wt m u y l/(M l*gg xl))-Pr/Pl) by
        field_simp; (try ring),abs_mul,abs_of_pos hρ]
      refine (mul_le_mul_of_nonneg_left hq hρ.le).trans (le_of_eq (by ring))
    have h₃ : (wid u0 (rel (mag u0) (Nat.add vl.ep vr.ep) vl.ep)).Holds (Wt m u y r/Wt m u y l) := by
      apply h₁.wid
      refine (mul_le_mul_of_nonneg_right h₂ hS.le).trans ?_
      have hpos : 0 ≤ gg xr/gg xl*(M r/M l)*Pr/Pl := by positivity
      exact rel_ok hpos (by positivity) (by have := mag_ok h₁; rwa [abs_of_nonneg hpos] at this)
        (by push_cast [Nat.add_eq]; rw [add_mul]; linarith [vr'.ep,vl'.ep]) vl'.ep vl'.ep1
    unfold Holds at h₃ ⊢; rwa [hv₁,hv₂]
  -- the checks of this node
  let Z : Prop := okc vl = 0 ∧ okc vr = 0 ∧ u'.n = 0 ∧ u'.r < Nat.add S u'.p
  apply fz_all; intro s0 hs₁ hs₂ _
  have hs0 : Z → s0.Holds (1/(1+Wt m u y r/Wt m u y l)) := by
    intro z
    have h₁ : (⟨Nat.add S u'.p,0,u'.r⟩:B3).Holds (1+Wt m u y r/Wt m u y l) := by
      have := hU z.1 z.2.1
      unfold Holds B3.c at this ⊢
      rw [z.2.2.1] at this
      push_cast [Nat.add_eq] at this ⊢
      rwa [show (1+Wt m u y r/Wt m u y l)*S-(S+u'.p-0) = Wt m u y r/Wt m u y l*S-(u'.p-0) by ring]
    have := Holds.one.div h₁ rfl z.2.2.2
    unfold Holds at this ⊢; rwa [hs₁,hs₂]
  apply fz_all; intro shl ha₁ ha₂ _
  have hsl : Z → shl.Holds (Sh m u y l) := by
    intro z
    have := (hs0 z).wid (t:=w.eF) (x':=Sh m u y l) ((mul_le_mul_of_nonneg_right hshare.1 hS.le).trans hφ)
    unfold Holds at this ⊢; rwa [ha₁,ha₂]
  apply fz_all; intro shr' hb₁ hb₂ _
  have hsr : Z → shr'.Holds (Sh m u y r) := by
    intro z
    have := (Holds.one.add (hs0 z).neg).wid (t:=w.eF) (x':=Sh m u y r) ((mul_le_mul_of_nonneg_right (by rw [← sub_eq_add_neg]; exact hshare.2) hS.le).trans hφ)
    unfold Holds at this ⊢; rwa [hb₁,hb₂]
  unfold nd3
  apply fz_all; intro nl hc₁ hc₂ _
  have hnl : Z → nl.Holds (Nu m u C y l) := by
    intro z
    have := (((hsl z).mul (hvl z.1).A).add ((hsr z).mul (hw.G.add (hvr z.2.1).A))).neg.wid (t:=Nat.add (Nat.mul 128 w.eF) 1) (x':=Nu m u C y l) (by
      rw [show Nu m u C y l- -(Sh m u y l*Am m u C y l+Sh m u y r*(C r-C l+Am m u C y r)) =
        Nu m u C y l+(Sh m u y l*(C l-C l+Am m u C y l)+Sh m u y r*(C r-C l+Am m u C y r)) by ring]
      refine (mul_le_mul_of_nonneg_right hnu hS.le).trans ?_
      push_cast [Nat.add_eq,Nat.mul_eq]
      have : (0:ℝ) ≤ w.eF := Nat.cast_nonneg _
      rw [mul_assoc]; generalize Rest m u y _*(S:ℝ) = R at hφ ⊢
      linarith)
    unfold Holds at this ⊢; rwa [hc₁,hc₂]
  apply fz_all; intro nr hd₁ hd₂ _
  have hnr : Z → nr.Holds (Nu m u C y r) := by
    intro z; rw [hNr]; have := (hnl z).add hw.G; unfold Holds at this ⊢; rwa [hd₁,hd₂]
  apply bnd_spec; apply bnd_spec
  generalize Nat.div (Nat.mul n S) 125 = ql at hxbl ⊢
  generalize Nat.div (Nat.mul n' S) 125 = qr at hxbr ⊢
  unfold nd4
  apply jB_spec (Z:=Z) hnl hxbl.1 (fun z => (hvl z.1).A) (fun z => (hvl z.1).B); intro tl jl htl hjl
  apply jB_spec (Z:=Z) hnr hxbr.1 (fun z => (hvr z.2.1).A) (fun z => (hvr z.2.1).B); intro tr jr htr hjr
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw.dl (hL l) (hR l) hy hsl hnl hjl (fun z => hvl z.1); intro a0 a1 a2 hf₁
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw.dr (hL r) (hR r) hy' hsr hnr hjr (fun z => hvr z.2.1); intro a3 a4 a5 hf₂
  have hF : Z → ∀ i, ((⟨a0,a1,a2,a3,a4,a5⟩:FV).at i).Holds (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r) i) := by
    intro z i
    have h₁ := hf₁ z; have h₂ := hf₂ z
    fin_cases i
    exacts [h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]
  generalize (⟨a0,a1,a2,a3,a4,a5⟩:FV) = F at hF ⊢
  unfold nd5
  apply testK_spec (Z:=Z) h hw.dl hn hy hnl hxbl.1 htl hxbl.2 hp hF (fun z => hvl z.1); intro V L z₁ hl₁ ht₁ hz₁
  apply testK_spec (Z:=Z) h hw.dr hn' hy' hnr hxbr.1 htr hxbr.2 hq hF (fun z => hvr z.2.1); intro W K z₂ hl₂ ht₂ hz₂
  unfold nd6
  apply hk _ _ _ _ _ _ hl₁ hl₂
  intro hz hp1 hq1
  unfold szB at hz
  simp only [Nat.add_eq,Nat.sub_eq] at hz
  have hzz : Z := ⟨by omega,by omega,by omega,by simp only [Nat.add_eq]; omega⟩
  have hex : excess (mags F) w.FM = 0 := by omega
  have hsz : Nat.shiftRight (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F))) 52 = 0 := by omega
  have hsz' : z₁+z₂+(packL 1 (cen F)+packL 1 (mags F)) < 2^52 := by
    have e : Nat.shiftRight (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F))) 52 = (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F)))/2^52 := Nat.shiftRight_eq_div_pow _ _
    rw [e] at hsz; omega
  have hcF : ∀ a ∈ cen F, a < 2^52 := by
    simp only [packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have hmF : ∀ a ∈ mags F, a < 2^52 := by
    simp only [packL,hr,mags,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have el : vl.et < 2^41 := by
    have h₁ := (hvl hzz.1).ete; have h₂ := (hvl hzz.1).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have er : vr.et < 2^41 := by
    have h₁ := (hvr hzz.2.1).ete; have h₂ := (hvr hzz.2.1).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have s₁ := hz₁ (by omega) hp1 el hmF
  have s₂ := hz₂ (by omega) hq1 er hmF
  refine ⟨ht₁ hzz,ht₂ hzz,?_,hcF,s₁.1,s₂.1,s₁.2,s₂.2⟩
  intro i
  have h₁ := excess_ok _ _ hex i
  have h₂ := mag_ok (hF hzz i)
  refine h₂.trans ?_
  have h₃ : (mags F).getD i 0 = mag (F.at i) := by fin_cases i <;> rfl
  rw [← h₃]; exact_mod_cast h₁
theorem z3_ok : z3.Holds 0 := by simp [Holds,B3.c,z3]
theorem nd1_spec {Q : Nat → Prop} {w : WD} {l : Fin 13} {sl : ℝ} {n T : ℕ} (h : Src m u μ d C M σ) (hw : CDok μ d (σ l) (eL l) (eR l) w.l l sl)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hn : n ≤ 1100)
    (hy : y = C l+sl*(n/125)) (hp : PHok (phT T n) n) (hφ : Rest m u y {l}*S ≤ w.eF)
    (hk : ∀ F V L z, L.length = 24 → (z = 0 → phT T n < 2^101 →
      TestOK y (Mu m u y) (C l) (σ l) (eL l) (eR l) (sl*(n/125)) (phT T n/2^100) (f2 (fnc m u M UL UR y l) 0) F V L ∧
      (∀ i : Fin 6, |f2 (fnc m u M UL UR y l) 0 i| *S ≤ w.FM.getD i 0) ∧
      (∀ a ∈ cen F, a < 2^52) ∧ (∀ a ∈ cen V, a < 2^52) ∧ ∀ a ∈ L, a < 2^225) →
      Q (Nat.add (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul (phT T n) (geo (Nat.mul n X))))
        (Nat.mul (Nat.pow Y 48) (Nat.add (packL X L) (Nat.mul (Nat.pow X 48) z))))) : Q (nd1 T w n) := by
  have hS := S_pos
  unfold nd1
  apply bnd_spec
  generalize phT T n = p at hp hk ⊢
  apply cellK_spec h hw hn hy; intro vl hvl
  have hu (c j) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  have hnu := nu_rest (y:=y) (l:=l) h.m0 hu h.hull {l}
  rw [sum_singleton] at hnu
  have hr0 := Rest_pos (u:=u) (y:=y) h.m0 {l}
  have h1 : Rest m u y {l}+Sh m u y l = 1 := by
    rw [← Sh_sum (u:=u) (y:=y) h.m0,← sum_sdiff (subset_univ ({l}:Finset (Fin 13))),sum_singleton]; rfl
  have hxbl := sgB_ok hw n
  set xl := sl*((n:ℝ)/125)
  set Pl := Po μ d l xl 0
  let Z : Prop := okc vl = 0
  unfold ne2
  apply fz_all; intro shl ha₁ ha₂ _
  have hsl : shl.Holds (Sh m u y l) := by
    have := Holds.one.wid (t:=w.eF) (x':=Sh m u y l) (by
      rw [show Sh m u y l-1 = -Rest m u y {l} by linarith,abs_neg,abs_of_nonneg hr0]; exact hφ)
    unfold Holds at this ⊢; rwa [ha₁,ha₂]
  apply fz_all; intro nl hc₁ hc₂ _
  have hnl : Z → nl.Holds (Nu m u C y l) := by
    intro z
    have := (hsl.mul (hvl z).A).neg.wid (t:=Nat.add (Nat.mul 128 w.eF) 1) (x':=Nu m u C y l) (by
      rw [show Nu m u C y l- -(Sh m u y l*Am m u C y l) = Nu m u C y l+Sh m u y l*(C l-C l+Am m u C y l) by ring]
      refine (mul_le_mul_of_nonneg_right hnu hS.le).trans ?_
      push_cast [Nat.add_eq,Nat.mul_eq]
      have : (0:ℝ) ≤ w.eF := Nat.cast_nonneg _
      rw [mul_assoc]; generalize Rest m u y _*(S:ℝ) = R at hφ ⊢
      linarith)
    unfold Holds at this ⊢; rwa [hc₁,hc₂]
  apply bnd_spec
  generalize Nat.div (Nat.mul n S) 125 = ql at hxbl ⊢
  unfold ne4
  apply jB_spec (Z:=Z) hnl hxbl.1 (fun z => (hvl z).A) (fun z => (hvl z).B); intro tl jl htl hjl
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw (hL l) (hR l) hy (fun _ => hsl) hnl hjl (fun z => hvl z); intro a0 a1 a2 hf₁
  have hF : Z → ∀ i, ((⟨a0,a1,a2,z3,z3,z3⟩:FV).at i).Holds (f2 (fnc m u M UL UR y l) 0 i) := by
    intro z i
    have h₁ := hf₁ z
    fin_cases i
    exacts [h₁.1,h₁.2.1,h₁.2.2,z3_ok,z3_ok,z3_ok]
  generalize (⟨a0,a1,a2,z3,z3,z3⟩:FV) = F at hF ⊢
  apply testK_spec (Z:=Z) h hw hn hy hnl hxbl.1 htl hxbl.2 hp hF (fun z => hvl z); intro V L z₁ hl₁ ht₁ hz₁
  unfold ne6
  apply hk _ _ _ _ hl₁
  intro hz hp1
  unfold szB at hz
  simp only [Nat.add_eq,Nat.sub_eq] at hz
  have hzz : Z := by change okc vl = 0; omega
  have hex : excess (mags F) w.FM = 0 := by omega
  have hsz : Nat.shiftRight (z₁+(packL 1 (cen F)+packL 1 (mags F))) 52 = 0 := by omega
  have hsz' : z₁+(packL 1 (cen F)+packL 1 (mags F)) < 2^52 := by
    have e : Nat.shiftRight (z₁+(packL 1 (cen F)+packL 1 (mags F))) 52 = (z₁+(packL 1 (cen F)+packL 1 (mags F)))/2^52 := Nat.shiftRight_eq_div_pow _ _
    rw [e] at hsz; omega
  have hcF : ∀ a ∈ cen F, a < 2^52 := by
    simp only [packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have hmF : ∀ a ∈ mags F, a < 2^52 := by
    simp only [packL,hr,mags,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have el : vl.et < 2^41 := by
    have h₁ := (hvl hzz).ete; have h₂ := (hvl hzz).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have s₁ := hz₁ (by omega) hp1 el hmF
  refine ⟨ht₁ hzz,?_,hcF,s₁.1,s₁.2⟩
  intro i
  have h₁ := excess_ok _ _ hex i
  have h₂ := mag_ok (hF hzz i)
  refine h₂.trans ?_
  have h₃ : (mags F).getD i 0 = mag (F.at i) := by fin_cases i <;> rfl
  rw [← h₃]; exact_mod_cast h₁
end node
end
end Wits.Gaussian.V14.Red.EP
