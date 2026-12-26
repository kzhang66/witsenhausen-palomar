/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Near
public import WitsBenchmark.V21Far_M

@[expose] public section

/-! Observed cells and ends, and the theorem for a whole block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {ι : Type} {h S : Sh} {σ : ι → ℝ} {P : Panel} {M : Marks P.S.L} {D : Data} {N : PanT} {g : Blk}

theorem unit_lo : ((1839796536686825612:ℕ):ℝ) ≤ unitR*2^62 ∧ unitR*2^62 ≤ ((1839796536686825614:ℕ):ℝ) := by
  have h₁ := abs_le.mp unit_close
  have h₂ : ((unitN:ℤ):ℝ) = 1839796536686825613 := by unfold unitN; norm_num
  rw [h₂] at h₁
  constructor <;> push_cast <;> linarith [h₁.1,h₁.2]

theorem phi_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {r : ι → ℝ} {R : T} (hR : In h M σ r R) :
    In h M σ (fun k => Real.exp (-(r k^2/2))*unitR) (phi h S g R) := by
  have h₁ := ((raw0 σ).mulm hf hσ hR hR).close (y:=fun k => -(r k*r k)) hf hσ fun k => by ring
  refine (gexp2_ok hf hS hs hσ hgm (F:=unitR) unit_small.1 (unit_small.2.trans (by norm_num)) unit_lo.1 unit_lo.2 h₁).congr fun k => ?_
  rw [mul_comm]; congr 2; ring

theorem fac_site (K R e : ℝ) (m : ℕ) : (m.factorial:ℝ)*siteC K R e m =
    K*(R/4)^m*(e*R+1)+m*(K*(R/4)^(m-1)*((R-e)/4))-((m*(m-1):ℕ):ℝ)*(1/2^4)*(K*(R/4)^(m-2)) := by
  rw [siteC_eq]
  match m with
  | 0 => simp [wR,w1R,w2R]
  | 1 => simp [wR,w1R,w2R]
  | m+2 =>
    have h₁ : 1 ≤ m+2 := by omega
    have h₂ : 2 ≤ m+2 := by omega
    have h₃ : m+2-1 = m+1 := by omega
    have h₄ : m+2-2 = m := by omega
    simp only [wR,w1R,w2R,h₁,h₂,h₃,h₄,if_true]
    have a₁ : ((m+2).factorial:ℝ) = (m+2)*((m+1)*(m.factorial:ℝ)) := by rw [Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
    have a₂ : ((m+1).factorial:ℝ) = (m+1)*(m.factorial:ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have a₃ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have a₄ : (m:ℝ)+1 ≠ 0 := by positivity
    have a₅ : (m:ℝ)+2 ≠ 0 := by positivity
    rw [a₁,a₂]
    push_cast
    field_simp
    (try ring)

theorem serT_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {K r e : ι → ℝ} {q0 q4 R4 : T} (h₀ : In h M σ (fun k => e k*r k+1) q0) (h₄ : In h M σ (fun k => (r k-e k)/4) q4)
    (hR : In h M σ (fun k => r k/4) R4) : ∀ (n m : ℕ) (v2 v1 v : T), (∃ x2, In h M σ x2 v2 ∧ ∀ k, ((m*(m-1):ℕ):ℝ)*x2 k = ((m*(m-1):ℕ):ℝ)*(K k*(r k/4)^(m-2))) →
      (∃ x1, In h M σ x1 v1 ∧ ∀ k, (m:ℝ)*x1 k = m*(K k*(r k/4)^(m-1))) → In h M σ (fun k => K k*(r k/4)^m) v →
      Fam n (serT h q0 q4 R4 n m v2 v1 v) (fun t q => In h M σ (fun k => ((m+t).factorial:ℝ)*siteC (K k) (r k) (e k) (m+t)) q) := by
  intro n
  induction n with
  | zero => intro m v2 v1 v _ _ _; exact Fam.nil
  | succ n ih =>
    intro m v2 v1 v h2 h1 hv
    obtain ⟨x2,a₂,b₂⟩ := h2
    obtain ⟨x1,a₁,b₁⟩ := h1
    refine Fam.cons ?_ ?_
    · have c₁ := mulT_ok hf hσ false m ((raw0 σ).mul1 hf hσ hv h₀) a₁ h₄
      have c₂ := linT_ok hσ true (c:=Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) (κ:=((m*(m-1):ℕ):ℝ)*(1/2^4)) (coef_ok (by
        rw [mul_assoc,half_coef hf (by rw [hf.s]; norm_num)]; exact (Nat.cast_mul _ _).symm)) c₁ a₂
      refine c₂.close hf hσ fun k => ?_
      rw [add_zero,fac_site]
      simp only [sg,cond_true,cond_false]
      linear_combination ((r k-e k)/4)*b₁ k-(1/2^4)*b₂ k
    · refine (ih (m+1) v1 v (mul h v R4) ⟨x1,a₁,fun k => ?_⟩ ⟨_,hv,fun k => by rw [Nat.add_sub_cancel]⟩ ((mul_ok hf hσ hv hR).congr fun k => by rw [pow_succ]; ring)).mono fun t q _ hq => ?_
      · rw [Nat.add_sub_cancel,show m+1-2 = m-1 by omega,Nat.cast_mul,mul_assoc,b₁ k,mul_assoc]
      · rwa [show m+(t+1) = m+1+t by omega]

theorem ser_head {q0 q4 R4 v2 v1 v : T} {n m : ℕ} (hg : good ((serT h q0 q4 R4 (n+1) m v2 v1 v).headD T.bad) = true) : q0 ≠ T.bad ∧ q4 ≠ T.bad ∧ v ≠ T.bad := by
  have hg' : good (close h 0 (linT h true (Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) 0 (mulT h false m (mulT h false 1 (raw 0) v q0) v1 q4) v2)) = true := hg
  have key : ∀ A : W, A = W.bad → good (close h 0 (linT h true (Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) 0 A v2)) = true → False := by
    intro A hA; subst hA; intro hh; exact absurd hh (by simp [linT,Wc,close,good,Tc])
  refine ⟨fun hb => ?_,fun hb => ?_,fun hb => ?_⟩ <;> subst hb <;> refine key _ ?_ hg'
  · rw [mulT_bad2]; rfl
  · rw [mulT_bad2]
  · rw [mulT_bad1]; rfl

theorem co_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {x : ι → ℝ} {R : T} (hR : In h M σ x R) (hb : R ≠ T.bad) (k : ι) : |x k| *2^56 ≤ (co h R:ℝ) := by
  have h₁ := mag_ok hσ hR hb k
  have h₂ : (co h R:ℝ) = (magT R:ℝ)*2^(56-h.s) := by show ((magT R <<< (56-h.s):ℕ):ℝ) = _; rw [Nat.shiftLeft_eq]; push_cast; rfl
  have h₃ : (2:ℝ)^56 = 2^h.s*2^(56-h.s) := by rw [←pow_add,hf.s]
  rw [h₂,h₃,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem tail2_eq (MT b R G x0 x1 : ℕ) : tail2 MT b R G x0 x1 = siteTail MT b ⟨0,0,0,0,0,R⟩ ⟨0,0,0,0,0,x0⟩ ⟨0,0,0,0,0,x1⟩ ⟨0,0,0,0,0,G⟩ := by
  have hm : ∀ r : ℕ, (⟨0,0,0,0,0,r⟩ : Q).mag = r := fun r => by simp [Q.mag,Q.hn]
  unfold tail2 tail3 siteTail
  simp only [hm,FR.expU_eq,FR.tailN_eq]
  rfl

theorem site2_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) {K r e : ι → ℝ} {q0 q4 R E G : T} {bz : ℕ} (hR : In h M σ r R) (hG : In h M σ K G) (hK : ∀ k, 0 ≤ K k)
    (h₀ : In h M σ (fun k => e k*r k+1) q0) (h₄ : In h M σ (fun k => (r k-e k)/4) q4) (hb : q0 ≠ T.bad → R ≠ T.bad) :
    Fam (P.MT+1) (site2 h P bz R E G q0 q4).1 (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (K k) (r k) (e k) m) q) ∧
    (good ((site2 h P bz R E G q0 q4).1.headD T.bad) = true → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ bz → |β| ≤ b →
      |K k*(((e k+β)*(r k-β)+1)*Real.exp (r k*β))-∑ m ∈ range (P.MT+1), siteC (K k) (r k) (e k) m*(4*β)^m| *2^56 ≤ ((site2 h P bz R E G q0 q4).2:ℝ)) := by
  constructor
  · have := serT_ok (K:=K) hf hσ h₀ h₄ (quart_ok hf hσ hR) (P.MT+1) 0 (T.mk h.O 0 0 0 0) (T.mk h.O 0 0 0 0) G ⟨_,zero_ok hf,fun k => by simp⟩ ⟨_,zero_ok hf,fun k => by simp⟩ (hG.congr fun k => by simp)
    exact this.mono fun t q _ hq => by rwa [Nat.zero_add] at hq
  · intro hg k b β hb₀ hb' hβ
    obtain ⟨g₀,g₄,gG⟩ := ser_head hg
    have bd : ∀ {x : ℝ} {c : ℕ}, |x| *2^56 ≤ (c:ℝ) → Mem P.S M 56 x ⟨0,0,0,0,0,c⟩ := fun hx => Mem.bound P.S M 56 (by rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)])
    have m₀ := bd (co_ok hf hσ h₀ g₀ k)
    have mR := bd (co_ok hf hσ hR (hb g₀) k)
    have mG := bd (co_ok hf hσ hG gG k)
    have m₄ : Mem P.S M 56 (r k-e k) ⟨0,0,0,0,0,Nat.mul 4 (co h q4)⟩ := bd (by
      have := co_ok hf hσ h₄ g₄ k
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
      have e₁ : ((Nat.mul 4 (co h q4):ℕ):ℝ) = 4*(co h q4:ℝ) := Nat.cast_mul 4 _
      rw [e₁]; linarith)
    have := siteTail_ok hP.fits hP.mt (hK k) mR m₀ m₄ mG hb₀ hb' hβ
    show _ ≤ ((tail2 P.MT bz (co h R) (co h G) (co h q0) (Nat.mul 4 (co h q4)):ℕ):ℝ)
    rw [tail2_eq]
    exact this

section rows
variable {y J : ι → ℝ} {Y Uw hw : T}
theorem site1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s)
    (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw) {i : ℕ} (hi : i < D.C) :
    Fam (P.MT+1) (site1 h S P g Uw hw Y (cellN N i)).1 (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m) q) ∧
    (good ((site1 h S P g Uw hw Y (cellN N i)).1.headD T.bad) = true → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |siteV D (y k) i β-∑ m ∈ range (P.MT+1), siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m*(4*β)^m| *2^56 ≤ ((site1 h S P g Uw hw Y (cellN N i)).2:ℝ)) := by
  have hC := hN.cell i hi
  have hR := diffT_ok hf hσ hY hC.U
  have he := off_ok (H:=fun k => D.mean (y k)) hf hσ hU hh hC.U
  have hG := phi_ok hf hS hs hσ hgm hR
  rw [←hN.bz i hi]
  refine site2_ok (E:=off h Uw hw (cellN N i).U) (K:=fun k => siteK D (y k) i) (r:=fun k => y k-D.U i) (e:=fun k => D.mean (y k)-(y k-D.U i)) hf hσ hP hR hG
    (fun k => mul_nonneg (Real.exp_pos _).le unit_small.1) (((raw0 σ).mul1 hf hσ he hR).one hf |>.close hf hσ fun k => by ring)
    (((((raw0 σ).shr hf hσ false (m:=2) (by norm_num) hR)).shr hf hσ true (m:=2) (by norm_num) he).close hf hσ fun k => by simp only [sg,cond_true,cond_false]; ring) fun hq hR' => hq ?_
  show close h 0 (conT h false h.u 0 (mulT h false 1 (raw 0) _ (diffT h Y (cellN N i).U))) = _
  rw [hR',mulT_bad2]; rfl

structure EndOK (h : Sh) (M : Marks P.S.L) (σ y J : ι → ℝ) (D : Data) (x : ℕ × Bool) (E : EndT) : Prop where
  q : In h M σ (fun k => priceV D (y k) x.1 x.2) E.q
  sp : Fam P.U E.sp (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c (endAt x.1 x.2)) q)
  g : In h M σ (fun k => 2*(priceV D (y k) x.1 x.2*((D.mean (y k)-(y k-D.v x.1 x.2))*(y k-D.v x.1 x.2)/2+1))) E.g

theorem end1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s)
    (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw) {d : List (ℕ × T)} {j : List ((ℕ × Bool) × T)}
    {c : ℕ} (hc : c < P.U) (e : Bool) (hsp : Fam P.U (speeds h P d j (endAt (cutAt P c) e)) (fun c' q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c') c' (endAt (cutAt P c) e)) q)) :
    EndOK h M σ y J D (cutAt P c,e) (end1 h S P N g Uw hw Y d j (cutAt P c,e)) := by
  have hv := hN.v c hc e
  have hr := diffT_ok hf hσ hY hv
  have ho := off_ok (H:=fun k => D.mean (y k)) hf hσ hU hh hv
  have hq := mul_ok hf hσ (phi_ok hf hS hs hσ hgm hr) ho
  refine ⟨hq,hsp,?_⟩
  exact (((raw0 σ).mul1 hf hσ hq (mul_ok hf hσ ho hr)).nat hf hσ false 2 hq).close hf hσ fun k => by
    simp only [sg,cond_false,priceV]; push_cast; ring
end rows

theorem allG_mem : ∀ {l : List T}, allG l = true → ∀ x ∈ l, good x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
    intro hl x hx
    have hl' : (good a && allG l) = true := hl
    rw [Bool.and_eq_true] at hl'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl'.1
    · exact ih hl'.2 x hx
theorem sumM_ge {α : Type} (q : α → T) (f : α → ℝ) : ∀ l : List α, (∀ x ∈ l, |f x| *2^56 ≤ (co h (q x):ℝ)) → (l.map fun x => |f x|).sum*2^56 ≤ (sumM h (l.map q):ℝ) := by
  intro l
  induction l with
  | nil => intro _; simp [sumM]
  | cons a l ih =>
    intro hl
    have h₁ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h₂ := hl a List.mem_cons_self
    have h₃ : (sumM h ((a::l).map q):ℝ) = co h (q a)+sumM h (l.map q) := by
      show ((Nat.add (co h (q a)) (sumM h (l.map q)):ℕ):ℝ) = _
      exact Nat.cast_add _ _
    rw [h₃,List.map_cons,List.sum_cons,add_mul]
    linarith

theorem speed_bound (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (hsr : g.src.Nodup) (f₀ : ℕ → ℝ) (jr : ℕ → Bool → ℝ) {Fd Fj : ℕ}
    (e₁ : (g.near.map fun i => |f₀ i|).sum*2^56 ≤ Fd) (e₂ : ∀ c < P.U, (g.src.map fun x => |if x.1 = c then jr c x.2 else 0|).sum*2^56 ≤ Fj)
    (od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1) (oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1) {i c : ℕ} (hi : i < D.C) (hc : c < P.U) :
    |jr c false+jr c true+∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i c)| ≤ (((Fd*4+Fj)/ONE+2:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have e₂ : (|jr c false| + |jr c true|)*2^56 ≤ Fj + 2 := by
    have h₁ := e₂ c hc
    have h₂ : (g.src.map fun x => |if x.1 = c then jr c x.2 else 0|).sum =
        (if (c,false) ∈ g.src then |jr c false| else 0) + (if (c,true) ∈ g.src then |jr c true| else 0) := by
      rw [←pair_sum g.src hsr c (fun e => |jr c e|)]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      split_ifs <;> simp
    rw [h₂] at h₁
    have h₃ : ∀ e, |jr c e| *2^56 ≤ (if (c,e) ∈ g.src then |jr c e| else 0)*2^56+1 := by
      intro e
      by_cases he : (c,e) ∈ g.src
      · rw [if_pos he]; linarith
      · rw [if_neg he]; linarith [oj c hc e he]
    have a₁ := h₃ false
    have a₂ := h₃ true
    rw [add_mul] at h₁ ⊢
    linarith
  have e₃ : (∑ j ∈ range D.C, |f₀ j|)*3*2^56 ≤ 3*(Fd:ℝ)+14 := by
    rw [keep_sum hn hn' (fun j => |f₀ j|)]
    have h₁ := omitted (C:=D.C) (l:=g.near) (f:=fun j => |f₀ j|) (c:=1/(3*2^56)) (by positivity)
      (fun j hj hnj => by
        rw [le_div_iff₀ (by positivity),abs_abs,←mul_assoc]
        exact od j hj hnj)
    have h₂ := (le_abs_self _).trans h₁
    have h₃ : (D.C:ℝ) ≤ 14 := by exact_mod_cast hP.small
    have h₄ : (∑ j ∈ range D.C, if j ∈ g.near then 0 else |f₀ j|)*3*2^56 ≤ D.C := by
      have := mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 3*2^56)
      calc
        _ = (∑ j ∈ range D.C, if j ∈ g.near then 0 else |f₀ j|)*(3*2^56) := by ring
        _ ≤ _ := this
        _ = _ := by field_simp
    rw [add_mul,add_mul]
    linarith
  have e₄ : |jr c false+jr c true+∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i c)| ≤ |jr c false| + |jr c true| + (∑ j ∈ range D.C, |f₀ j|)*3 := by
    refine (abs_add_three _ _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP.size i hi j (mem_range.mp hj) c hc) (abs_nonneg _)
  have e₅ := floor_two (Fd*4+Fj)
  refine le_of_mul_le_mul_right ?_ hp
  have := mul_le_mul_of_nonneg_right e₄ hp.le
  rw [add_mul] at this
  have h₀ : (0:ℝ) ≤ Fd := Nat.cast_nonneg _
  push_cast at e₅ ⊢
  linarith

/-- Everything the sums need to know about one evaluated block. -/
structure BlockOK (h : Sh) (P : Panel) (M : Marks P.S.L) (D : Data) (σ y J : ι → ℝ) (n : ℕ) (sl : List ℕ) (ol : List (ℕ × Bool)) (o : Out) : Prop where
  n : o.n = n
  site : Fam sl.length o.site (fun a l => ∀ i, sl[a]? = some i →
    Fam (P.MT+1) l (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m) q))
  sp : Fam sl.length o.sp (fun a l => ∀ i, sl[a]? = some i → Fam P.U l (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c i) q))
  rem : Fam sl.length o.rem (fun a r => ∀ i, sl[a]? = some i → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |siteV D (y k) i β-∑ m ∈ range (P.MT+1), siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m*(4*β)^m| *2^56 ≤ ((r:ℕ):ℝ))
  ends : Fam ol.length o.ends (fun a E => ∀ x, ol[a]? = some x → EndOK h M σ y J D x E)
  Jac : In h M σ J o.J
  far : ∀ k, (∀ i < D.C, i ∉ sl → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
      |Real.exp (-(β^2/2))*siteV D (y k) i β*D.speed (y k) (J k) (cutAt P c) c i| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ ol → ∀ c' < P.U,
      |priceV D (y k) (cutAt P c) e*D.speed (y k) (J k) (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ ol → |gradV D (y k) (J k) (cutAt P c) e| * 2^56 ≤ 64)

theorem near1_i (Y : T) (i : ℕ) : (near1 h N g Y i).i = i := by
  unfold near1; beta_reduce; cases moments h g (cellN N i) (diffT h Y (cellN N i).U); rfl

theorem out0_ok {y J : ι → ℝ} {Y Jq : T} {site : List ℕ} {obs : List (ℕ × Bool)} (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1)
    (hP : PanelOK P M D) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s) (hLM : 1 ≤ g.LM) (hG : SegOK P D ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩)
    (hY : In h M σ y Y) (hJ : In h M σ J Jq) (ok : (out0 h S P N g site obs Y Jq).ok = true) : BlockOK h P M D σ y J g.n site obs (out0 h S P N g site obs Y Jq) := by
  have hs' : h.s = 48 := hf.s
  have hU := (hN.cell g.win hG.win).U
  have hl : ∀ x ∈ mapL (near1 h N g Y) g.near, ∃ i, NearOK h M σ D y i x := by
    intro x hx
    rw [mapL_eq] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,near1_ok hf hσ hN hLM hY (hG.nearC i hi)⟩
  obtain ⟨t,ht⟩ := tilt_ex (g:=g) hf hσ _ hl
  set T2 := tiltT h g (mapL (near1 h N g Y) g.near) with hT2
  set Uw := (cellN N g.win).U with hUw
  set q : ℕ → NearT × T := fun i => (near1 h N g Y i,gauss h S g T2 (near1 h N g Y i).C.tau (near1 h N g Y i).R) with hq
  have hgs : gs h S g T2 (mapL (near1 h N g Y) g.near) = g.near.map q := by
    unfold gs; rw [mapL_eq,mapL_eq,List.map_map]; rfl
  have mq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (t k) i) (q i).2 := fun i hi =>
    ⟨near1_ok hf hσ hN hLM hY (hG.nearC i hi),gauss_G hf hS hs hσ hgm ht (near1_ok hf hσ hN hLM hY (hG.nearC i hi))⟩
  set den := close h 0 (denW h (g.near.map q) (raw h.u)) with hden
  set num := close h 0 (numW h g Uw (g.near.map q) (raw h.u)) with hnum
  set iv := inv h (lit h g.fd) den with hiv
  set hw := mul h num iv with hhw
  set V := mul h Jq iv with hV'
  set dq : ℕ → T := fun i => cutT h (colE h V (q i).1.R (q i).1.p0 (q i).1.p1 (q i).1.p2 (q i).2 (off h Uw hw (q i).1.C.U)) with hdq
  set jq : ℕ × Bool → T := fun x => jump1 h S g Y T2 Uw hw V (knotN N (getL 0 P.cuts x.1) x.2) with hjq
  have hcols : cols h Uw hw V (g.near.map q) = g.near.map fun i => (i,dq i) := by
    unfold cols; rw [mapL_eq,List.map_map]
    refine List.map_congr_left fun i _ => ?_
    show ((near1 h N g Y i).i,_) = _
    rw [near1_i]
  have hjumps : jumps h S P N g Y T2 Uw hw V = g.src.map fun x => (x,jq x) := by unfold jumps; rw [mapL_eq]
  have hO : out0 h S P N g site obs Y Jq = out4 h S P N g site obs Y Jq T2 Uw hw V (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) := by
    rw [←hcols,←hjumps]
    show out2 h S P N g site obs Y Jq T2 Uw (gs h S g T2 (mapL (near1 h N g Y) g.near)) = _
    rw [hgs]; rfl
  rw [hO] at ok ⊢
  unfold out4 at ok ⊢
  beta_reduce at ok ⊢
  have ok₁ : (allG (mapL (fun x : List T × ℕ => x.1.headD T.bad) (mapL (fun i => site1 h S P g Uw hw Y (cellN N i)) site)) &&
    farT h P g site obs Y Jq T2 hw V (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x))) = true := ok
  rw [mapL_eq,mapL_eq,List.map_map] at ok₁
  clear ok
  rw [mapL_eq,mapL_eq,mapL_eq,mapL_eq,mapL_eq,List.map_map,List.map_map]
  rw [Bool.and_eq_true] at ok₁
  obtain ⟨gs₁,ft⟩ := ok₁
  unfold farT at ft
  simp only [mapL_eq,List.map_map] at ft
  have ft' : ((good Y = true ∧ good Jq = true) ∧ (good T2 = true ∧ good hw = true)) ∧ ((good V = true ∧ (allG (g.near.map dq) = true ∧ allG (g.src.map jq) = true)) ∧
      farOK P ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩ (coarse h 0 Y) (coarse h 0 Jq) (coarse h 1 T2) (coarse h 0 hw) (coarse h 0 V)
        ((sumM h (g.near.map dq)*4+sumM h (g.src.map jq))/ONE+2) = true) := by
    have := ft
    simp only [Bool.and_eq_true] at this
    exact this
  obtain ⟨⟨⟨gY,gJ⟩,gT,gw⟩,⟨gV,gd,gj⟩,fo⟩ := ft'
  set s : ℕ := (sumM h (g.near.map dq)*4+sumM h (g.src.map jq))/ONE+2 with hsdef
  have F := farOK_ok hP fo
  have mem0 : ∀ {x : ι → ℝ} {R : T}, In h M σ x R → good R = true → ∀ k, Mem P.S M 56 (x k) (coarse h 0 R) := fun hR hg k => by
    have := coarse_ok hf hσ M (e:=0) (by rw [hs']; norm_num) hR hg k
    simpa using this
  have cY := mem0 hY gY
  have cJ := mem0 hJ gJ
  have cT : ∀ k, Mem P.S M 56 (t k) (coarse h 1 T2) := fun k => by
    have := coarse_ok hf hσ M (e:=1) (by rw [hs']; norm_num) ht gT k
    have e : 2*t k/2^1 = t k := by ring
    rwa [e] at this
  -- denominator
  have big : ∀ a : ℕ, 200 ≤ 50000*((a+1)*4) := fun a => by omega
  have bigr : (200:ℝ) ≤ ((50000*(((coarse h 0 V).mag/ONE+1)*4):ℕ):ℝ) := by exact_mod_cast big _
  have dOK := den_ok2 hf hσ hP hG.near hG.nearC q mq fun k i hi hni => by
    rw [D.den_term (y k) (t k) i]
    exact omit_cell hP (cY k) (cT k) hi (lt_of_lt_of_le (by norm_num) (big _)) (F.source.cell i hi hni) (F:=1) (fun k => by simp) zero_le_one (by linarith)
  have nOK := num_ok2 hf hσ hP hG.near hG.nearC q hU mq fun k i hi hni => by
    rw [D.num_term (y k) (t k) g.win i]
    refine omit_cell hP (cY k) (cT k) hi (lt_of_lt_of_le (by norm_num) (big _)) (F.source.cell i hi hni) (F:=92) (fun k => ?_) (by norm_num) ?_
    · have h₁ := hP.centre g.win hG.win
      have h₂ := hP.node i hi k
      calc
        _ ≤ |D.U g.win| + |D.u i k| := abs_sub _ _
        _ ≤ 92 := by linarith
    · linarith
  obtain ⟨iOK,iNE⟩ := inv_ok hf hσ (lit_ok hf g.fd) dOK
  have ne := iNE (mul_good gV).2
  have hOK : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw := (mul_ok hf hσ nOK iOK).congr fun k => by
    rw [D.mean_eq (y k) (t k) g.win (ne k)]; ring
  have vOK : In h M σ (fun k => J k/D.den (y k) (t k)) V := (mul_ok hf hσ hJ iOK).congr fun k => by ring
  have rf := fun k => row_far (y:=y k) (J:=J k) (T:=t k) hP hG (cY k) (cJ k) (cT k) (mem0 hOK gw k) (mem0 vOK gV k) F
  -- columns and ends
  have md : ∀ i ∈ g.near, In h M σ (fun k => colV D (y k) (J k) (t k) i) (dq i) := fun i hi =>
    cutT_ok hf hσ (colE_ok (H:=fun k => D.mean (y k)) hf hσ (mq i hi).1 (mq i hi).2 (off_ok hf hσ hU hOK (mq i hi).1.C.U) vOK)
  have mj : ∀ x ∈ g.src, x.1 < P.U → In h M σ (fun k => 5*(sg x.2*jumpV P D (y k) (J k) (t k) x.1 x.2)) (jq x) := fun x _ hx => by
    have := jump1_ok (H:=fun k => D.mean (y k)) hf hS hs hσ hgm hN ht hY hU hOK vOK hx x.2
    have e : jq x = jump1 h S g Y T2 Uw hw V (knotN N (cutAt P x.1) x.2) := by simp only [hjq]; rw [getL_eq]; rfl
    rw [e]
    refine this.congr fun k => ?_
    unfold jumpV
    cases x.2 <;> simp [sg]
  have speedOK : ∀ i < D.C, Fam P.U (speeds h P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) i)
      (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c i) q) := fun i hi =>
    (speeds_ok2 hf hσ hP hG.near hG.nearC hG.src hi (fun i k => colV D (y k) (J k) (t k) i) (fun c e k => jumpV P D (y k) (J k) (t k) c e) dq jq md mj
      (fun k => (rf k).2.1) (fun k => (rf k).2.2)).mono fun c q _ hq => hq.congr fun k => speed_val P D (y k) (J k) (t k) i c
  have speedB : ∀ k, ∀ i < D.C, ∀ c < P.U, |D.speed (y k) (J k) (cutAt P c) c i| ≤ (s:ℝ) := by
    intro k i hi c hc
    rw [←speed_val P D (y k) (J k) (t k) i c]
    refine speed_bound hP hG.near hG.nearC hG.src _ _ (sumM_ge dq _ _ fun i hi => co_ok hf hσ (md i hi) (good_ne (allG_mem gd _ (List.mem_map_of_mem hi))) k)
      (fun c hc => sumM_ge jq _ _ fun x hx => ?_) (rf k).2.1 (rf k).2.2 hi hc
    by_cases hxc : x.1 = c
    · have h₁ := co_ok hf hσ (mj x hx (hxc ▸ hc)) (good_ne (allG_mem gj _ (List.mem_map_of_mem hx))) k
      rw [abs_mul,abs_mul,sg_abs,hxc,abs_of_pos (by norm_num : (0:ℝ) < 5)] at h₁
      rw [if_pos hxc]
      have : 0 ≤ |jumpV P D (y k) (J k) (t k) c x.2| *2^56 := by positivity
      linarith
    · rw [if_neg hxc]; simp
  have some_eq : ∀ {α : Type} {l : List α} {a : ℕ} {i i' : α}, l[a]? = some i → l[a]? = some i' → i = i' := fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
  constructor
  · rfl
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact (site1_ok hf hS hs hσ hP hN hgm hY hU hOK (hG.siteC i (List.mem_of_getElem? hi))).1
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact speedOK i (hG.siteC i (List.mem_of_getElem? hi))
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact (site1_ok hf hS hs hσ hP hN hgm hY hU hOK (hG.siteC i (List.mem_of_getElem? hi))).2 (allG_mem gs₁ _ (List.mem_map_of_mem (List.mem_of_getElem? hi)))
  · refine (Fam.self obs).map _ fun a x _ hx x' hx' => ?_
    obtain rfl := some_eq hx hx'
    obtain ⟨c,hc,hcx⟩ := hG.obs x (List.mem_of_getElem? hx)
    obtain ⟨f',e⟩ := x
    obtain rfl : cutAt P c = f' := hcx
    have h₃ := hP.cut c hc
    exact end1_ok hf hS hs hσ hN hgm hY hU hOK hc e (speedOK _ (by unfold endAt; cases e <;> simp <;> omega))
  · exact cutT_ok hf hσ hJ
  · intro k
    exact row_concl hP (cY k) (rf k).1 F (by rw [hsdef]; exact Nat.le_add_left _ _) (speedB k)

theorem blockT_ok {f : Fm} {site : List ℕ} {obs : List (ℕ × Bool)} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hF : FmFits h f P.S) (hσ : ∀ i, |σ i| ≤ 1)
    (hP : PanelOK P M D) (hgm : g.gm < h.s) (hLM : 1 ≤ g.LM) (hG : SegOK P D ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) {j : ι → ℤ}
    (hj : ∀ i, 2*(j i:ℝ) = (2*g.j0+g.n-1)+g.n*σ i) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps)
    (ok : (blockT h S P (panT h f P) g site obs).ok = true) :
    BlockOK h P M D σ (fun i => shiftY P e₀ δ (j i)) (fun i => shiftJ P δ (j i)) g.n site obs (blockT h S P (panT h f P) g site obs) := by
  have h₁ := shiftT_ok (g:=g) hf hnb hS hs hP.fits hF hσ hH hn hgm hj h₀ hδ
  have e : blockT h S P (panT h f P) g site obs = out0 h S P (panT h f P) g site obs (close h 0 (shiftT h S P (panT h f P) g).1) (close h 0 (shiftT h S P (panT h f P) g).2) := by
    unfold blockT; cases shiftT h S P (panT h f P) g; rfl
  rw [e] at ok ⊢
  exact out0_ok hf hS hs hσ hP (panT_ok hf hnb hF hP) hgm hLM hG (h₁.1.close hf hσ fun _ => rfl) (h₁.2.close hf hσ fun _ => rfl) ok
end W22
