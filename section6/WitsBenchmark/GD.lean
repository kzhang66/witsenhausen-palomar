/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.GC

@[expose] public section

/-! Lane D, glue D: all tests of `rowsD` give `RowsOk`. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0 Nd Gd Pd Cr Rs SC)
open PanD (yc no be be2 Th Rl Ll zt TabOk RowF PN Sp Mv Fo Pr CellOk StepOk KOk)
open PanD.R (Win uf φF φP Nr Rw)
open Wits.Gaussian.V14.Interpolation (node)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos cutVel blend exactDot)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rowPart lossFactor)
open Wits.Gaussian.V13.Flow (gauss)
variable {m : ℕ} {D : Desc m} {pt : ℕ → ℕ × ℕ} {B : ℕ → ℝ → ℝ} {t : List ℕ}

/-- **the free cut is straight**: only two coefficients, the usual size, and it is not centred at the phase; true for all 15 panels -/
def Desc.StraightCut (D : Desc m) : Prop := ∃ (c₀ c₁ : ℤ) (l : List ℤ), D.cuts D.k.castSucc.succ = c₀::c₁::l ∧ (∀ c ∈ l, c = 0) ∧ |c₀| ≤ 8*SC ∧
  (SC:ℤ) ≤ 10*c₁ ∧ c₁ ≤ 2*SC ∧ 1/100 ≤ D.h ∧ 0.1 ≤ (c₀:ℝ)/SC+(c₁:ℝ)/SC*D.x₀

/-! ### Lists -/
theorem f2_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hr⟩ := ih a ha; exact ⟨b,List.mem_cons_of_mem _ hb,hr⟩
theorem f2_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hr⟩ := ih a ha; exact ⟨b,List.mem_cons_of_mem _ hb,hr⟩
theorem f2_fin {α : Type} {n : ℕ} {R : α → Fin n → Prop} {l : List α} (h : List.Forall₂ R l (List.finRange n)) (d : α) (i : Fin n) : R (l.getD i.val d) i := by
  obtain ⟨h₁,h₂⟩ := List.forall₂_iff_get.mp h
  have hl : l.length = n := by rw [h₁,List.length_finRange]
  have := h₂ i.val (by omega) (by rw [List.length_finRange]; exact i.isLt)
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using this

/-! ### Points -/
def ds (m : ℕ) : Fin (m+1) → ℕ := fun i => i.val
theorem blend_abs {a b z : ℝ} (ha : |a| ≤ 50) (hb : |b| ≤ 50) (hz : |z| ≤ 1.15) : |blend a b z| ≤ 110 := by
  have h₁ : |1-z| ≤ 2.15 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have h₂ : |1+z| ≤ 2.15 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  unfold blend
  rw [abs_div,abs_two,div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a₁ := mul_le_mul h₁ ha (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul h₂ hb (abs_nonneg _) (by norm_num)
  linarith
theorem input_abs (hD : D.Good) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) : |(D.F v).input i z| ≤ 110 := by
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  exact blend_abs (hok i).facts.x₀ (hok i).facts.x₁ hz
theorem mv_ok {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} (hD : D.Good) (hV : Front D p shift Ts ps Ds V) : Mv shift fun v => (D.F v).shift := by
  refine ⟨hV.move,fun v hv => ?_⟩
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  exact (hok 0).shift.trans (by norm_num)
theorem sp_ok {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} (hD : D.Good) (hS : Sizes D) (hV : Front D p shift Ts ps Ds V) (i : Fin (m+1))
    {n : Nd} {z w : ℝ} (hz : |z| ≤ 1.15) (hn : NodeOk n z w) : Sp (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) n (D.off i z) (fun v => (D.F v).input i z/5) := by
  refine ⟨fun k => hV.site i n z w hz hn false k,fun v hv => ⟨(hS.off i z v hz hv).1,?_⟩⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]
  have := input_abs hD hv i hz
  norm_num; linarith
theorem kok {q : ℝ} {g : Gd} (h : Common q g) : KOk g.kc.f g.kc.c f₀ c₀ := by
  have e₁ : 1/(128*135*√(2*π)) = f₀ := by unfold f₀ uf; field_simp; (try ring)
  have e₂ : 1/(16*135*√(2*π)) = c₀ := by unfold c₀ uf; field_simp; (try ring)
  have h₁ := h.f
  have h₂ := h.c
  rw [e₁] at h₁; rw [e₂] at h₂
  have u := PanD.R.uf_pos
  have u' := PanD.R.uf_le
  have f0 : 0 ≤ f₀ ∧ f₀ ≤ 1/40000 := ⟨by unfold f₀; positivity,by unfold f₀; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩
  have c0 : 0 ≤ c₀ ∧ c₀ ≤ 1/5000 := ⟨by unfold c₀; positivity,by unfold c₀; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩
  have big : ∀ {k : ℕ} {a A : ℝ} {N : ℕ}, |(k:ℝ)/2^104-a| ≤ 1/2^104 → a ≤ A → (A+1/2^104)*2^104 ≤ (N:ℝ) → k ≤ N := fun {k a A N} h h' hN => by
    have := (abs_le.mp h).2
    have h₂ : (k:ℝ)/2^104 ≤ A+1/2^104 := by linarith
    rw [div_le_iff₀ (by positivity)] at h₂
    exact_mod_cast h₂.trans hN
  exact ⟨h₁,big h₁ f0.2 (by norm_num),h₂,big h₂ c0.2 (by norm_num),f0,c0⟩

/-! ### Conclusions at a point -/
theorem fo_concl (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) {E A : ℝ}
    (h : Fo (FF D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) E) (hE : E ≤ A) {v : ℝ} (hv : |v| ≤ 1) :
    |(D.F v).pointG (D.F v).grid i z| ≤ A+D.δ := by
  obtain ⟨s,hs,h₁⟩ := h v hv
  have h₂ := force_at hD hS hP hp hT hv i hz hs
  have k := (kap hD).1
  generalize PanD.Rv (fun n => FF D pt t i n v) s+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5) = Y at *
  have := abs_sub_abs_le_abs_sub ((D.F v).pointG (D.F v).grid i z) Y
  rw [abs_sub_comm] at this
  unfold Desc.δ
  norm_num at h₁ h₂ ⊢; linarith
/-- a packed price near the exact one -/
def Near' (D : Desc m) (i : Fin (m+1)) (z : ℝ) (u : ℕ) : Prop := PN u ∧ ∀ v : ℝ, |v| ≤ 1 → |PanD.val u v-(D.F v).cutCost (D.F v).grid i z| ≤ 9.4e-14+2e4*D.κ
theorem pr_concl (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) {u : ℕ}
    (h : Pr (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) u) : Near' D i z u := by
  refine ⟨h.1,fun v hv => ?_⟩
  obtain ⟨s,hs,h₁⟩ := h.2 v hv
  have h₂ := price_at' hD hS hP hp hT hv i hz hs
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  norm_num; linarith
/-- size of the exact prices at the ends -/
theorem cost_size (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1) :
    0 ≤ (D.F v).cutCost (D.F v).grid i z ∧ (D.F v).cutCost (D.F v).grid i z ≤ 240 := by
  have e₂ : (D.F v).cutCost (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))^2+∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.cutCost; rw [Wits.Gaussian.V13.FixedPath.real_row,if_neg (by simp)]
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  have h₁ := ((hok i).facts.effort z hz).le
  have h₁' : |(D.F v).r i z-((D.F v).input i z-(D.F v).shift)| ≤ 8.05 := by
    unfold Family.r Family.input
    change |Wits.Gaussian.V14.Outer.trial ((D.F v).cells i) (D.F v).phase z-blend (cutPos (D.F v).phase ((D.F v).cuts i.castSucc)) (cutPos (D.F v).phase ((D.F v).cuts i.succ)) z| ≤ 8.05 at h₁
    refine le_of_eq_of_le ?_ h₁
    congr 1; ring
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁' 2
  rw [sq_abs] at h₂
  have h₃ : 0 ≤ ∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := MeasureTheory.integral_nonneg fun y => by
    unfold rowPart; rw [if_neg (by simp)]; unfold lossFactor
    exact mul_nonneg (sq_nonneg _) (by rw [gauss_uf]; exact mul_nonneg PanD.R.uf_pos.le (exp_pos _).le)
  have h₄ := (int_at hD hS hp hv i (hz.trans (by norm_num))).2
  have cl := (rw_at hD hS hP hp hT hv i).cl
  have h₅ : |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j))| ≤ 230 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun j : ℤ => 0.4*1.6488*(1/135*(exp (-|(j:ℝ)/135-D.off i z v|)*(144+24* |(j:ℝ)/135-D.off i z v|+1* |(j:ℝ)/135-D.off i z v|^2)))) fun j hj => ?_).trans ?_)
    · have c := cl j hj
      rw [abs_mul,abs_mul,abs_of_pos PanD.R.uf_pos,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
      unfold PanD.R.φP
      rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
      have c₂ : |D.off i z v-ga D i v j| ≤ |(j:ℝ)/135-D.off i z v|+12 := by
        rw [show D.off i z v-ga D i v j = -((j:ℝ)/135-D.off i z v)-(ga D i v j-(j:ℝ)/135) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]; linarith
      have c₃ := pow_le_pow_left₀ (abs_nonneg _) c₂ 2
      have c₄ := mul_le_mul (PanD.R.bell_3 ((j:ℝ)/135-D.off i z v)) c₃ (by positivity) (by positivity)
      have c₅ := mul_le_mul PanD.R.uf_le c₄ (by positivity) (by norm_num)
      refine (mul_le_mul_of_nonneg_left c₅ (by norm_num : (0:ℝ) ≤ 1/135)).trans (le_of_eq (by ring))
    · rw [←mul_sum]
      have := PanD.R.exp_sum Win (D.off i z v) (P0:=144) (P1:=24) (P2:=1) (by norm_num) (by norm_num) (by norm_num)
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  rw [e₂]
  have h₆ := (abs_le.mp h₄).1
  have h₇ := (abs_le.mp h₅).2
  constructor
  · positivity
  · norm_num at h₂ h₆ ⊢; linarith

/-! ### One cell of the test -/
theorem rowsD_eq (g : Gd) (p : Pd) (G : ℕ) (Ss : List (List (List ℕ))) : Pan.rowsD g p G Ss = Pan.rowsG false g fun rows => Pan.prep g rows fun r =>
    Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift => Pan.fL false (Pan.combs Ts p.cuts) fun ps =>
      Pan.rowsAllD r g.nds Ts shift (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF G) p.cr p.cells ps ([]::Ss) 0 := by cases g; cases p; rfl
def d0 : Cr := ⟨0,0,0,0,false,0⟩
section
variable {g : Gd} {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} {Ss : List (List (List ℕ))} {ke ko : ℕ} {L : List (ℕ × ℕ)}
/-- conclusions for cell `n` -/
def Cc (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (g : Gd) (p : Pd) (ps : List ℕ) (V : Fin (m+1) → List ℕ) (n : ℕ) : Prop := ∀ i : Fin (m+1), i.val = n →
  CellOk (FF D pt t i) (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) (p.cr.getD i.val d0).eN (p.cr.getD i.val d0).eS (p.cr.getD i.val d0).st g.nds g.sp
def Pp (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (z : ℝ) (n u : ℕ) : Prop := ∃ i : Fin (m+1), i.val = n ∧
  Pr (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) u
theorem strip_abs (hD : D.Good) (k : ℕ) : |D.q*cos (node 24 k)| ≤ 1.15 := by
  rw [abs_mul,abs_of_nonneg (by linarith [hD.strip.1])]
  exact (mul_le_mul hD.strip.2 (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem step_ok (hD : D.Good) (hF : Fits D g p) (hT : TabOk (2^104::t)) (hV : Front D p shift Ts ps Ds V) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D)
    (hL : ∀ i ≤ m, PanD.Lists (Ss.getD (i+1) []) (Ss.getD (i+2) []) (Ss.getD i []) (([]::Ss).getD i []) (Rl t pt (D.c i)) (Ll t pt (D.c i)) (p1 (pt (D.c i))) (p2 (pt (D.c i))))
    (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Pan.Y1 = N0*PanD.zw t (2*i)) (j : ℕ) (hj : j < p.cr.length) :
    StepOk ⟨L,2^104,ke,ko,PanD.desc 0 20 (zt t),Pan.pcs (PanD.asc 0 20 (zt t)) 0 0 0 0,g.kc,g.sp,g.le,g.ri⟩ g.nds Ts shift (Cc D pt t g p ps V) (Pp D pt t (-1)) (Pp D pt t 1) (0+j)
      (p.cr.getD j d0) (p.cells.getD j []) (ps.getD j 0) (ps.getD (j+1) 0) (([]::Ss).getD j []) (([]::Ss).getD (j+1) []) (([]::Ss).getD (j+2) []) (([]::Ss).getD (j+3) []) := by
  intro k hh
  have hl : p.cr.length = m+1 := by rw [hF.cr.length_eq,List.length_finRange]
  set i : Fin (m+1) := ⟨j,by omega⟩ with hi
  have hij : i.val = j := rfl
  have hc := f2_fin hF.cr d0 i
  have hce : p.cells.getD j [] = D.cells i := by
    rw [hF.cells,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  rw [hij] at hc
  rw [hce,hc.1,hV.goV i] at hh
  have cm := hF.common
  obtain ⟨htl,htr⟩ := PanD.tab_rowF hT
  have hcv : D.c j = D.C i := c_val i
  have hso := PanD.sums_ok (t:=t) (pt:=pt) (c:=D.C i) (ke:=ke) htr htl (fun n h₁ h₂ => by
    obtain ⟨b₁,b₂⟩ := hp.win i h₁ h₂
    rw [p1_eq,p2_eq]
    exact ⟨(PanD.has_val (hP.first _ b₁ b₂)).1,(PanD.has_val (hP.second _ b₁ b₂)).1⟩) hk
  have hli := hL j (by omega)
  rw [hcv] at hli
  have sz := size_F hD hS hP hp hT i
  have key := PanD.rowD_ok (f:=g.kc.f) (c':=g.kc.c) (f₀:=f₀) (c₀:=c₀) (nds:=g.nds) (sp:=g.sp) hli hso (kok cm) (mv_ok hD hV) (by have := (hp.rng i).2; omega) sz.1 sz.2
    (fun n hn => by
      obtain ⟨b,_,hb⟩ := f2_left cm.nds n hn
      exact ⟨_,_,sp_ok hD hS hV i ((Wits.Gaussian.V14.Phase.Ellipse.Motion.nodes b).2.le.trans (by norm_num)) hb⟩)
    (fun n hn => by
      obtain ⟨b,_,hb⟩ := f2_left cm.sp n hn
      exact ⟨_,_,sp_ok hD hS hV i (strip_abs hD b) hb⟩)
    (sp_ok hD hS hV i (z:=-1) (by norm_num) cm.le) (sp_ok hD hS hV i (z:=1) (by norm_num) cm.ri) hh
  obtain ⟨h₁,u,w,h₂,h₃,h₄⟩ := key
  rw [zero_add]
  exact ⟨fun i' hi' => by rw [show i' = i from Fin.ext hi']; exact h₁,u,w,h₂,⟨i,rfl,h₃⟩,⟨i,rfl,h₄⟩⟩
end
end PanPlan
end
