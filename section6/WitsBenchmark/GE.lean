/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.GD

@[expose] public section

/-! Lane D, the layer of the rows. -/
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
variable {m : ℕ} {D : Desc m}

/-! ### The free cut -/
theorem eval_zero (x : ℝ) : ∀ (l : List ℤ) (k : ℕ), (∀ c ∈ l, c = 0) → Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate k l = 0
  | [], _, _ => rfl
  | a::l, k, h => by
    show Wits.Gaussian.V14.Outer.cheb k x*Wits.Gaussian.V14.Outer.ordinate a+Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate (k+1) l = 0
    rw [eval_zero x l (k+1) fun c hc => h c (List.mem_cons_of_mem _ hc),h a List.mem_cons_self]
    unfold Wits.Gaussian.V14.Outer.ordinate; norm_num
theorem dot_zero (F : ℕ → ℝ) : ∀ (l : List ℤ) (k : ℕ), (∀ c ∈ l, c = 0) → exactDot F k l = 0
  | [], _, _ => rfl
  | a::l, k, h => by
    show F k*Wits.Gaussian.V14.Outer.ordinate a+exactDot F (k+1) l = 0
    rw [dot_zero F l (k+1) fun c hc => h c (List.mem_cons_of_mem _ hc),h a List.mem_cons_self]
    unfold Wits.Gaussian.V14.Outer.ordinate; norm_num
theorem sc_eq (c : ℤ) : Wits.Gaussian.V14.Outer.ordinate c = (c:ℝ)/SC := rfl
theorem pos_straight {c₀ c₁ : ℤ} {l : List ℤ} (h : ∀ c ∈ l, c = 0) (x : ℝ) : cutPos x (c₀::c₁::l) = (c₀:ℝ)/SC+(c₁:ℝ)/SC*x := by
  show 1*Wits.Gaussian.V14.Outer.ordinate c₀+(x*Wits.Gaussian.V14.Outer.ordinate c₁+Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate 2 l) = _
  rw [eval_zero x l 2 h,sc_eq,sc_eq]; ring
theorem vel_straight {c₀ c₁ : ℤ} {l : List ℤ} (h : ∀ c ∈ l, c = 0) (x d : ℝ) : cutVel x d (c₀::c₁::l) = d*((c₁:ℝ)/SC) := by
  show 0*Wits.Gaussian.V14.Outer.ordinate c₀+(d*Wits.Gaussian.V14.Outer.ordinate c₁+exactDot (Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence.tangent x d) 2 l) = _
  rw [dot_zero _ l 2 h,sc_eq,sc_eq]; ring
/-- the weight of the free cut changes along the panel -/
theorem varies {a b w : ℝ} (ha : 0.1 ≤ a) (hb : a+0.001 ≤ b) (hb' : b ≤ 11) (hw : 0.1 ≤ w) :
    1/2^40 ≤ |exp (-((b/5)^2/2))*w-exp (-((a/5)^2/2))*w| := by
  have h₁ : 4e-6 ≤ (b/5)^2/2-(a/5)^2/2 := by nlinarith
  have h₂ : (b/5)^2/2 ≤ 3 := by nlinarith
  have h₃ : exp (-((a/5)^2/2)) = exp (-((b/5)^2/2))*exp ((b/5)^2/2-(a/5)^2/2) := by rw [←exp_add]; congr 1; ring
  have h₄ := add_one_le_exp ((b/5)^2/2-(a/5)^2/2)
  have h₅ : 1/27 ≤ exp (-((b/5)^2/2)) := by
    refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg h₂))
    have e : exp (-3) = (exp 1)⁻¹^3 := by rw [←exp_neg,←exp_nat_mul]; norm_num
    rw [e]
    have : (1:ℝ)/3 ≤ (exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (exp_pos _) (exp_one_lt_d9.le.trans (by norm_num))
    exact (by norm_num : (1:ℝ)/27 = (1/3)^3).trans_le (pow_le_pow_left₀ (by norm_num) this 3)
  rw [h₃,abs_sub_comm,show ∀ E F : ℝ, E*F*w-E*w = E*((F-1)*w) by intros; ring]
  refine le_trans ?_ (le_abs_self _)
  have h₆ := mul_le_mul h₅ (mul_le_mul (show (4e-6:ℝ) ≤ exp ((b/5)^2/2-(a/5)^2/2)-1 by linarith) hw (by norm_num) (by linarith)) (by norm_num) (exp_pos _).le
  exact le_trans (by norm_num) h₆

/-- `RowsOk` with the 25 strip points only: in `RowsOk` the binder `k ≤ 24` of the strip runs over the REAL numbers (`node n (x : ℝ)`), which
no test at 25 points can give -/
structure RowsN {m : ℕ} (D : Desc m) : Prop where
  nodes : ∀ v, |v| ≤ 1 → ∀ i j, |(D.F v).pointG (D.F v).grid i (ruleNode j)| ≤ D.eN i+D.δ
  strip : ∀ v, |v| ≤ 1 → ∀ i, D.track i → ∀ k : ℕ, k ≤ 24 → |(D.F v).pointG (D.F v).grid i (D.q*cos (node 24 k))| ≤ D.eS+D.δ
  jump : ∀ v, |v| ≤ 1 → ∀ i, i ≠ D.k → |(D.F v).jump (D.F v).grid i| ≤ D.eJ i+2*D.δ
  free : ∀ v, |v| ≤ 1 → |(D.F v).edgeTerm false (D.F v).grid D.k-val D.G v| ≤ D.eF+D.δ/3
/-- **Layer 5** for a panel with a straight free cut -/
def RowLayerN : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (rows : List ℕ) (Ss : List (List (List ℕ))) (shift : ℕ) (Ts ps Ds : List ℕ)
  (V : Fin (m+1) → List ℕ), D.StraightCut → D.Good → Fits D g p → TableOk rows → (∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows) →
  Front D p shift Ts ps Ds V → Sizes D → Ss.length = m+2 → (∀ j ≤ m+1, SegOk D rows j (Ss.getD j [])) →
  Pan.rowsD g p D.G Ss = true → RowsN D
set_option maxHeartbeats 2000000 in
theorem row_layerN : RowLayerN := by
  intro m D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hseg hh
  obtain ⟨t,rfl⟩ := PanD.rows_head (g:=g) hG
  have hT : TabOk (2^104::t) := hR
  obtain ⟨htl,htr⟩ := PanD.tab_rowF hT
  have hp : Pos D := ⟨hF.left,hF.right,hF.gaps⟩
  obtain ⟨pt,B,hP,hsg⟩ := segs_ok hp hseg
  have hL := lists_ok hp htl hl hsg
  rw [rowsD_eq,hG] at hh
  obtain ⟨L,ke,ko,hpr,hk⟩ := PanD.prep_ok (g:=g) htr htl (fun r => Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift => Pan.fL false (Pan.combs Ts p.cuts) fun ps =>
      Pan.rowsAllD r g.nds Ts shift (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF D.G) p.cr p.cells ps ([]::Ss) 0)
  rw [hpr,hV.goT,hV.goS,hV.goP] at hh
  have hcl : p.cr.length = m+1 := by rw [hF.cr.length_eq,List.length_finRange]
  have n1 : |(-1:ℝ)| ≤ 1 := by norm_num
  have p1' : |(1:ℝ)| ≤ 1 := by norm_num
  have wide : ∀ {z : ℝ}, |z| ≤ 1 → |z| ≤ 1.15 := fun h => h.trans (by norm_num)
  have size : ∀ {i : Fin (m+1)} {z : ℝ} {u : ℕ}, |z| ≤ 1 → Near' D i z u → ∀ v : ℝ, |v| ≤ 1 → -1 ≤ PanD.val u v ∧ PanD.val u v ≤ 241 := fun {i z u} hz h v hv => by
    have a := cost_size hD hS hP hp hT hv i hz
    have b := abs_le.mp (h.2 v hv)
    have k := (kap hD).2
    constructor <;> norm_num at b k ⊢ <;> linarith
  obtain ⟨hC,-,hJ⟩ := PanD.rowsAllD_ok (C:=Cc D pt t g p ps V) (P:=Pp D pt t (-1)) (Q:=Pp D pt t 1) (fun n u hu => by
      obtain ⟨i,-,h⟩ := hu
      have nr := pr_concl hD hS hP hp hT i (wide p1') h
      have := size p1' nr 0 (by norm_num)
      exact PanD.price_ne nr.1 (by rw [abs_lt]; constructor <;> norm_num <;> linarith)) d0 p.cr p.cells ps ([]::Ss) 0 0
    (fun j hj => step_ok hD hF hT hV hS hP hp hL hk j hj) hh
  have cell : ∀ i : Fin (m+1), CellOk (FF D pt t i) (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) (p.cr.getD i.val d0).eN
      (p.cr.getD i.val d0).eS (p.cr.getD i.val d0).st g.nds g.sp := fun i => hC i.val (by rw [hcl]; exact i.isLt) i (zero_add _).symm
  have hcr := fun i => f2_fin hF.cr d0 i
  have cm := hF.common
  -- the two prices at a cut
  have cut : ∀ i : Fin m, ∃ a b, Near' D i.castSucc 1 a ∧ Near' D i.succ (-1) b ∧
      PanD.jt (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF D.G) (p.cr.getD (i.val+1) d0).eJ (Nat.sub (Nat.add a N0) b) = true := fun i => by
    obtain ⟨a,b,⟨i₁,e₁,h₁⟩,⟨i₂,e₂,h₂⟩,h₃⟩ := hJ i.val (by rw [hcl]; omega)
    rw [show i₁ = i.castSucc from Fin.ext (by rw [e₁]; simp)] at h₁
    rw [show i₂ = i.succ from Fin.ext (by rw [e₂]; simp)] at h₂
    exact ⟨a,b,pr_concl hD hS hP hp hT _ (wide p1') h₁,pr_concl hD hS hP hp hT _ (wide n1) h₂,h₃⟩
  refine ⟨fun v hv i j => ?_,fun v hv i hi k hk => ?_,fun v hv i hi => ?_,fun v hv => ?_⟩
  · obtain ⟨n,hn,hb⟩ := f2_right cm.nds j (List.mem_finRange j)
    have hz : |ruleNode j| ≤ 1.15 := wide (Wits.Gaussian.V14.Phase.Ellipse.Motion.nodes j).2.le
    exact fo_concl hD hS hP hp hT i hz ((cell i).nds n hn _ _ (sp_ok hD hS hV i hz hb)) (hcr i).2.1 hv
  · obtain ⟨n,hn,hb⟩ := f2_right cm.sp k (List.mem_range.mpr (by omega))
    have hz := strip_abs hD k
    have tr := (hcr i).2.2.1 hi
    exact fo_concl hD hS hP hp hT i hz ((cell i).sp tr.1 n hn _ _ (sp_ok hD hS hV i hz hb)) tr.2 hv
  · obtain ⟨a,b,ha,hb,h⟩ := cut i
    have e := (hcr i.succ).2.2.2 i rfl
    rw [Fin.val_succ] at e
    have he : ¬ (p.cr.getD (i.val+1) d0).eJ = 0 := fun hc => hi (e.2.mp hc)
    unfold PanD.jt at h
    rw [Pan.gd_eq,if_neg (by intro hc; exact he (Nat.eq_of_beq_eq_true hc))] at h
    have s₁ := size p1' ha v hv
    have s₂ := size n1 hb v hv
    have j := PanD.jump_norm ha.1 hb.1 hv (by rw [abs_le]; constructor <;> norm_num <;> linarith) h
    have q₁ := ha.2 v hv
    have q₂ := hb.2 v hv
    have k := (kap hD).1
    unfold Family.jump Desc.δ
    rw [abs_le] at j q₁ q₂ ⊢
    have := e.1
    constructor <;> norm_num at q₁ q₂ ⊢ <;> linarith
  · obtain ⟨a,b,ha,hb,h⟩ := cut D.k
    have e := (hcr D.k.succ).2.2.2 D.k rfl
    rw [Fin.val_succ] at e
    have he : (p.cr.getD (D.k.val+1) d0).eJ = 0 := e.2.mpr rfl
    unfold PanD.jt at h
    rw [Pan.gd_eq,if_pos (by rw [he]; rfl)] at h
    obtain ⟨c₀,c₁,l,hc,hl0,b₀,b₁,b₂,hh',hx⟩ := hst
    rw [hF.free,hc,PanD.nthL_getD,hF.fi] at h
    have SCr : ((SC:ℕ):ℝ) = 8e20 := by unfold Pan.SC; norm_num
    have SCp : (0:ℝ) < SC := by rw [SCr]; norm_num
    have w₁ : 0.1 ≤ (c₁:ℝ)/SC := by
      have : ((SC:ℤ):ℝ) ≤ ((10*c₁:ℤ):ℝ) := by exact_mod_cast b₁
      push_cast at this
      rw [le_div_iff₀ SCp]; linarith
    have w₂ : (c₁:ℝ)/SC ≤ 2 := by
      have : ((c₁:ℤ):ℝ) ≤ ((2*SC:ℤ):ℝ) := by exact_mod_cast b₂
      push_cast at this
      rw [div_le_iff₀ SCp]; linarith
    have w₀ : |(c₀:ℝ)/SC| ≤ 8 := by
      have : ((|c₀|:ℤ):ℝ) ≤ ((8*SC:ℤ):ℝ) := by exact_mod_cast b₀
      push_cast at this
      rw [abs_div,abs_of_pos SCp,div_le_iff₀ SCp]; linarith
    set w := (c₁:ℝ)/SC with hw
    set ξ : ℝ → ℝ := fun v => cutPos (D.X v) (D.cuts D.k.castSucc.succ) with hξ
    have eξ : ∀ v, ξ v = (c₀:ℝ)/SC+w*D.X v := fun v => by rw [hξ]; (try dsimp only); rw [hc,pos_straight hl0]
    have bξ : ∀ v, |v| ≤ 1 → |ξ v| ≤ 11 := fun v hv => by
      rw [eξ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w)]
      have := mul_le_mul w₂ (hD.range v hv) (abs_nonneg _) (by norm_num)
      norm_num at this ⊢; linarith
    have hP' := hV.cut.2 D.k.castSucc.succ
    rw [show D.k.castSucc.succ.val = D.k.val+1 by simp] at hP'
    have sq : 0 < √(2*π) := by positivity
    have ku : uf = 1/√(2*π) := rfl
    have ek : D.rate/5/√(2*π) = D.rate/5*uf := by rw [ku]; ring
    have kr := hF.kr
    rw [ek] at kr
    have sp := hD.speed
    have up := PanD.R.uf_pos
    have ul := PanD.R.uf_le
    have hκ : 0 ≤ D.rate/5*uf ∧ D.rate/5*uf ≤ 1 := by
      refine ⟨mul_nonneg (by linarith) up.le,?_⟩
      have := mul_le_mul (show D.rate/5 ≤ 1.25 by linarith) ul up.le (by norm_num)
      exact this.trans (by norm_num)
    have key := PanD.freeG_ok (κ:=D.rate/5*uf) hl0 (by exact_mod_cast b₀) (abs_le.mpr ⟨by
        have : (0:ℤ) ≤ SC := by positivity
        linarith,b₂⟩) hP' bξ kr hκ ha.1 hb.1
      (fun v hv => by
        have s₁ := size p1' ha v hv
        have s₂ := size n1 hb v hv
        rw [abs_le]; constructor <;> norm_num <;> linarith)
      (by
        have e₀ : ξ 0 = (c₀:ℝ)/SC+w*D.x₀ := by rw [eξ]; unfold Desc.X; ring
        have e₁ : ξ 1 = ξ 0+w*D.h := by rw [eξ,eξ]; unfold Desc.X; ring
        have q := mul_le_mul w₁ hh' (by norm_num) (by linarith)
        have v₀ : 0.1 ≤ ξ 0 := by rw [e₀]; exact hx
        have v₁ : ξ 0+0.001 ≤ ξ 1 := by rw [e₁]; norm_num at q ⊢; linarith
        exact varies v₀ v₁ ((abs_le.mp (bξ 1 p1')).2) w₁)
      hF.G.1 hF.G.2 h hv
    change |D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*(PanD.val a v-PanD.val b v))-val D.G v| ≤ _ at key
    have q₁ := ha.2 v hv
    have q₂ := hb.2 v hv
    have hE : exp (-((ξ v/5)^2/2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hE' := exp_pos (-((ξ v/5)^2/2))
    have ed : (D.F v).edgeTerm false (D.F v).grid D.k = D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*((D.F v).jump (D.F v).grid D.k)) := by
      have ph : (D.F v).phase = D.X v := hD.phase _
      have ra : (D.F v).rate = D.rate := hD.rate _
      have cu : (D.F v).cuts = D.cuts := hD.cuts _
      unfold Family.edgeTerm Family.cutWeight Family.cutSpeed
      rw [if_neg (by simp),ph,ra,cu]
      have e₁ : cutVel (D.X v) D.rate (D.cuts D.k.castSucc.succ) = D.rate*w := by rw [hc,vel_straight hl0]
      have e₂ : cutPos (D.X v) (D.cuts D.k.castSucc.succ) = ξ v := rfl
      rw [e₁,e₂]
      have e₃ : Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.normal (ξ v/5) = uf*exp (-((ξ v/5)^2/2)) := by
        show uf*exp (-(ξ v/5)*(ξ v/5)/2) = _
        congr 2; ring
      rw [e₃]; ring
    rw [ed]
    -- the weight times the velocity is at most 1.25*0.4*... ; the sharp value comes from the family
    obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
    have vv : |D.rate*w| ≤ 1.34 := by
      have := (hok D.k.castSucc).facts.v₁
      have ph : (D.fam (D.X v)).phase = D.X v := hD.phase _
      have ra : (D.fam (D.X v)).rate = D.rate := hD.rate _
      have cu : (D.fam (D.X v)).cuts = D.cuts := hD.cuts _
      rw [ph,ra,cu,hc,vel_straight hl0] at this
      exact this
    have cc : |D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w)| ≤ 0.1072 := by
      rw [show D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w) = (uf*exp (-((ξ v/5)^2/2)))/5*(D.rate*w) by ring,abs_mul,abs_of_nonneg (by positivity)]
      have := mul_le_mul ul hE hE'.le (by norm_num)
      refine (mul_le_mul (show uf*exp (-((ξ v/5)^2/2))/5 ≤ 0.08 by linarith) vv (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have k := (kap hD).1
    have q : |(D.F v).jump (D.F v).grid D.k-(PanD.val a v-PanD.val b v)| ≤ 2*(9.4e-14+2e4*D.κ) := by
      unfold Family.jump
      rw [abs_le] at q₁ q₂ ⊢
      constructor <;> linarith
    rw [show D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*((D.F v).jump (D.F v).grid D.k))-val D.G v = D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w)*((D.F v).jump (D.F v).grid D.k-(PanD.val a v-PanD.val b v))
      +(D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*(PanD.val a v-PanD.val b v))-val D.G v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have f := mul_le_mul cc q (abs_nonneg _) (by norm_num)
    have g₁ := hF.eF
    unfold Desc.δ
    norm_num at f key ⊢; linarith
end PanPlan
end
