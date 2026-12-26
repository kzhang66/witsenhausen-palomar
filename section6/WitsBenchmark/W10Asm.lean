/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Geo
public import WitsBenchmark.E19Run_T

@[expose] public section

/-! **The window assembly with the packed segment test.** Copies of `family_covers`, `bulk_site`, `cuts_at`, `fields_of`, `table_of`,
`CertOK`, `Cert.table` and `family_table` in which `W21.SegsGood` takes the place of `SegsSound` and `SitesN` that of `SitesOK`. The covering data carry the enclosures of the base
point and of the shift steps themselves (`Steps`) instead of the enclosures of the rows, because the packed test starts from these. -/
namespace W10
open Finset
open W19 W19.Cube W19.Table
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right val Joined)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff nodes_checked)
open Wits.Gaussian.V14.Outer (curve Polynomial trial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (state speed)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site Samples ix location samples qcol Recorded)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (sumG finiteCuts bulkFits allowance Predictor Selection)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (Admissible)
open W19.Bridge (PCell data off meshY meshJ siteSum inc stepAt)
open W19.Glue (ix_fst)
open W21 (SegGood SegsGood SegsFar)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

section steps
variable {d : ℕ}
/-- What the shift of the rows needs at the marks `M`: the step number, the height, the base point and the increments. -/
structure Steps (P : Panel) (M : Marks P.S.L) (e : Fin (d+1) → ℝ) : Prop where
  len : P.steps.length = d
  height : 0 < P.H
  base : Mem P.S M 56 (e 0) P.base
  step : ∀ i : Fin d, Mem P.S M 56 (e i.succ-e i.castSucc) (stepAt P.steps i).2

/-- **The new segment premise at one marked point**: totals and omitted terms of the project's mesh. -/
theorem SegsGood.far {P : Panel} {M : Marks P.S.L} {D : Data} {segs : List Seg} {Ts : List Total} (h : SegsGood P segs Ts)
    (hP : PanelOK P M D) {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} (hb : ∀ i : Fin d, b i = ((stepAt P.steps i).1:ℝ)/2^57)
    (hY : Steps P M e) : SegsFar P M D (meshY b e P.H) (meshJ b e P.H) segs Ts := by
  have h₁ : HasS P.S M (inc e) P.steps := Bridge.hasS_of P.steps (inc e) fun i hi => by
    have := hY.step ⟨i,hY.len ▸ hi⟩
    rwa [←Bridge.inc_eq] at this
  have h₂ := h.ok hP hY.height hY.base h₁
  have e₁ : meshY b e P.H = shiftY P (e 0) (inc e) := funext (Bridge.meshY_eq e hY.len hb)
  have e₂ : meshJ b e P.H = shiftJ P (inc e) := funext (Bridge.meshJ_eq e hY.len hb)
  rw [e₁,e₂]
  exact h₂
end steps

section covers
variable {n m : ℕ}
/-- `CoversR` with the enclosures of the base point and the steps in place of those of the rows. -/
def CoversE (T : Table) (P : Panel) (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (d : ℕ) : Prop :=
  (∀ i, left (C i) a < right (C i) a) ∧ ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ),
      PanelOK P M (data C a r A U τ) ∧
      Steps P M e ∧
      Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2) ∧
      |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz ∧
      ∀ f : Fin m, Mem P.S M 56 (r-left (C f.succ) a) (T.restQ P f)

variable {T : Table} {P : Panel} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw : ℝ} {d : ℕ}

/-- **Covering with the cuts and the steps.** The proof of `Table.family_covers`; the two facts used there for the rows are kept. -/
theorem family_covers (h₀ : T.testOK P d = true) (hc : ∀ i < T.m+1, T.cellOK P i = true)
    (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    (ha : a ∈ Set.Icc (0:ℝ) 1) {A : Fin (m+1) → Fin n → ℝ} (hA : ∀ i c, A i c = (mat i c:ℝ)/2^T.lexp) :
    CoversE T P (fam cuts cells sel mat T.lexp x v) a r A d := by
  set C := fam cuts cells sel mat T.lexp x v with hC
  simp only [testOK,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h₀
  obtain ⟨⟨⟨⟨⟨⟨⟨c₁,c₂⟩,c₃⟩,c₄⟩,c₅⟩,c₆⟩,c₇⟩,c₈⟩ := h₀
  have hS := Shape.ok_fits c₁
  let R : Ruler (T.n+2) P.S.L := Ruler.of (fun i => T.at_ i) c₂
  have hR : T.Axes P.S R := ⟨fun _ => rfl⟩
  have H := headOK_ok c₃
  have hN := nodesOK_ok c₇
  have hm := hT.m_eq
  have hn := hT.n_eq
  -- one run for a given displacement of the observed node
  have run : ∀ zs : ℝ, |zs| ≤ 1 → ∃ hp : (T.pt v a x r zw zs).OK T, ∃ U τ : ℕ → ℝ,
      PanelOK P (marks R hp) (T.dataR (T.pt v a x r zw zs) ruleU ruleW U τ) ∧
      ∀ i < T.m+1, CellFacts T (T.pt v a x r zw zs) ruleU ruleW P (marks R hp) i (U i) (τ i) := by
    intro zs hs
    have hp := pt_ok (T:=T) hn hw hs ha hv
    obtain ⟨U,τ,h₁,h₂⟩ := panel_ok hS hR hp hN ruleW_nonneg c₃ hc
    exact ⟨hp,U,τ,h₁,h₂⟩
  have hV : ∀ l ∈ T.V, l.length ≤ T.n+1 := by
    simp only [shiftOK,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] at c₄
    exact c₄.1.1
  constructor
  · intro i
    obtain ⟨_,_,_,_,h₂⟩ := run 0 (by simp)
    have h := (h₂ i (by omega)).ord
    rwa [leftR_eq hT,rightR_eq hT] at h
  refine ⟨fun i => T.ordR' v a zw i,admissible_ok c₆ c₅ c₄ ?_,?_⟩
  · have hw' : T.Window ((T.aw:ℝ)/2^56*zw+(T.am:ℝ)/2^56) ((T.wide:ℝ)/2^56*zw+(T.mid:ℝ)/2^56) zw := by
      refine ⟨hw.z_le,⟨_,_,rfl,?_,?_⟩,⟨_,_,rfl,?_,?_⟩⟩ <;>
        rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^56 ≠ 0)] <;> simp
    exact (pt_ok (T:=T) (zs:=0) hn hw' (by simp) ha hv).z_le
  intro t ht s
  -- the displacement of the observed node
  set i := (ix s).1 with hi
  set k := (ix s).2 with hk
  have hiT : (i:ℕ) < T.m+1 := by omega
  have hkl : (k:ℕ) < T.nodes.length := by rw [hN.1]; exact k.isLt
  have hNk := hN.2 k hkl
  set N := T.nodes[(k:ℕ)] with hNdef
  set δ := mixR (t*speed sel v i.castSucc) (t*speed sel v i.succ) (ruleNode k) with hδ
  have hδ' : |δ| *2^56+T.skew ≤ T.travel i N := by
    have hNk' : NodeOK N (ruleNode k) (ruleW k) := by rw [←ruleU_eq]; exact hNk
    exact travel_ok hNk' (nodes_checked k).2.le (speed_reach hT hv ht i.castSucc) (speed_reach hT hv ht i.succ)
  have htr : (0:ℝ) < T.travel i N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _))
  have hz : |(δ*2^56-T.skew*zw)/T.travel i N| ≤ 1 := by
    rw [abs_div,abs_of_pos htr,div_le_one htr]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56),abs_mul,Nat.abs_cast]
    exact (add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hw.z_le) _).trans hδ'
  obtain ⟨hp,U,τ,h₁,h₂⟩ := run _ hz
  have hag := data_agree hT A hA (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=(δ*2^56-T.skew*zw)/T.travel i N) (U:=U) (τ:=τ)
    fun j hj => (h₂ j hj).ne
  refine ⟨marks R hp,U,τ,h₁.congr ?_,?_,?_⟩
  · rw [H.U,hn]
    exact hag
  · have hsteps := steps_ok hR hp P.steps 0 H.steps
    refine ⟨c₆,c₈,?_,fun j => ?_⟩
    · have h := lin_ok hR hp (T.level 0)
      rw [H.base] at h
      have h₃ := levelR_eq (T:=T) (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=(δ*2^56-T.skew*zw)/T.travel i N) hn hV 0
      rw [levelR] at h₃
      rw [h₃] at h
      exact h
    · have h := steps_getD hsteps j (c₆ ▸ j.isLt)
      rw [levelR_eq hn hV,levelR_eq hn hV,Nat.zero_add] at h
      exact h
  · have h₃ := (h₂ i hiT).site k hkl
    have h₄ : T.movedR (T.pt v a x r zw ((δ*2^56-T.skew*zw)/T.travel i N)) i N = δ := by
      have h₅ : (T.pt v a x r zw ((δ*2^56-T.skew*zw)/T.travel i N)).z (T.n+1) =
          (δ*2^56-T.skew*zw)/T.travel i N := by
        simp only [pt]
        rw [dif_neg (by omega),if_neg (by omega)]
      have h₆ : (T.pt v a x r zw ((δ*2^56-T.skew*zw)/T.travel i N)).z T.n = zw := by
        simp [pt,hn]
      rw [movedR,h₅,h₆]
      field_simp
      (try ring)
    (try dsimp only at h₃)
    rw [←hNdef,h₄,signalR_eq hT _ _ _ (h₂ i hiT).ne,ruleU_eq] at h₃
    have h₅ : off C a r U i (location C t s) = Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.RealCell (C i) r a
        (posR (curve (cuts i.castSucc) x) (curve (cuts i.succ) x) δ (ruleNode k))-U i := by
      unfold off
      rw [Bridge.location_pos]
      rfl
    have h₆ : T.siteQ P i k = T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U N := by
      unfold Table.siteQ
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hkl]
      rfl
    rw [h₅,h₆]
    exact ⟨h₃.1,h₃.2,fun f => (rest_ok hS H.s56 hR hT hp H.cuts f).2⟩
end covers

section cube
variable {m n d : ℕ}
/-! ### One site at its own marked point -/
/-- The sample inequalities of the site `s` at time `t`, state time `a`, from the enclosures at the marks that
belong to this site. No other site is mentioned. -/
theorem bulk_site {p : Parameters} (hp : p.σ = 5) {T : Table} {P : Panel} {C : Fin (m+1) → PCell} {a r : ℝ}
    (hw : ∀ i, left (C i) a < right (C i) a) (sel : Fin n → Fin m) {A : Fin (m+1) → Fin n → ℝ}
    {l : Fin n → ℝ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {t : ℝ} {s : Site m} {M : Marks P.S.L}
    {U τ : ℕ → ℝ} (hP : PanelOK P M (data C a r A U τ)) (hY : Steps P M e) (hb : ∀ i : Fin d, b i = ((stepAt P.steps i).1:ℝ)/2^57)
    (hB : Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2))
    (hβ : |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz)
    {segs : List Seg} {Ts : List Total} (hsegs : SegsGood P segs Ts)
    (hch : chainOK (-(57*P.H)) segs (57*P.H+1) = true) (hH : 0 < P.H)
    {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
    (hacc : ∀ i < P.cells.length, ∀ c < P.U, siteAcc P.MT i c segs Ts = sacc i c)
    (hsel : ∀ c : Fin n, cutAt P c = sel c) (hU : n ≤ P.U)
    {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} (hA : ∀ i c, A i c = (LI i c:ℝ)/Dk)
    (hl : ∀ c, l c = (lam c:ℝ)/Dk) (hlam : ∀ c < n, 0 < lam c)
    {Z : List Rec.Site} (hZ : SitesN T P n LI lam sacc (ix s).1 Z) (c : Fin n) :
    |samples C t (sumG p C a r sel A l b e P.H (fun _ _ => true)) s c-
        (Rec.atD (Z.getD (ix s).2 Rec.zeroSite).u c:ℝ)/2^36|+allowance ≤
      (Rec.atD (Z.getD (ix s).2 Rec.zeroSite).ρ c:ℝ)/2^36 := by
  rw [W19.Bridge.samples_eq hp hw r sel A l U τ b e P.H t s c]
  have hS := SegsGood.far hsegs hP hb hY
  have hi : ((ix s).1:ℕ) < (data C a r A U τ).C := (ix s).1.isLt
  have hc' : (c:ℕ) < P.U := lt_of_lt_of_le c.isLt hU
  have h := W10.site_real hP hS hch hH hi hc' c.isLt hB hβ (hlam c c.isLt)
    (hacc _ (by rw [hP.len]; exact hi) c hc') (hZ.2 _ (ix s).2.isLt)
  rw [hA,hl]
  unfold siteSum
  rw [←hsel c]
  exact h

/-! ### The cuts at one marked point -/
theorem cuts_at {p : Parameters} (hp : p.σ = 5) {C : Fin (m+1) → PCell} {a : ℝ} (hj : Joined C)
    (hw : ∀ i, left (C i) a < right (C i) a) (r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (U τ : ℕ → ℝ) (b : Fin d → ℝ)
    (e : Fin (d+1) → ℝ) (t : ℝ) {P : Panel} {M : Marks P.S.L}
    (hP : PanelOK P M (data C a r A U τ)) (hY : Steps P M e) (hb : ∀ i : Fin d, b i = ((stepAt P.steps i).1:ℝ)/2^57)
    {segs : List Seg} {Ts : List Total} (hsegs : SegsGood P segs Ts)
    (hch : chainOK (-(57*P.H)) segs (57*P.H+1) = true) (hH : 0 < P.H)
    (hsel : ∀ c : Fin n, cutAt P c = sel c)
    {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} (hA : ∀ i c, A i c = (LI i c:ℝ)/Dk)
    (hl : ∀ c, l c = (lam c:ℝ)/Dk) {X : ℕ → Q} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}
    (hX : ∀ i : Fin n, Mem P.S M 56 (r-left (C (sel i).succ) a) (X i))
    (hd : ∀ k : Fin m, |deriv (C k.castSucc).u (left (C k.succ) a)| ≤ 0.06 ∧
      |deriv (C k.succ).u (left (C k.succ) a)| ≤ 0.06)
    (hwt : ∀ i : Fin n, (wlo i:ℝ)/2^36 ≤ dens p (left (C (sel i).succ) t)/l i ∧
      dens p (left (C (sel i).succ) t)/l i ≤ (whi i:ℝ)/2^36)
    (hc : ∀ i j : Fin n, cutCellOKT P segs Ts i j (X i) (LI (cutAt P i) j) (LI (cutAt P i+1) j)
      (lam j) (wlo i) (whi i) (RL i j) = true) :
    finiteCuts p C t a r sel A l b e P.H (fun _ _ => true) (fun i j => (RL i j:ℝ)/2^36) := by
  rw [W19.Bridge.finiteCuts_iff hp hj hw r sel A l U τ b e P.H t]
  intro i j
  have hS := SegsGood.far hsegs hP hb hY
  have h₁ := hc i j
  set k := sel i with hk
  have hf : cutAt P i = (k:ℕ) := hsel i
  have hcut := W21.cut_okT hP hS hch hH (hX i) (hd k).1 (hd k).2 (hwt i).1 (hwt i).2 h₁
  have hhit : (hitN P i j:ℝ) = W19.Bridge.hit sel j k := by
    unfold hitN W19.Bridge.hit
    rw [hsel j,hf]
    by_cases hjk : sel j = k
    · rw [if_pos hjk,if_pos (congrArg Fin.val hjk)]
      norm_num
    · rw [if_neg hjk,if_neg (fun h' => hjk (Fin.ext h'))]
      norm_num
  have hprice : ∀ s, W19.Bridge.priceSum (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) P.H
      (sel j) j k s = ∑ k' ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
        priceTerm P (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) (cutAt P i) s j k' := by
    intro s
    rw [hf,←hsel j,W19.Bridge.priceSum_eq]
    rfl
  have E : W19.Bridge.cutJump C a r sel A U τ b e P.H j k =
      cutP P (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) (cutAt P i) false j
          (r-left (C k.succ) a) ((LI (cutAt P i) j:ℝ)/Dk) (hitN P i j)-
        cutP P (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) (cutAt P i) true j
          (r-left (C k.succ) a) ((LI (cutAt P i+1) j:ℝ)/Dk) (hitN P i j)+
        (hitN P i j:ℝ)*(cutS P (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) (cutAt P i) false
            (r-left (C k.succ) a)*deriv (C k.castSucc).u (left (C k.succ) a)-
          cutS P (data C a r A U τ) (meshY b e P.H) (meshJ b e P.H) (cutAt P i) true
            (r-left (C k.succ) a)*deriv (C k.succ).u (left (C k.succ) a)) := by
    unfold W19.Bridge.cutJump W19.Bridge.cutPrice W19.Bridge.cutSlope
    rw [W19.Bridge.rise_eq (a:=a) (r:=r) (A:=A) (U:=U) (τ:=τ) hj k false,
      W19.Bridge.rise_eq (a:=a) (r:=r) (A:=A) (U:=U) (τ:=τ) hj k true,hprice false,hprice true,
      hA,hA]
    unfold cutP cutS W19.Bridge.gradSum
    rw [hhit]
    have e₀ : ((W19.Bridge.endCell k false:Fin (m+1)):ℕ) = cutAt P i := by
      rw [hf]; rfl
    have e₁ : ((W19.Bridge.endCell k true:Fin (m+1)):ℕ) = cutAt P i+1 := by
      rw [hf]; rfl
    rw [e₀,e₁,hf]
    simp only [Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic.mesh]
    ring
  intro w mid rad
  have hm : mid = w*(W19.Bridge.cutJump C a r sel A U τ b e P.H j k/l j) := rfl
  have hr : rad = |w| *(2*6e-7+|(hitN P i j:ℝ)/((lam j:ℝ)/Dk)| *
      (6e-7*|deriv (C k.castSucc).u (left (C k.succ) a)|+6e-7*|deriv (C k.succ).u (left (C k.succ) a)|)) := by
    show |w| *(2*allowance+_) = _
    rw [hhit,hl j]
    rfl
  rw [hm,hr,E,hl j]
  by_cases hij : i = j
  · rw [if_pos hij]
    have hij' : (i:ℕ) = j := congrArg Fin.val hij
    have := hcut
    simp only [if_pos hij'] at this
    exact this
  · rw [if_neg hij]
    have hij' : (i:ℕ) ≠ j := fun h' => hij (Fin.ext h')
    have := hcut
    simp only [if_neg hij'] at this
    exact this

/-- What the kernel tests of the certificate and the three facts on masses, slopes and weights say for one
window: `Z` records of the sites, `X` offsets at the cuts, `wlo`, `whi` row weights, `RL` cut entries. -/
structure CertOK (p : Parameters) (T : Table) (P : Panel) (P' : PanelM) (C : Fin (m+1) → PCell)
    (sel : Fin n → Fin m) (l : Fin n → ℝ) (segs : List Seg) (Ts : List Total)
    (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (pacc : ℕ → Bool → ℕ → Q × ℕ) (gacc : ℕ → Bool → Q × ℕ)
    (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (Z : ℕ → List Rec.Site) (X : ℕ → Q) (wlo whi : ℕ → ℕ)
    (RL : ℕ → ℕ → ℤ) : Prop where
  chain : chainOK (-(57*P.H)) segs (57*P.H+1) = true
  height : 0 < P.H
  acc : AccOK P segs Ts sacc pacc gacc
  cut : ∀ c : Fin n, cutAt P c = sel c
  cols : n ≤ P.U
  lift : ∀ (i : Fin (m+1)) (c : Fin n), Wits.Gaussian.V14.MovingPanels.get P'.lifts i c = LI i c
  scale : ∀ c, l c = (lam c:ℝ)/Dk
  pos : ∀ c < n, 0 < lam c
  sites : ∀ i < m+1, SitesN T P n LI lam sacc i (Z i)
  rows : ∀ i < n, cutRowTest P n LI lam pacc gacc X wlo whi RL i = true
  record : Rec60.recOK P' n LI (fun i => (lam i:ℤ)) RL (allRows Z (m+1)) = true
  mass : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, 0 ≤ (rowAt Z s).m ∧
    |siteMass p C t s-((rowAt Z s).m:ℝ)/2^60| ≤ ((rowAt Z s).d:ℝ)/2^60
  slope : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ k : Fin m, |deriv (C k.castSucc).u (left (C k.succ) a)| ≤ 0.06 ∧
    |deriv (C k.succ).u (left (C k.succ) a)| ≤ 0.06
  weight : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin n, (wlo i:ℝ)/2^36 ≤ dens p (left (C (sel i).succ) t)/l i ∧
    dens p (left (C (sel i).succ) t)/l i ≤ (whi i:ℝ)/2^36

variable {p : Parameters} {T : Table} {P : Panel} {P' : PanelM} {C : Fin (m+1) → PCell}
  {sel : Fin n → Fin m} {l : Fin n → ℝ} {segs : List Seg} {Ts : List Total}
  {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
  {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {Z : ℕ → List Rec.Site} {X : ℕ → Q} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}

/-- **The fields of `Table` at every `(t,a)`.** The state `a` enters through `CoversE`, for each site at its
own marks; the certificate is the same for all `t`, `a`. -/
theorem fields_of (hp : p.σ = 5) (hj : Joined C) (hsegs : SegsGood P segs Ts)
    (H : CertOK p T P P' C sel l segs Ts sacc pacc gacc LI lam Z X wlo whi RL) (hXk : ∀ c : Fin n, T.restQ P (sel c) = X c) {a r : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hcov : CoversE T P C a r (qentry (n:=n) P') d) :
    ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      let S := samplesZ n m Z (samples C t (qcol (qentry P') l))
      let R := fun i j : Fin n => (RL i j:ℝ)/2^36
      S.lift = samples C t (qcol (qentry P') l) ∧
      bulkFits S (siteMass p C t)
        (samples C t (sumG p C a r sel (qentry P') l (stepB P d) e P.H (fun _ _ => true))) ∧
      finiteCuts p C t a r sel (qentry P') l (stepB P d) e P.H (fun _ _ => true) R ∧ Recorded P' S R := by
  obtain ⟨hw,e,he,hs⟩ := hcov
  have hA : ∀ (i : Fin (m+1)) (c : Fin n), qentry P' i c = (LI i c:ℝ)/Dk := fun i c => by
    rw [←H.lift i c]
    rfl
  refine ⟨e,he,fun t ht => ⟨rfl,?_,?_,?_⟩⟩
  · intro s
    obtain ⟨M,U,τ,hP,hY,hB,hβ,_⟩ := hs t ht s
    have hm := H.mass t ht s
    refine ⟨div_nonneg (by exact_mod_cast hm.1) (by positivity),hm.2,fun c => ?_⟩
    have h := bulk_site hp hw sel hP hY (fun _ => rfl) hB hβ hsegs H.chain H.height H.acc.site H.cut H.cols hA H.scale H.pos
      (H.sites _ (ix s).1.isLt) c
    rw [←rowAt_site] at h
    exact h
  · -- the marks of the first site at time 0
    obtain ⟨M,U,τ,hP,hY,_,_,hX⟩ := hs 0 (by simp) ⟨0,by positivity⟩
    refine cuts_at hp hj hw r sel (qentry P') l U τ (stepB P d) e t hP hY (fun _ => rfl) hsegs H.chain H.height H.cut hA
      H.scale (X:=X) (fun i => ?_) (H.slope a ha) (H.weight t ht) fun i j => ?_
    · rw [←hXk i]
      exact hX (sel i)
    · have h := H.rows i i.isLt
      unfold cutRowTest at h
      rw [List.all_eq_true] at h
      have h₁ := h j (List.mem_range.mpr j.isLt)
      rwa [cutEntryOK_eq H.acc (lt_of_lt_of_le i.isLt H.cols) (lt_of_lt_of_le j.isLt H.cols)] at h₁
  · exact rec_at P' hA H.scale H.pos (fun i hi => (H.sites i hi).1) H.record

/-- **The project's `Table` of one window**, for any project panel `P'` (own rows or not): the enclosures for
every state time `a`, the sound segment totals and the certificate. All cells are kept, `M i = N i θ₀`. -/
theorem table_of (hp : p.σ = 5) (hj : Joined C) (hsegs : SegsGood P segs Ts)
    (H : CertOK p T P P' C sel l segs Ts sacc pacc gacc LI lam Z X wlo whi RL) (hXk : ∀ c : Fin n, T.restQ P (sel c) = X c) {r : ℝ}
    (hcov : ∀ a ∈ Set.Icc (0:ℝ) 1, CoversE T P C a r (qentry (n:=n) P') d)
    (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) : PTable p P' l sel C r N θ₀ d P.H := by
  intro t ht a ha
  obtain ⟨e,he,h⟩ := fields_of hp hj hsegs H hXk ha (hcov a ha)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h t ht
  exact ⟨stepB P d,e,fun i => N i θ₀,fun _ _ => true,_,_,he,fun i => by simp; norm_num,
    fun x i h => absurd h Bool.noConfusion,h₁,h₂,h₃,h₄⟩

end cube

section cert
/-- **The kernel tests of one window** with `m+1` cells and `n` columns. `Z i`: the 48 records of cell `i`;
`wlo`, `whi`: bounds of the row weights; `RL`: entries of the cut matrix; `sacc`, `pacc`, `gacc`: accumulated
entries of the segment totals. Nothing here depends on `θ`, `v`, `t` or `a`. -/
structure Cert (T : Table) (P : Panel) (P' : PanelM) {m n : ℕ} (sel : Fin n → Fin m) (segs : List Seg)
    (Ts : List Total) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (pacc : ℕ → Bool → ℕ → Q × ℕ)
    (gacc : ℕ → Bool → Q × ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (Z : ℕ → List Rec.Site) (wlo whi : ℕ → ℕ)
    (RL : ℕ → ℕ → ℤ) : Prop where
  runs : SegsGood P segs Ts
  chain : chainOK (-(57*P.H)) segs (57*P.H+1) = true
  height : 0 < P.H
  acc : AccOK P segs Ts sacc pacc gacc
  cut : ∀ c : Fin n, cutAt P c = sel c
  cols : n ≤ P.U
  lift : ∀ (i : Fin (m+1)) (c : Fin n), Wits.Gaussian.V14.MovingPanels.get P'.lifts i c = LI i c
  pos : ∀ c < n, 0 < lam c
  sites : ∀ i < m+1, SitesN T P n LI lam sacc i (Z i)
  rows : ∀ i < n, cutTest T P n LI lam pacc gacc wlo whi RL i = true
  record : ∀ i < n, recTest P' n LI lam RL (allRows Z (m+1)) i = true

variable {m n d : ℕ} {p : Parameters} {T : Table} {P : Panel} {P' : PanelM} {C : Fin (m+1) → PCell}
  {sel : Fin n → Fin m} {l : Fin n → ℝ} {segs : List Seg} {Ts : List Total}
  {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
  {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {Z : ℕ → List Rec.Site} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}

theorem Cert.certOK (H : Cert T P P' sel segs Ts sacc pacc gacc LI lam Z wlo whi RL)
    (hl : ∀ c, l c = (lam c:ℝ)/Dk) (S : Side p C sel l Z wlo whi) :
    CertOK p T P P' C sel l segs Ts sacc pacc gacc LI lam Z (fun i => T.restQ P (cutAt P i)) wlo whi RL where
  chain := H.chain
  height := H.height
  acc := H.acc
  cut := H.cut
  cols := H.cols
  lift := H.lift
  scale := hl
  pos := H.pos
  sites := H.sites
  rows i hi := by
    have h := H.rows i hi
    unfold cutTest at h
    rw [Q.force_eq] at h
    exact h
  record := recOK_rows (fun i hi => by exact_mod_cast H.pos i hi) H.record
  mass := S.mass
  slope := S.slope
  weight := S.weight

/-- **One window, one `(θ,v)`**: the kernel tests, the side facts and the covering data give the project's
`Table`, i.e. all fields for every `t`, `a` in `[0,1]`. -/
theorem Cert.table (H : Cert T P P' sel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (hp : p.σ = 5)
    (hj : Joined C) (hl : ∀ c, l c = (lam c:ℝ)/Dk) (S : Side p C sel l Z wlo whi) {r : ℝ}
    (hcov : ∀ a ∈ Set.Icc (0:ℝ) 1, CoversE T P C a r (qentry (n:=n) P') d)
    (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) : PTable p P' l sel C r N θ₀ d P.H :=
  table_of hp hj H.runs (H.certOK hl S) (fun c => by rw [H.cut c]) hcov N θ₀

end cert

section family
variable {m n d : ℕ} {p : Parameters} {T : Table} {P : Panel} {P' : PanelM} {cuts : Fin (m+2) → List ℤ}
  {cells : Fin (m+1) → Polynomial} {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ}
  {x r zw : ℝ} {l : Fin n → ℝ} {segs : List Seg} {Ts : List Total}
  {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
  {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {Z : ℕ → List Rec.Site} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}

/-- **One member of the generic family.** -/
theorem family_table (hp : p.σ = 5) (h₀ : T.testOK P d = true) (hc : ∀ i < T.m+1, T.cellOK P i = true)
    (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    (hA : ∀ (i : Fin (m+1)) (c : Fin n), qentry P' i c = (mat i c:ℝ)/2^T.lexp)
    (hj : Joined (fam cuts cells sel mat T.lexp x v))
    (hside : ∀ i < T.m+1, T.sideOK P 60 i (massZ Z i) (devZ Z i) = true)
    (hcuts : T.cutsOK P lam wlo whi = true) (hl : ∀ c, l c = (lam c:ℝ)/Dk)
    (H : Cert T P P' sel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) :
    PTable p P' l sel (fam cuts cells sel mat T.lexp x v) r N θ₀ d P.H := by
  have S : Side p (fam cuts cells sel mat T.lexp x v) sel l Z wlo whi :=
    { mass := fun t ht s => by
        have h := family_masses h₀ hT hw hv hside hp t ht s
        rw [rowAt_site]
        exact h
      slope := family_slopes h₀ hT hw hv hside
      weight := family_weights h₀ hT hw hv hcuts hl hp }
  exact H.table hp hj hl S (fun a ha => family_covers h₀ hc hT hw hv ha hA) N θ₀

end family
end W10
