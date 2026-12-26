/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19ProdFamily

@[expose] public section

/-! Site masses, slopes and row weights of the generic family, from the tests `sideOK` and `cutsOK`.
All three hold at every time in `[0,1]`, for all speeds within the radii of the table; they do not
mention the evaluator's marks. -/
namespace W19
open Finset
set_option autoImplicit false
set_option Elab.async false
namespace Table
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
open Wits.Gaussian.V14.Outer (curve Polynomial trial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (state speed)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site ix location)
open Bridge (PCell off data)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
variable {n m : ℕ} {T : Table} {P : Panel} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw zs : ℝ} {d : ℕ}

/-! ### Masses -/
/-- The node weight of the data at any time is `massR` of the table at that time. -/
theorem weight_eq (hT : T.Holds cuts cells sel mat) (t r' : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ)
    (i : Fin (m+1)) (k : Fin 48) : (data (fam cuts cells sel mat T.lexp x v) t r' A U τ).W i k =
      T.massR (T.pt v t x r zw zs) ruleU ruleW i k := by
  rw [Bridge.data_W]
  unfold massR
  rw [leftR_eq hT,rightR_eq hT,placeR_eq hT,ruleU_eq,ruleW_eq,Bridge.point_pos]
  rfl

/-- Content of the test of cell `i`. -/
structure SideFacts (T : Table) (P : Panel) (B i : ℕ) (mass dev : ℕ → ℤ) : Prop where
  inv : P.S.invOK (T.geo P.S (T.chebs P.S) i).gap = true
  ord : ((((T.geo P.S (T.chebs P.S) i).gap.add (T.geo P.S (T.chebs P.S) i).d1).sub
    (T.geo P.S (T.chebs P.S) i).d0).dev:ℤ) < (((T.geo P.S (T.chebs P.S) i).gap.add
      (T.geo P.S (T.chebs P.S) i).d1).sub (T.geo P.S (T.chebs P.S) i).d0).a
  lo : i ≠ 0 → slopeTest ((T.geo P.S (T.chebs P.S) i).slope P.S loNode (T.geo P.S (T.chebs P.S) i).d0) = true
  hi : i ≠ T.m → slopeTest ((T.geo P.S (T.chebs P.S) i).slope P.S hiNode (T.geo P.S (T.chebs P.S) i).d1) = true
  sites : (T.geo P.S (T.chebs P.S) i).massTest P.S B mass dev 0 T.nodes = true
theorem sideOK_ok {B i : ℕ} {mass dev : ℕ → ℤ} (h : T.sideOK P B i mass dev = true) :
    SideFacts T P B i mass dev := by
  simp only [sideOK,forceL_eq,geoK_eq,Q.force_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₂,h₁⟩,h₃⟩,h₄⟩,h₅⟩ := h
  exact ⟨h₂,h₁,fun hi => h₃.resolve_left hi,fun hi => h₄.resolve_left hi,h₅⟩

/-- The pack `massQ` contains `W exp(-ci)` at the marks of the time of the site. -/
theorem massQ_ok (H : T.Ready P) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    {i : Fin (m+1)} (hk : P.S.invOK (T.geo P.S (T.chebs P.S) i).gap = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ci : ℤ) (r' : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ) (k : Fin 48) :
    ∃ M : Marks P.S.L, Mem P.S M 56 ((data (fam cuts cells sel mat T.lexp x v) t r' A U τ).W i k*
      Real.exp (-(ci:ℝ))) (T.massQ P i k ci) := by
  obtain ⟨R,hR⟩ := H.ruler
  have hp := pt_ok (T:=T) (zs:=0) hT.n_eq hw (by simp) ht hv
  have hG := geo_ok H.fits H.head.s56 hR hp i (H.head.cuts i) (H.head.cuts (i+1)) (H.head.cells i) hk
  have hkl : (k:ℕ) < T.nodes.length := by rw [H.nodes.1]; exact k.isLt
  have h := Geo.mass_ok H.fits H.head.s56 hG (H.nodes.2 k hkl) ci
  refine ⟨marks R hp,?_⟩
  rw [weight_eq hT (r:=r) (zw:=zw) (zs:=0) t r' A U τ i k]
  unfold massQ
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hkl]
  exact h
/-- **Hypothesis `hW`** of the final box test: the interval of `massQ` contains `W exp(-ci)`, at any marks. -/
theorem massQ_flat (H : T.Ready P) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    {i : Fin (m+1)} (hk : P.S.invOK (T.geo P.S (T.chebs P.S) i).gap = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ci : ℤ) (r' : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ) (k : Fin 48)
    (M : Marks P.S.L) : Mem P.S M 56 ((data (fam cuts cells sel mat T.lexp x v) t r' A U τ).W i k*
      Real.exp (-(ci:ℝ))) (T.massQ P i k ci).flat := by
  obtain ⟨M',h⟩ := massQ_ok H hT hw hv hk ht ci r' A U τ k
  exact h.flat M

/-- The node weights are nonnegative at all times. -/
theorem weight_nonneg (H : T.Ready P) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    {B : ℕ} {i : Fin (m+1)} {mass dev : ℕ → ℤ} (F : SideFacts T P B i mass dev) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (r' : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ) (k : Fin 48) :
    0 ≤ (data (fam cuts cells sel mat T.lexp x v) t r' A U τ).W i k := by
  obtain ⟨R,hR⟩ := H.ruler
  have hp := pt_ok (T:=T) (zs:=0) hT.n_eq hw (by simp) ht hv
  have hG := geo_ok H.fits H.head.s56 hR hp i (H.head.cuts i) (H.head.cuts (i+1)) (H.head.cells i) F.inv
  have h₁ := (abs_le.mp ((hG.gap.add hG.d1).sub hG.d0).dev).1
  have h₂ := F.ord
  generalize ((T.geo P.S (T.chebs P.S) i).gap.add (T.geo P.S (T.chebs P.S) i).d1).sub
    (T.geo P.S (T.chebs P.S) i).d0 = g at h₁ h₂
  have h₃ : (g.dev:ℝ) < (g.a:ℝ) := by exact_mod_cast h₂
  have h₄ : 0 < (T.cutR (T.pt v t x r zw 0) (i+1)-T.cutR (T.pt v t x r zw 0) i+
      T.velR (T.pt v t x r zw 0) (i+1)-T.velR (T.pt v t x r zw 0) i)*2^56 := by linarith
  have h₅ := (mul_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^56)).mp h₄
  rw [weight_eq hT (r:=r) (zw:=zw) (zs:=0) t r' A U τ i k]
  have h₆ : 0 ≤ T.rightR (T.pt v t x r zw 0) i-T.leftR (T.pt v t x r zw 0) i := by
    unfold leftR rightR
    linarith
  have h₇ := ruleW_nonneg k
  unfold massR
  positivity

/-- **Site masses** at all times, at scale `2^B`. -/
theorem family_masses (h₀ : T.testOK P d = true) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw)
    (hv : T.Cap v) {B : ℕ} {mass dev : ℕ → ℕ → ℤ}
    (h : ∀ i < T.m+1, T.sideOK P B i (mass i) (dev i) = true) {p : Parameters} (hp : p.σ = 5) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, 0 ≤ mass (ix s).1 (ix s).2 ∧
      |siteMass p (fam cuts cells sel mat T.lexp x v) t s-(mass (ix s).1 (ix s).2:ℝ)/2^B| ≤
        (dev (ix s).1 (ix s).2:ℝ)/2^B := by
  intro t ht s
  have H := ready h₀
  have hi : ((ix s).1:ℕ) < T.m+1 := by rw [hT.m_eq]; exact (ix s).1.isLt
  have F := sideOK_ok (h _ hi)
  have hkl : ((ix s).2:ℕ) < T.nodes.length := by rw [H.nodes.1]; exact (ix s).2.isLt
  obtain ⟨ci,hc,h₁⟩ := Geo.massTest_ok T.nodes 0 F.sites (ix s).2 hkl
  obtain ⟨M,hM⟩ := massQ_ok H hT hw hv F.inv ht ci r (fun _ _ => 0) 0 0 (ix s).2
  rw [Nat.zero_add] at h₁
  have h₂ : T.massQ P (ix s).1 (ix s).2 ci =
      (T.geo P.S (T.chebs P.S) (ix s).1).mass P.S T.nodes[((ix s).2:ℕ)] ci := by
    unfold massQ
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hkl]
    rfl
  rw [←h₂] at h₁
  have hpos := weight_nonneg H hT hw hv F ht r (fun _ _ => 0) 0 0 (ix s).2
  rw [Bridge.site_mass hp _ r (fun _ _ => 0) 0 0 t s]
  exact massFit_ok hpos hc hM.dev h₁

/-! ### Slopes -/
/-- The profile of a cell and its derivative. -/
theorem profile_deriv (hT : T.Holds cuts cells sel mat) (i : Fin (m+1)) (y : ℝ) :
    deriv (fam cuts cells sel mat T.lexp x v i).u y =
      2*(dseriesR (2*(y-curve (cuts i.castSucc) x)/(curve (cuts i.succ) x-curve (cuts i.castSucc) x)-1) 0
        (fun q => curveR x ((T.cellOf i).getD q [])) (T.cellOf i).length*
          (1/(curve (cuts i.succ) x-curve (cuts i.castSucc) x))) := by
  set l := curve (cuts i.castSucc) x
  set w := curve (cuts i.succ) x-l
  have h₁ : (fam cuts cells sel mat T.lexp x v i).u =
      fun z => seriesR (2*(z-l)/w-1) 0 (fun q => curveR x ((T.cellOf i).getD q [])) (T.cellOf i).length := by
    funext z
    rw [hT.cells_eq,←trial_eq]
    rfl
  have h₂ : HasDerivAt (fun z : ℝ => 2*(z-l)/w-1) (2/w) y := by
    have h := ((((hasDerivAt_id y).sub_const l).const_mul 2).div_const w).sub_const 1
    rwa [mul_one] at h
  have h₃ := HasDerivAt.comp y (seriesR_deriv (T.cellOf i).length (2*(y-l)/w-1) 0
    fun q => curveR x ((T.cellOf i).getD q [])) h₂
  rw [h₁]
  refine h₃.deriv.trans ?_
  ring

/-- **Slopes at the cuts**, hypothesis `hd`, for all cuts, the first and the last included. -/
theorem family_slopes (h₀ : T.testOK P d = true) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw)
    (hv : T.Cap v) {B : ℕ} {mass dev : ℕ → ℕ → ℤ}
    (h : ∀ i < T.m+1, T.sideOK P B i (mass i) (dev i) = true) :
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ k : Fin m,
      |deriv (fam cuts cells sel mat T.lexp x v k.castSucc).u
        (left (fam cuts cells sel mat T.lexp x v k.succ) a)| ≤ 0.06 ∧
      |deriv (fam cuts cells sel mat T.lexp x v k.succ).u
        (left (fam cuts cells sel mat T.lexp x v k.succ) a)| ≤ 0.06 := by
  intro a ha k
  have H := ready h₀
  obtain ⟨R,hR⟩ := H.ruler
  have hS := H.fits
  have hs := H.head.s56
  have hp := pt_ok (T:=T) (zs:=0) hT.n_eq hw (by simp) ha hv
  have hm := hT.m_eq
  -- one end of one cell
  have key : ∀ (i : Fin (m+1)) (N : Node) (u : ℝ) (D : Q) (μ : ℝ), NodeOK N u 0 →
      P.S.invOK (T.geo P.S (T.chebs P.S) i).gap = true → Mem P.S (marks R hp) 56 μ D →
      slopeTest ((T.geo P.S (T.chebs P.S) i).slope P.S N D) = true →
      left (fam cuts cells sel mat T.lexp x v k.succ) a = posR (curve (cuts i.castSucc) x) (curve (cuts i.succ) x) μ u →
      |deriv (fam cuts cells sel mat T.lexp x v i).u
        (left (fam cuts cells sel mat T.lexp x v k.succ) a)| ≤ 0.06 := by
    intro i N u D μ hN hk hD ht he
    have hG := geo_ok hS hs hR hp i (H.head.cuts i) (H.head.cuts (i+1)) (H.head.cells i) hk
    have h₁ := slopeTest_ok (Geo.slope_ok hS hs hG hN hD) ht
    have h₂ : (T.geo P.S (T.chebs P.S) i).coef.length = (T.cellOf i).length := by simp [geo]
    have hne := hG.ne
    have h₃ : T.cutR (T.pt v a x r zw 0) i = curve (cuts i.castSucc) x := cutR_eq hT i.castSucc
    have h₄ : T.cutR (T.pt v a x r zw 0) (i+1) = curve (cuts i.succ) x := cutR_eq hT i.succ
    rw [h₂,h₃,h₄] at h₁
    rw [h₃,h₄] at hne
    rw [argR_eq _ _ _ _ hne,←he] at h₁
    rw [profile_deriv hT]
    exact h₁
  have hk₀ : (k:ℕ) < T.m+1 := by omega
  have hk₁ : (k:ℕ)+1 < T.m+1 := by omega
  have F₀ := sideOK_ok (h _ hk₀)
  have F₁ := sideOK_ok (h _ hk₁)
  have hv₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=0) k.succ.castSucc
  constructor
  · refine key k.castSucc hiNode 1 _ _ hiNode_ok F₀.inv (vel_ok hR hp (k+1)) (F₀.hi (by omega)) ?_
    have h₁ : T.velR (T.pt v a x r zw 0) (k+1) = a*speed sel v k.succ.castSucc := hv₁
    rw [h₁]
    change curve (cuts k.castSucc.succ) x+a*speed sel v k.castSucc.succ = _
    unfold posR
    rw [show speed sel v k.castSucc.succ = speed sel v k.succ.castSucc from rfl]
    ring
  · refine key k.succ loNode (-1) _ _ loNode_ok F₁.inv (vel_ok hR hp (k+1)) (F₁.lo (Nat.succ_ne_zero _)) ?_
    have h₁ : T.velR (T.pt v a x r zw 0) (k+1) = a*speed sel v k.succ.castSucc := hv₁
    rw [h₁]
    change curve (cuts k.succ.castSucc) x+a*speed sel v k.succ.castSucc = _
    unfold posR
    ring

/-! ### Row weights -/
/-- **Row weights**, hypothesis `hwt`, at all times, for `l c = lam c/D`. -/
theorem family_weights (h₀ : T.testOK P d = true) (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw)
    (hv : T.Cap v) {lam wlo whi : ℕ → ℕ} (h : T.cutsOK P lam wlo whi = true) {l : Fin n → ℝ}
    (hl : ∀ c, l c = (lam c:ℝ)/Dk) {p : Parameters} (hp : p.σ = 5) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ c : Fin n,
      (wlo c:ℝ)/2^36 ≤ dens p (left (fam cuts cells sel mat T.lexp x v (sel c).succ) t)/l c ∧
      dens p (left (fam cuts cells sel mat T.lexp x v (sel c).succ) t)/l c ≤ (whi c:ℝ)/2^36 := by
  intro t ht c
  have H := ready h₀
  obtain ⟨R,hR⟩ := H.ruler
  have hq := pt_ok (T:=T) (zs:=0) hT.n_eq hw (by simp) ht hv
  simp only [cutsOK,forceL_eq,Q.force_eq,List.all_eq_true,List.mem_range] at h
  have h₁ := h c (by rw [hT.n_eq]; exact c.isLt)
  rw [hT.sel_eq] at h₁
  have h₂ := weightTest_ok (rest_ok H.fits H.head.s56 hR hT hq H.head.cuts (sel c)).1.dev h₁
  have h₃ : (Dk:ℝ) = 2^132*5^12 := by unfold Dk; push_cast; ring
  rw [Wits.Gaussian.V14.Outer.Debit.dens_eq hp,hl,h₃]
  exact h₂.2
theorem cutsOK_pos (hT : T.Holds cuts cells sel mat) {lam wlo whi : ℕ → ℕ}
    (h : T.cutsOK P lam wlo whi = true) : ∀ c < n, 0 < lam c := by
  intro c hc
  simp only [cutsOK,forceL_eq,Q.force_eq,List.all_eq_true,List.mem_range] at h
  have h₁ := h c (by rw [hT.n_eq]; exact hc)
  simp only [weightTest,seqN_eq,Bool.and_eq_true,Nat.blt_eq] at h₁
  exact h₁.1.1.2

end Table
end W19
