/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP70Table
public import WitsBenchmark.W19BridgeNode
public import WitsBenchmark.W19BasePanel

@[expose] public section

/-! The real objects of a table are the cells `Trial.state` of the project.
On the cluster: `StubTrial` is part of `V14NewGramAbstractGeometry`. -/
namespace W19.Table
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V13.Flow (left right val cut)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rootW weightW meshScale ruleScale_pos)
open Wits.Gaussian.V14.Outer (evaluate cheb recur ordinate trial curve Polynomial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (state speed idx at_free)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (RealCell)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score (point)
open Bridge (PCell endPt endCell)
variable {n m : ℕ}

/-! ### Curves -/
theorem cheb_eq (k : ℕ) (x : ℝ) : cheb k x = chebR k x := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih ik => rw [recur,chebR,ih,ik]
theorem evaluate_eq {α : Type} (x : ℝ) (u : α → ℝ) (k : ℕ) (l : List α) :
    evaluate x u k l = evalR x u k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [evaluate,evalR,ih,cheb_eq]
theorem curve_eq (l : List ℤ) (x : ℝ) : curve l x = curveR x l := evaluate_eq x ordinate 0 l
theorem trial_eq (B : Polynomial) (x z : ℝ) :
    trial B x z = seriesR z 0 (fun q => curveR x (B.getD q [])) B.length := by
  have h : (evaluate x ordinate 0 : List ℤ → ℝ) = curveR x := funext fun l => evaluate_eq x ordinate 0 l
  unfold trial
  rw [h,evaluate_eq]
  exact evalR_series z _ 0 B fun i hi => by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

/-! ### The tables -/
/-- The table holds the project's tables. -/
structure Holds (T : Table) (cuts : Fin (m+2) → List ℤ) (cells : Fin (m+1) → Polynomial)
    (sel : Fin n → Fin m) (mat : Fin (m+1) → Fin n → ℤ) : Prop where
  n_eq : T.n = n
  m_eq : T.m = m
  cuts_eq : ∀ i : Fin (m+2), T.cutOf i = cuts i
  cells_eq : ∀ i : Fin (m+1), T.cellOf i = cells i
  sel_eq : ∀ j : Fin n, T.sel.getD j 0 = sel j
  lift_eq : ∀ (i : Fin (m+1)) (j : Fin n), T.liftOf i j = mat i j
  inj : ∀ i j, sel i = sel j → i = j
def holds (T : Table) (cuts : Fin (m+2) → List ℤ) (cells : Fin (m+1) → Polynomial)
    (sel : Fin n → Fin m) (mat : Fin (m+1) → Fin n → ℤ) : Bool :=
  decide (T.n = n) && decide (T.m = m) && decide (∀ i : Fin (m+2), T.cutOf i = cuts i) &&
    decide (∀ i : Fin (m+1), T.cellOf i = cells i) && decide (∀ j : Fin n, T.sel.getD j 0 = sel j) &&
    decide (∀ (i : Fin (m+1)) (j : Fin n), T.liftOf i j = mat i j) && decide (∀ i j, sel i = sel j → i = j)
theorem holds_ok {T : Table} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
    {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} (h : T.holds cuts cells sel mat = true) :
    T.Holds cuts cells sel mat := by
  simp only [holds,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

/-- `z` is the window coordinate of the argument `x` and the offset `r`. -/
structure Window (T : Table) (x r z : ℝ) : Prop where
  z_le : |z| ≤ 1
  arg : ∃ c d : ℝ, x = c*z+d ∧ |c*2^56-T.aw| ≤ 1 ∧ |d*2^56-T.am| ≤ 1
  off : ∃ c d : ℝ, r = c*z+d ∧ |c*2^56-T.wide| ≤ 1 ∧ |d*2^56-T.mid| ≤ 1

/-- The axis values: speeds, window coordinate `zw`, displacement `zs` of the observed node. -/
noncomputable def pt (T : Table) (v : Fin n → ℝ) (a x r zw zs : ℝ) : Point where
  z j := if h : j < n then (a*v ⟨j,h⟩*2^56-T.skew*zw)/T.radOf j else if j = n then zw else zs
  x := x
  r := r
  s j := if h : j < n then a*v ⟨j,h⟩ else 0
/-- Speeds within the radii of the table. -/
def Cap (T : Table) (v : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 < T.radOf j ∧ |v j| *2^56+T.skew ≤ T.radOf j

variable {T : Table} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw zs : ℝ}

theorem pt_ok (hn : T.n = n) (hw : T.Window x r zw) (hs : |zs| ≤ 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hv : T.Cap v) : (T.pt v a x r zw zs).OK T := by
  have key : (T.pt v a x r zw zs).z T.n = zw := by
    simp [pt,hn]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    simp only [pt]
    split
    · rename_i h
      have h₁ := hv ⟨j,h⟩
      have h₂ : (0:ℝ) < T.radOf j := by exact_mod_cast h₁.1
      rw [abs_div,abs_of_pos h₂,div_le_one h₂]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_pos (by positivity : (0:ℝ) < 2^56),abs_mul,
        Nat.abs_cast]
      have h₃ : a*|v ⟨j,h⟩| ≤ |v ⟨j,h⟩| := mul_le_of_le_one_left (abs_nonneg _) ha.2
      have h₄ : (T.skew:ℝ)*|zw| ≤ T.skew := mul_le_of_le_one_right (Nat.cast_nonneg _) hw.z_le
      exact (add_le_add (mul_le_mul_of_nonneg_right h₃ (by positivity)) h₄).trans h₁.2
    · split
      · exact hw.z_le
      · exact hs
  · intro j hj
    have h : j < n := hn ▸ hj
    rw [key]
    simp only [pt,dif_pos h]
    have h₂ : (T.radOf j:ℝ) ≠ 0 := by exact_mod_cast (hv ⟨j,h⟩).1.ne'
    field_simp
    ring
  · rw [key]
    exact hw.arg
  · rw [key]
    exact hw.off

section real
variable (hT : T.Holds cuts cells sel mat)
include hT

theorem cutR_eq (k : Fin (m+2)) : T.cutR (T.pt v a x r zw zs) k = curve (cuts k) x := by
  rw [cutR,hT.cuts_eq,curve_eq]
  rfl
theorem velR_eq (k : Fin (m+2)) : T.velR (T.pt v a x r zw zs) k = a*speed sel v k := by
  have hs : Function.Injective sel := fun i j => hT.inj i j
  unfold velR
  rw [hT.n_eq,Finset.sum_range]
  by_cases h : ∃ j, idx sel j = k
  · obtain ⟨j,rfl⟩ := h
    rw [at_free hs,Finset.sum_eq_single j]
    · rw [hT.sel_eq,if_pos (show (sel j:ℕ)+1 = (idx sel j:ℕ) from rfl)]
      exact dif_pos j.isLt
    · intro b _ hb
      rw [hT.sel_eq,if_neg]
      intro e
      exact hb (hs (Fin.ext (Nat.succ.inj e)))
    · exact fun h => absurd (mem_univ _) h
  · rw [speed,dif_neg h,mul_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [hT.sel_eq,if_neg]
    exact fun e => h ⟨j,Fin.ext e⟩
theorem liftR_eq (i : Fin (m+1)) (c : Fin n) : T.liftR i c = (mat i c:ℝ)/2^T.lexp := by
  rw [liftR,hT.lift_eq]
theorem shiftR_eq (i : Fin (m+1)) :
    T.shiftR (T.pt v a x r zw zs) i = a*(∑ j, (mat i j:ℝ)*v j/2^T.lexp)-r := by
  unfold shiftR
  rw [hT.n_eq,Finset.sum_range,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [liftR_eq hT]
  have h : (T.pt v a x r zw zs).s j = a*v j := dif_pos j.isLt
  rw [h]
  ring

/-- The cells of the family. -/
noncomputable abbrev fam (cuts : Fin (m+2) → List ℤ) (cells : Fin (m+1) → Polynomial)
    (sel : Fin n → Fin m) (mat : Fin (m+1) → Fin n → ℤ) (lexp : ℕ) (x : ℝ) (v : Fin n → ℝ) :
    Fin (m+1) → PCell :=
  state (fun i => curve (cuts i) x) cells x sel v (fun i => ∑ j, (mat i j:ℝ)*v j/2^lexp)

/-- `signalR` is the signal of the project at the displaced node. -/
theorem signalR_eq (i : Fin (m+1)) (μ u : ℝ)
    (h : T.cutR (T.pt v a x r zw zs) (i+1)-T.cutR (T.pt v a x r zw zs) i ≠ 0) :
    T.signalR (T.pt v a x r zw zs) i μ u = RealCell (fam cuts cells sel mat T.lexp x v i) r a
      (posR (curve (cuts i.castSucc) x) (curve (cuts i.succ) x) μ u) := by
  have h₀ : T.cutR (T.pt v a x r zw zs) i = curve (cuts i.castSucc) x := cutR_eq hT i.castSucc
  have h₁ : T.cutR (T.pt v a x r zw zs) (i+1) = curve (cuts i.succ) x := cutR_eq hT i.succ
  rw [h₀,h₁] at h
  unfold signalR sigR
  rw [h₀,h₁,argR_eq _ _ _ _ h,shiftR_eq hT]
  have h₂ : T.coefR (T.pt v a x r zw zs) i = fun q => curveR x ((cells i).getD q []) := by
    funext q
    rw [coefR,hT.cells_eq]
    rfl
  rw [h₂,hT.cells_eq,←trial_eq]
  change _ = trial (cells i) x _+a*(∑ j, (mat i j:ℝ)*v j/2^T.lexp)-r
  ring

theorem leftR_eq (i : Fin (m+1)) :
    T.leftR (T.pt v a x r zw zs) i = left (fam cuts cells sel mat T.lexp x v i) a := by
  have h₀ := cutR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.castSucc
  have h₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.castSucc
  exact congrArg₂ (·+·) h₀ h₁
theorem rightR_eq (i : Fin (m+1)) :
    T.rightR (T.pt v a x r zw zs) i = right (fam cuts cells sel mat T.lexp x v i) a := by
  have h₀ := cutR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.succ
  have h₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.succ
  exact congrArg₂ (·+·) h₀ h₁
theorem dispR_eq (i : Fin (m+1)) (u : ℝ) : T.dispR (T.pt v a x r zw zs) i u =
    mixR (a*speed sel v i.castSucc) (a*speed sel v i.succ) u := by
  have h₀ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.castSucc
  have h₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.succ
  exact congrArg₂ (fun p q => mixR p q u) h₀ h₁
theorem placeR_eq (i : Fin (m+1)) (u : ℝ) : T.placeR (T.pt v a x r zw zs) i u =
    posR (curve (cuts i.castSucc) x) (curve (cuts i.succ) x)
      (mixR (a*speed sel v i.castSucc) (a*speed sel v i.succ) u) u := by
  have h₀ := cutR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.castSucc
  have h₁ := cutR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) i.succ
  unfold placeR
  rw [dispR_eq hT]
  exact congrArg₂ (fun p q => posR p q _ u) h₀ h₁

/-- The quadrature rule of the project on natural numbers. -/
noncomputable def ruleU (k : ℕ) : ℝ := if h : k < 48 then ruleNode ⟨k,h⟩ else 0
noncomputable def ruleW (k : ℕ) : ℝ := if h : k < 48 then ruleCoeff ⟨k,h⟩ else 0
omit hT in
theorem ruleU_eq (k : Fin 48) : ruleU k = ruleNode k := dif_pos k.isLt
omit hT in
theorem ruleW_eq (k : Fin 48) : ruleW k = ruleCoeff k := dif_pos k.isLt

/-- The data of the table are the panel data of the bridge. -/
theorem data_agree {U τ : ℕ → ℝ} (A : Fin (m+1) → Fin n → ℝ) (hA : ∀ i c, A i c = (mat i c:ℝ)/2^T.lexp)
    (hne : ∀ i < T.m+1, T.cutR (T.pt v a x r zw zs) (i+1)-T.cutR (T.pt v a x r zw zs) i ≠ 0) :
    (T.dataR (T.pt v a x r zw zs) ruleU ruleW U τ).Agree
      (Bridge.data (fam cuts cells sel mat T.lexp x v) a r A U τ) n := by
  have hm := hT.m_eq
  refine ⟨by simp [dataR,Bridge.data,hm],?_,?_,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    funext k
    rw [show i = ((⟨i,hi⟩:Fin (m+1)):ℕ) from rfl,Bridge.data_W]
    change T.massR _ ruleU ruleW _ k = _
    unfold massR
    rw [leftR_eq hT,rightR_eq hT,placeR_eq hT,ruleU_eq,ruleW_eq,Bridge.point_pos]
    rfl
  · intro i hi
    funext k
    rw [show i = ((⟨i,hi⟩:Fin (m+1)):ℕ) from rfl,Bridge.data_u]
    change T.nodeR _ ruleU _ k = _
    unfold nodeR
    rw [signalR_eq hT _ _ _ (hne _ (hm ▸ hi)),dispR_eq hT,ruleU_eq,Bridge.point_pos]
    rfl
  · intro f hf e
    have hf' : f < m := Nat.lt_of_succ_lt_succ hf
    rw [show f = ((⟨f,hf'⟩:Fin m):ℕ) from rfl,Bridge.data_L]
    cases e
    · change -0.02*T.rightR _ ((⟨f,hf'⟩:Fin m).castSucc:ℕ)^2 = _
      rw [rightR_eq hT]
      rfl
    · change -0.02*T.leftR _ ((⟨f,hf'⟩:Fin m).succ:ℕ)^2 = _
      rw [leftR_eq hT]
      rfl
  · intro f hf e
    have hf' : f < m := Nat.lt_of_succ_lt_succ hf
    rw [show f = ((⟨f,hf'⟩:Fin m):ℕ) from rfl,Bridge.data_v]
    have hlt : f < T.m+1 := by omega
    have hlt' : f+1 < T.m+1 := by omega
    cases e
    · have h₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) (⟨f,hf'⟩:Fin m).castSucc.succ
      change T.signalR _ ((⟨f,hf'⟩:Fin m).castSucc:ℕ) (T.velR _ ((⟨f,hf'⟩:Fin m).castSucc.succ:ℕ)) 1 = _
      rw [h₁,signalR_eq hT _ _ _ (hne _ hlt)]
      congr 1
      change _ = curve (cuts (⟨f,hf'⟩:Fin m).castSucc.succ) x+a*speed sel v (⟨f,hf'⟩:Fin m).castSucc.succ
      unfold posR
      ring
    · have h₁ := velR_eq hT (v:=v) (a:=a) (x:=x) (r:=r) (zw:=zw) (zs:=zs) (⟨f,hf'⟩:Fin m).succ.castSucc
      change T.signalR _ ((⟨f,hf'⟩:Fin m).succ:ℕ) (T.velR _ ((⟨f,hf'⟩:Fin m).succ.castSucc:ℕ)) (-1) = _
      rw [h₁,signalR_eq hT _ _ _ (hne _ hlt')]
      congr 1
      change _ = curve (cuts (⟨f,hf'⟩:Fin m).succ.castSucc) x+a*speed sel v (⟨f,hf'⟩:Fin m).succ.castSucc
      unfold posR
      ring
  · intro i hi c hc
    rw [show i = ((⟨i,hi⟩:Fin (m+1)):ℕ) from rfl,show c = ((⟨c,hc⟩:Fin n):ℕ) from rfl,Bridge.data_q,hA]
    exact liftR_eq hT _ _
end real
end W19.Table
