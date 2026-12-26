/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements
public import WitsBenchmark.B14
public import WitsBenchmark.SplitFinal_T
public import WitsBenchmark.CP86Measured_T

@[expose] public section

/-! Assembly: the layers of PanStatements and the acceptance of 14 arc panels (d0 .. d12, q13) and one wide panel give exactly the premises of the
split theorems: `ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear`. No node statement of E.18 (`ArcNode` and so on) is used. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has Gd Pd Nd Cd Bk Cr Sd St Tb Sg)
open Wits.Gaussian.V14.Interpolation (node pin)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family arcFamily wideFamily cutPos)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)

/-- all layers -/
structure Layers : Prop where
  table : TableLayer
  cell : CellLayer
  sum : SumLayer
  solve : SolveLayer
  row : RowLayer
  force : ForceLayer
  weight : WeightLayer
  curve : CurveLayer
  score : ScoreLayer

/-! ### Plumbing of the tests -/
theorem gd_true {b x : Bool} (h : Pan.gd b false x = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl,h⟩
theorem eqL_eq : ∀ {l l' : List ℕ}, Pan.eqL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Nat.beq a b) false (Pan.eqL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gd_true h'
    rw [Nat.eq_of_beq_eq_true h₁,eqL_eq h₂]
theorem eqLL_eq : ∀ {l l' : List (List ℕ)}, Pan.eqLL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Pan.eqL a b) false (Pan.eqLL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gd_true h'
    rw [eqL_eq h₁,eqLL_eq h₂]
theorem segD_eq (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) (S : List (List ℕ)) :
    Pan.segD g Hs Hr d p As s S = Pan.eqLL (Pan.segY g Hs Hr d p.cd As s) S := by cases p; rfl
/-- what a segment returns from the last state of the solver -/
def tail2 (rows : List ℕ) (s : Sg) (st : St) : List (List ℕ) :=
  St.rec (motive := fun _ => List (List ℕ)) [] (fun _ _ _ out => Pan.segR (Pan.rowsM rows) s.rn s.rf s.ln s.lf out) st
theorem segY_eq (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (cd : List Cd) (As : List (List ℕ)) (s : Sg) :
    Pan.segY g Hs Hr d cd As s = Pan.rowsG [] g fun rows => tail2 rows s
      (Pan.cellD true Hs cd As s.j fun pc ps p => Pan.cellD true Hs cd As (Nat.succ s.j) fun qc qs q =>
        Pan.cellD false Hr cd As (Nat.succ (Nat.succ s.j)) fun rc rs r => Pan.cellD false Hr cd As (Nat.succ (Nat.succ (Nat.succ s.j))) fun sc ss t =>
        Pan.stF (Pan.blockD d s.b pc ps p qc qs q rc rs r sc ss t s.st) fun st => Pan.blockD d s.b' pc ps p qc qs q rc rs r sc ss t st) := by
  cases s; rfl

/-! ### One panel -/
variable {m : ℕ}
/-- all tests of a panel are accepted and its data belong to `D`; `Hs, Hr` are the literals of the family -/
def Accepted (Hs Hr : List ℕ) (D : Desc m) : Prop :=
  ∃ (g : Gd) (p : Pd) (As : List (List ℕ)) (sg : ℕ → Sg) (Ss : List (List (List ℕ))), Fits D g p ∧ Pan.tabT g Hs Hr = true ∧
    Pan.gate p As = true ∧ Pan.cellsT g p As = true ∧ Ss.length = m+2 ∧
    (∀ j ≤ m+1, SegFits D j (sg j) ∧ Ss.getD j [] ≠ [] ∧ Pan.segD g Hs Hr (dep m j) p As (sg j) (Ss.getD j []) = true) ∧
    Pan.rowsD g p D.G Ss = true ∧ Pan.extraT m p As ((List.range (m+2)).map sg) = true

theorem Layers.panel (H : Layers) {D : Desc m} (hst : D.Straight) (hD : D.Good) {Hs Hr : List ℕ} (h : Accepted Hs Hr D) : RowsOk D := by
  obtain ⟨g,p,As,sg,Ss,hF,h₀,h₁,h₂,hl,h₃,h₄,h₅⟩ := h
  obtain ⟨hT,hSm,hRe⟩ := extra_ok hF h₅
  obtain ⟨rows,hR,hC,hG⟩ := H.table D.q g Hs Hr hF.common h₀
  obtain ⟨⟨shift,Ts,ps,Ds,V,hV⟩,hM,hS⟩ := H.cell D g p As hD hF h₁ h₂
  refine H.row D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl (fun j hj => ?_) h₄
  obtain ⟨hs,hn,ht⟩ := h₃ j hj
  obtain ⟨c₁,s₁,c₂,s₂,c₃,s₃,c₄,s₄,P,Q,R,S,e₁,e₂,e₃,e₄,hB⟩ := H.sum D g p As rows Hs Hr j (sg j) hD hF hR hC hM hS hT hSm hj hs (by
    have := hRe j hj (sg 0)
    rwa [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range] at this)
  obtain ⟨a,b,ha,ea⟩ := hB _ List.mem_cons_self
  obtain ⟨a',b',ha',ea'⟩ := hB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [segD_eq,segY_eq,hG,hs.num,e₁,e₂,e₃,e₄,ea] at ht
  simp only [ea'] at ht
  have hq := eqLL_eq ht
  generalize hU : Pan.stF (Pan.walk (sg j).b.hm _ _ _ _ _ _ _ _ _) _ = U at hq
  cases U with
  | bad => exact absurd hq.symm hn
  | ok e qs bs out =>
    obtain ⟨b,hb⟩ := H.solve D g p j (sg j) a b a' b' e qs bs out hD hF hS hj hs ha ha' hU
    exact ⟨_,_,_,_,out,b,hb,hq.symm,hs.rn,hs.rf,hs.ln,hs.lf⟩

theorem RowsOk.small {D : Desc m} (h : RowsOk D) {v : ℝ} (hv : |v| ≤ 1) {e J S : ℝ} (h₁ : ∀ i, D.eN i+D.δ ≤ e) (h₂ : ∀ i, D.eJ i+2*D.δ ≤ J)
    (h₃ : D.eS+D.δ ≤ S) : Small (D.F v) D.k D.track D.q e J S :=
  ⟨fun i j => (h.nodes v hv i j).trans (h₁ i),fun i hi => (h.jump v hv i hi).trans (h₂ i),fun i hi l hl => (h.strip v hv i hi l hl).trans h₃⟩

/-! ### The two families -/
def arcD (x₀ h : ℝ) (eN : Fin 12 → ℝ) (eS : ℝ) (eJ : Fin 11 → ℝ) (eF : ℝ) (G tE tM : ℕ) (κ : ℝ) (C sh : Fin 12 → ℕ) : Desc 11 where
  fam := arcFamily
  x₀ := x₀
  h := h
  s := pin/2
  e := 1
  rate := 2/pin
  cuts := Wits.Gaussian.V14.Outer.Arc.cuts
  cells := Wits.Gaussian.V14.Outer.Arc.cells
  k := 5
  q := 1.14
  track i := i ≠ 0 ∧ i ≠ 11
  eN := eN
  eS := eS
  eJ := eJ
  eF := eF
  G := G
  tE := tE
  tM := tM
  κ := κ
  C := C
  sh := sh
def wideD (x₀ h : ℝ) (eN : Fin 13 → ℝ) (eS : ℝ) (eJ : Fin 12 → ℝ) (eF : ℝ) (G tE tM : ℕ) (κ : ℝ) (C sh : Fin 13 → ℕ) : Desc 12 where
  fam := wideFamily
  x₀ := x₀
  h := h
  s := 0.16
  e := 0
  rate := 6.25
  cuts := Wits.Gaussian.V14.Outer.Wide13.cuts
  cells := Wits.Gaussian.V14.Outer.Wide13.cells
  k := 6
  q := 1.15
  track _ := True
  eN := eN
  eS := eS
  eJ := eJ
  eF := eF
  G := G
  tE := tE
  tM := tM
  κ := κ
  C := C
  sh := sh

open Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family (arc wide arc_center wide_center arc_total wide_total arc_cloud wide_cloud arc_charges
  wide_charges arc_extension_error wide_extension_error)

section
variable {x₀ h eS eF κ : ℝ} {G tE tM : ℕ}
theorem range_of {b v : ℝ} (h₀ : 0 ≤ h) (h₁ : -b ≤ x₀-h) (h₂ : x₀+h ≤ b) (hv : |v| ≤ 1) : |x₀+h*v| ≤ b := by
  obtain ⟨a,c⟩ := abs_le.mp hv
  have l := mul_le_mul_of_nonneg_left a h₀
  have u := mul_le_mul_of_nonneg_left c h₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem arcD_good {eN : Fin 12 → ℝ} {eJ : Fin 11 → ℝ} {C sh : Fin 12 → ℕ} (h₀ : 0 < h) (h₁ : h ≤ 0.21) (h₂ : -1.05 ≤ x₀-h) (h₃ : x₀+h ≤ 1.05)
    (ht : (tE ≤ 117 ∧ tM ≤ 120 ∧ κ = 2e-15) ∨ (tE ≤ 103 ∧ tM ≤ 110 ∧ κ = 8e-20)) : (arcD x₀ h eN eS eJ eF G tE tM κ C sh).Good where
  phase _ := rfl
  rate _ := rfl
  shift x := by show (1+x)*pin/2 = pin/2*((1:ℕ)+x); push_cast; ring
  cuts _ := rfl
  cells _ := rfl
  range v hv := range_of h₀.le h₂ h₃ hv
  half := ⟨h₀,h₁⟩
  small := by norm_num
  strip := by show (1:ℝ) ≤ 1.14 ∧ (1.14:ℝ) ≤ 1.15; norm_num
  speed := by show 0 ≤ 2/pin ∧ 2/pin ≤ 6.25; norm_num [pin]
  scale := by show 0 ≤ pin/2 ∧ pin/2 ≤ 1.65 ∧ 1 ≤ 1; norm_num [pin]
  tol := ht
  ok x hx := ⟨20,21.4,5000,arc hx⟩
  cloud x hx := arc_cloud hx
  center x hx := arc_center hx
  total x hx := arc_total hx
  charges x hx := arc_charges hx
  extension x hx := arc_extension_error hx
theorem wideD_good {eN : Fin 13 → ℝ} {eJ : Fin 12 → ℝ} {C sh : Fin 13 → ℕ} (h₀ : 0 < h) (h₁ : h ≤ 0.21) (h₂ : -1.05 ≤ x₀-h) (h₃ : x₀+h ≤ 1.05)
    (ht : (tE ≤ 117 ∧ tM ≤ 120 ∧ κ = 2e-15) ∨ (tE ≤ 103 ∧ tM ≤ 110 ∧ κ = 8e-20)) : (wideD x₀ h eN eS eJ eF G tE tM κ C sh).Good where
  phase _ := rfl
  rate _ := rfl
  shift x := by show 0.16*x = 0.16*((0:ℕ)+x); push_cast; ring
  cuts _ := rfl
  cells _ := rfl
  range v hv := range_of h₀.le h₂ h₃ hv
  half := ⟨h₀,h₁⟩
  small := by norm_num
  strip := by show (1:ℝ) ≤ 1.15 ∧ (1.15:ℝ) ≤ 1.15; norm_num
  speed := by show (0:ℝ) ≤ 6.25 ∧ (6.25:ℝ) ≤ 6.25; norm_num
  scale := by show (0:ℝ) ≤ 0.16 ∧ (0.16:ℝ) ≤ 1.65 ∧ 0 ≤ 1; norm_num
  tol := ht
  ok x hx := ⟨8,16.25,80,wide hx⟩
  cloud x hx := wide_cloud hx
  center x hx := wide_center hx
  total x hx := wide_total hx
  charges x hx := wide_charges hx
  extension x hx := wide_extension_error hx
end

/-! ### All panels -/
/-- centres and half-widths of the panels d0 .. d11 -/
def cx (j : ℕ) : ℝ := if j ≤ 10 then (-40547+6906*j)/44000 else 803/1000
def ch (j : ℕ) : ℝ := if j ≤ 10 then 3453/44000 else 153/2000
def coarseD (j G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (cx j) (ch j) (fun _ => 1e-10) 1e-9 (fun _ => 1e-10) 1e-9 G 117 120 2e-15 C sh
/-- node tolerances of the panels d12 and q13 -/
def n12 : Fin 12 → ℝ := ![1.2e-12,4.6e-13,5e-13,6.9e-13,6e-13,2.9e-13,8.8e-13,8.9e-13,8.3e-13,6.5e-13,4.9e-13,1.23e-12]
def n13 : Fin 12 → ℝ := ![2.8e-12,1.07e-12,1.17e-12,1.69e-12,1.47e-12,7e-13,2.19e-12,2.21e-12,1.97e-12,1.48e-12,1.12e-12,3.05e-12]
def firstD (G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (239/250) (153/2000) n12 4e-12 (fun _ => 4.7e-13) 1e-18 G 103 110 8e-20 C sh
def nextD (G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (39/40) (187/2500) n13 4e-12 (fun _ => 1.18e-12) 1e-18 G 103 110 8e-20 C sh
def nearD (G : ℕ) (C sh : Fin 13 → ℕ) : Desc 12 := wideD 0 (1/5) (fun _ => 1e-13) 4e-12 (fun _ => 1e-13) 1e-18 G 103 110 8e-20 C sh

/-- the polynomial of an arc panel follows the comparison force; its derivative follows the derivative -/
def Follows (x₀ h : ℝ) (G : ℕ) : Prop := ∀ v, |v| ≤ 1 → |val G v+2.24e-7*sin (π/2*(1+(x₀+h*v)))| ≤ 1e-9
def Slopes (x₀ h : ℝ) (G : ℕ) : Prop := ∀ v, |v| ≤ 1 → |deriv (val G) v/h*(2/pin)+2.24e-7*cos (π/2*(1+(x₀+h*v)))*(π/pin)| ≤ 1e-9

/-- **The certificates**: data that belong to the families, accepted by the tests, and three elementary facts on the polynomials `G`. -/
structure Panels (Hs Hr : List ℕ) : Prop where
  coarse : ∀ j < 12, ∃ G C sh, Follows (cx j) (ch j) G ∧ Accepted Hs Hr (coarseD j G C sh)
  first : ∃ G C sh, Follows (239/250) (153/2000) G ∧ Slopes (239/250) (153/2000) G ∧ Accepted Hs Hr (firstD G C sh)
  next : ∃ G C sh, Slopes (39/40) (187/2500) G ∧ Accepted Hs Hr (nextD G C sh)
  near : ∃ G C sh, (∀ v, |v| ≤ 1 → |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10) ∧ Accepted Hs Hr (nearD G C sh)

theorem Accepted.size {D : Desc m} {Hs Hr : List ℕ} (h : Accepted Hs Hr D) : ∀ n < 24, |dig D.G n| ≤ 1e-6 := by
  obtain ⟨g,p,As,sg,Ss,hF,-⟩ := h
  exact hF.G.2

theorem inside {x₀ h x : ℝ} (h₀ : 0 < h) (h₁ : x₀-h ≤ x) (h₂ : x ≤ x₀+h) : ∃ v, |v| ≤ 1 ∧ x₀+h*v = x := by
  refine ⟨(x-x₀)/h,?_,by field_simp; (try ring)⟩
  rw [abs_le,le_div_iff₀ h₀,div_le_iff₀ h₀]
  constructor <;> linarith

/-! ### Force and rows of the coarse part -/
theorem coarse_force (H : Layers) {j G : ℕ} {C sh : Fin 12 → ℕ} (hD : (coarseD j G C sh).Good) (h : RowsOk (coarseD j G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (cx j+ch j*v)).continuousForce-val G v| ≤ 1.2e-8 := by
  obtain ⟨W,U,hW,h₀,h₁,h₂,h₃⟩ := H.weight.all _ (hD.range v hv)
  refine (H.force _ v W U hD h hv hW).trans ?_
  have d : (coarseD j G C sh).δ = 55*1.6e-15+6e5*2e-15+1e-14 := rfl
  have e₁ : ∑ i, W i*((coarseD j G C sh).eN i+(coarseD j G C sh).δ) = (∑ i, W i)*(1e-10+(55*1.6e-15+6e5*2e-15+1e-14)) := by
    rw [sum_mul]; rfl
  have e₂ : ∑ i, (if i = (coarseD j G C sh).k then 0 else U i*((coarseD j G C sh).eJ i+2*(coarseD j G C sh).δ)) ≤
      (∑ i, U i)*(1e-10+2*(55*1.6e-15+6e5*2e-15+1e-14)) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    split_ifs
    · exact mul_nonneg (h₁ i) (by norm_num)
    · exact le_rfl
  have e₃ : (coarseD j G C sh).eF = 1e-9 := rfl
  rw [e₁,e₃,d]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ (by norm_num)) (e₂.trans (mul_le_mul_of_nonneg_right h₃ (by norm_num)))) le_rfl) le_rfl).trans ?_
  norm_num

theorem first_force (H : Layers) {G : ℕ} {C sh : Fin 12 → ℕ} (hD : (firstD G C sh).Good) (h : RowsOk (firstD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (239/250+153/2000*v)).continuousForce-val G v| ≤ 1.6e-12 := by
  have hx : 239/250+153/2000*v ∈ Set.Icc (0.879:ℝ) 1.05 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    constructor <;> linarith
  refine (H.force _ v Wa Ua hD h hv (H.weight.late _ hx)).trans ?_
  show (∑ i, Wa i*(n12 i+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 11, if i = 5 then 0 else Ua i*(4.7e-13+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (1.6e-12:ℝ)
  simp [Fin.sum_univ_succ,Wa,Ua,n12]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num
theorem next_force (H : Layers) {G : ℕ} {C sh : Fin 12 → ℕ} (hD : (nextD G C sh).Good) (h : RowsOk (nextD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (39/40+187/2500*v)).continuousForce-val G v| ≤ 3.1e-12 := by
  have hx : 39/40+187/2500*v ∈ Set.Icc (0.879:ℝ) 1.05 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    constructor <;> linarith
  refine (H.force _ v Wa Ua hD h hv (H.weight.late _ hx)).trans ?_
  show (∑ i, Wa i*(n13 i+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 11, if i = 5 then 0 else Ua i*(1.18e-12+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (3.1e-12:ℝ)
  simp [Fin.sum_univ_succ,Wa,Ua,n13]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num
theorem near_force (H : Layers) {G : ℕ} {C sh : Fin 13 → ℕ} (hD : (nearD G C sh).Good) (h : RowsOk (nearD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(wideFamily (0+1/5*v)).continuousForce-val G v| ≤ 6e-13 := by
  have hx : |0+1/5*v| ≤ 0.2 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  refine (H.force _ v Ww Uw hD h hv (H.weight.wide _ hx)).trans ?_
  show (∑ i, Ww i*(1e-13+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 12, if i = 6 then 0 else Uw i*(1e-13+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (6e-13:ℝ)
  simp [Fin.sum_univ_succ,Ww,Uw]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num

/-! ### Goodness of the 15 panels -/
theorem coarse_good {j : ℕ} (hj : j < 12) (G : ℕ) (C sh : Fin 12 → ℕ) : (coarseD j G C sh).Good := by
  have a : (j:ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ hj
  have b : (0:ℝ) ≤ j := Nat.cast_nonneg j
  refine arcD_good ?_ ?_ ?_ ?_ (Or.inl ⟨le_rfl,le_rfl,rfl⟩) <;> simp only [cx,ch] <;> split_ifs <;> norm_num <;> linarith
theorem first_good (G : ℕ) (C sh : Fin 12 → ℕ) : (firstD G C sh).Good :=
  arcD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)
theorem next_good (G : ℕ) (C sh : Fin 12 → ℕ) : (nextD G C sh).Good :=
  arcD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)
theorem near_good (G : ℕ) (C sh : Fin 13 → ℕ) : (nearD G C sh).Good :=
  wideD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)

/-! ### The free cuts of the 15 panels are straight -/
theorem arc_cut : Wits.Gaussian.V14.Outer.Arc.cuts (5:Fin 11).castSucc.succ = 1317849849407312664000::1317849849407312664000::List.replicate 19 0 := by rfl
theorem wide_cut : Wits.Gaussian.V14.Outer.Wide13.cuts (6:Fin 12).castSucc.succ = 2635699698814625328000::128000000000000000000::List.replicate 19 0 := by rfl
theorem arc_straight {x₀ h : ℝ} {eN : Fin 12 → ℝ} {eS : ℝ} {eJ : Fin 11 → ℝ} {eF : ℝ} {G tE tM : ℕ} {κ : ℝ} {C sh : Fin 12 → ℕ} (h₀ : 1/100 ≤ h) (h₁ : -0.93 ≤ x₀) :
    (arcD x₀ h eN eS eJ eF G tE tM κ C sh).Straight := by
  refine ⟨_,_,_,arc_cut,fun c hc => List.eq_of_mem_replicate hc,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,h₀,?_⟩
  show 0.1 ≤ ((1317849849407312664000:ℤ):ℝ)/Pan.SC+((1317849849407312664000:ℤ):ℝ)/Pan.SC*x₀
  unfold Pan.SC; norm_num; linarith
theorem coarse_straight {j : ℕ} (hj : j < 12) (G : ℕ) (C sh : Fin 12 → ℕ) : (coarseD j G C sh).Straight := by
  have b : (0:ℝ) ≤ j := Nat.cast_nonneg j
  refine arc_straight ?_ ?_ <;> simp only [cx,ch] <;> split_ifs <;> norm_num <;> linarith
theorem first_straight (G : ℕ) (C sh : Fin 12 → ℕ) : (firstD G C sh).Straight := arc_straight (by norm_num) (by norm_num)
theorem next_straight (G : ℕ) (C sh : Fin 12 → ℕ) : (nextD G C sh).Straight := arc_straight (by norm_num) (by norm_num)
theorem near_straight (G : ℕ) (C sh : Fin 13 → ℕ) : (nearD G C sh).Straight := by
  refine ⟨_,_,_,wide_cut,fun c hc => List.eq_of_mem_replicate hc,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,
    by show (1:ℝ)/100 ≤ 1/5; norm_num,?_⟩
  show 0.1 ≤ ((2635699698814625328000:ℤ):ℝ)/Pan.SC+((128000000000000000000:ℤ):ℝ)/Pan.SC*0
  unfold Pan.SC; norm_num

/-- the panels d0 .. d11 cover `[-1,0.8795]` -/
theorem cover {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 0.8795) : ∃ j < 12, ∃ v, |v| ≤ 1 ∧ cx j+ch j*v = x := by
  rcases le_total x 0.7265 with h | h
  · set n := ⌊(x+1)*44000/6906⌋₊ with hn
    have hp : 0 ≤ (x+1)*44000/6906 := by have : 0 ≤ x+1 := by linarith
                                         positivity
    have l : (n:ℝ) ≤ (x+1)*44000/6906 := Nat.floor_le hp
    have u : (x+1)*44000/6906 < n+1 := Nat.lt_floor_add_one _
    rcases Nat.lt_or_ge n 11 with c | c
    · refine ⟨n,by omega,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> rw [if_pos (by omega)] <;> (try rw [if_pos (by omega)]) <;> linarith
    · have c' : (11:ℝ) ≤ n := by exact_mod_cast c
      refine ⟨10,by norm_num,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> norm_num <;> linarith
  · refine ⟨11,by norm_num,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> norm_num <;> linarith

/-- everything that is needed below 3.1838 -/
theorem early (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 0.9329) :
    |(arcFamily x).continuousForce+2.24e-7*sin (π/2*(1+x))| ≤ 1.3e-8 ∧
      Small (arcFamily x) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 1.4e-9 2.7e-9 2.4e-9 := by
  rcases le_total x 0.8795 with q | q
  · obtain ⟨j,hj,v,hv,rfl⟩ := cover h₀ q
    obtain ⟨G,C,sh,hg,ha⟩ := h.coarse j hj
    have hD := coarse_good hj G C sh
    have hR := H.panel (coarse_straight hj G C sh) hD ha
    refine ⟨?_,hR.small hv (fun i => ?_) (fun i => ?_) ?_⟩
    · have a := abs_le.mp (coarse_force H hD hR hv)
      have b := abs_le.mp (hg v hv)
      rw [abs_le]
      constructor <;> linarith
    · show (1e-10:ℝ)+(55*1.6e-15+6e5*2e-15+1e-14) ≤ 1.4e-9; norm_num
    · show (1e-10:ℝ)+2*(55*1.6e-15+6e5*2e-15+1e-14) ≤ 2.7e-9; norm_num
    · show (1e-9:ℝ)+(55*1.6e-15+6e5*2e-15+1e-14) ≤ 2.4e-9; norm_num
  · obtain ⟨v,hv,rfl⟩ := inside (x₀:=239/250) (h:=153/2000) (x:=x) (by norm_num) (by linarith) (by linarith)
    obtain ⟨G,C,sh,hg,-,ha⟩ := h.first
    have hD := first_good G C sh
    have hR := H.panel (first_straight G C sh) hD ha
    refine ⟨?_,hR.small hv (fun i => ?_) (fun i => ?_) ?_⟩
    · have a := abs_le.mp (first_force H hD hR hv)
      have b := abs_le.mp (hg v hv)
      rw [abs_le]
      constructor <;> linarith
    · show n12 i+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1.4e-9
      fin_cases i <;> norm_num [n12]
    · show (4.7e-13:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 2.7e-9; norm_num
    · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 2.4e-9; norm_num
/-- the rows between 3.1838 and 3.348 -/
theorem late (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (h₀ : 0.9002 ≤ x) (h₁ : x ≤ 1.0498) :
    Small (arcFamily x) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 1e-11 1e-11 1e-11 := by
  obtain ⟨v,hv,rfl⟩ := inside (x₀:=39/40) (h:=187/2500) (x:=x) (by norm_num) (by linarith) (by linarith)
  obtain ⟨G,C,sh,-,ha⟩ := h.next
  have hD := next_good G C sh
  refine (H.panel (next_straight G C sh) hD ha).small hv (fun i => ?_) (fun i => ?_) ?_
  · show n13 i+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11
    fin_cases i <;> norm_num [n13]
  · show (1.18e-12:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
  · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
theorem near (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (hx : |x| ≤ 0.2) : Small (wideFamily x) 6 (fun _ => True) 1.15 4e-13 4e-13 1e-11 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨v,hv,rfl⟩ := inside (x₀:=0) (h:=1/5) (x:=x) (by norm_num) (by linarith) (by linarith)
  obtain ⟨G,C,sh,-,ha⟩ := h.near
  have hD := near_good G C sh
  refine (H.panel (near_straight G C sh) hD ha).small hv (fun i => ?_) (fun i => ?_) ?_
  · show (1e-13:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 4e-13; norm_num
  · show (1e-13:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 4e-13; norm_num
  · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
end PanPlan

namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Interpolation (pin)
open Interpolation.Extension (arcX wideX arcX_rate)
open Interpolation.Extension.Assembly (arc_deriv)
open Need (WideNear)
open Reference (benchmark)
open PanPlan (Layers Panels)

theorem arcX_mem {t a b : ℝ} (h₀ : a ≤ t) (h₁ : t ≤ b) : 2*a/pin-1 ≤ arcX t ∧ arcX t ≤ 2*b/pin-1 := by
  have hp : (0:ℝ) < pin := by norm_num [pin]
  unfold arcX
  constructor <;> gcongr

theorem angle (t : ℝ) : Real.pi/2*(1+arcX t) = PhasePrices.ω*t := by
  have e : PhasePrices.ω = Real.pi/pin := rfl
  have hp : pin ≠ 0 := by norm_num [pin]
  rw [e,arcX]
  field_simp
  (try ring)

/-- **the skeleton**: the layers and the accepted panels give exactly the premises of `all_nine`, `theorem61_split_nine`; b₁, b₂ are the reads of the base (CP86Measured) -/
theorem premises_of_panels (b₁ : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16)
    (b₂ : ∃ d, HasDerivAt wideCost d phase ∧ |d| < 1e-24) (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) : ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear := by
  have hc : cut = 3.177 := rfl
  have hq : phase = 3.29462462351828166 := rfl
  have hp : pin = 3.29462462351828166 := rfl
  refine ⟨⟨fun t ht => ?_,?_,?_,?_,?_⟩,fun t ht => ?_,fun t h₀ h₁ => ?_,⟨?_,?_,fun t ht => ?_⟩⟩
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hd := (arc_deriv (θ:=t) ⟨ht.1,ht.2.trans (by rw [hc,hp]; norm_num)⟩).self_of_nhds
    have he := (abs_le.mp (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hc,hp]; norm_num))).1).2
    rw [hd.deriv,←angle t]
    linarith
  · obtain ⟨G,C,sh,-,hs,ha⟩ := h.first
    have hD := PanPlan.first_good G C sh
    exact H.curve.first G ha.size (fun v hv => PanPlan.first_force H hD (H.panel (PanPlan.first_straight G C sh) hD ha) hv) hs
  · obtain ⟨G,C,sh,hs,ha⟩ := h.next
    have hD := PanPlan.next_good G C sh
    exact H.curve.next G ha.size (fun v hv => PanPlan.next_force H hD (H.panel (PanPlan.next_straight G C sh) hD ha) hv) hs
  · exact b₁.1
  · obtain ⟨w,hw,hm⟩ := b₁.2
    rw [hw.deriv]; exact hm
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hs := PanPlan.late H h (x:=arcX t) (le_trans (by rw [hp]; norm_num) a) (b.trans (by rw [hp]; norm_num))
    exact (H.score.arc t ⟨le_trans (by norm_num) ht.1,ht.2.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨a,b⟩ := arcX_mem h₀ h₁.le
    have hs := (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hp]; norm_num))).2
    exact (H.score.arc t ⟨h₀,h₁.le.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨G,C,sh,hs,ha⟩ := h.near
    have hD := PanPlan.near_good G C sh
    exact H.curve.wide G ha.size (fun v hv => PanPlan.near_force H hD (H.panel (PanPlan.near_straight G C sh) hD ha) hv) hs
  · obtain ⟨w,hw,hm⟩ := b₂
    rw [hw.deriv]; exact hm
  · have hx : |wideX t| ≤ 0.2 := by
      rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
      exact (show |t-pin| ≤ 0.021 from ht).trans (by norm_num)
    have hs := H.score.wide t (ht.trans (by norm_num)) _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (PanPlan.near H h hx)
    exact ⟨hs.gradient.trans (by norm_num),hs.jumps.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 2),hs.strip⟩
end Wits.Gaussian.V14.Split
end
