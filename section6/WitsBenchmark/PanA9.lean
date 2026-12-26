/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements
public import WitsBenchmark.PanA8
public import WitsBenchmark.CP52Mesh_T

@[expose] public section

/-! Lane A, file 9: the layer of the cells. The layer is proved with the errors `momErr'` of the moments in place of `momErr`; everything else is as
stated in PanStatements. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Has Gd Pd Cd Cel Nd Is Runs N0 one combs comb nrm low TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos blend density)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd}

/-- `Mom` with the errors that the test guarantees -/
def Mom' {m : ℕ} (D : Desc m) (As : List (List ℕ)) : Prop :=
  As.length = m+1 ∧ ∀ i : Fin (m+1), (As.getD i.val []).length = 21 ∧
    ∀ n ≤ 20, Has ((As.getD i.val []).getD n 0) (D.amp i n) (momErr' n)

theorem Near.has {U : ℕ} {f h : ℝ → ℝ} {e r : ℝ} (hU : Near U f e) (he : e/2^104 ≤ r) (hf : ∀ v : ℝ, |v| ≤ 1 → h v = f v) : Has U h r :=
  let ⟨_,h1,h2⟩ := hU; h1.has fun v hv => by rw [hf v hv]; exact (h2 v hv).trans he
theorem fsum {n : ℕ} (f : Fin n → ℝ) : ((List.finRange n).map f).sum = ∑ j, f j := by rw [← List.ofFn_eq_map,List.sum_ofFn]
theorem f2_get {α β : Type} {R : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ R l k) (a : α) {i : ℕ} (hi : i < k.length) : R (l.getD i a) k[i] := by
  have hl : i < l.length := h.length_eq ▸ hi
  rw [List.getD_eq_getElem _ _ hl]; exact h.get hl hi

/-! ### The family -/
/-- facts about one cell at one phase -/
structure Geo (D : Desc m) (i : Fin (m+1)) (x : ℝ) : Prop where
  x₀ : |cutPos x (D.cuts i.castSucc)| ≤ 50
  x₁ : |cutPos x (D.cuts i.succ)| ≤ 50
  lo : 3.48 ≤ cutPos x (D.cuts i.succ)-cutPos x (D.cuts i.castSucc)
  hi : cutPos x (D.cuts i.succ)-cutPos x (D.cuts i.castSucc) ≤ 12.2
  signal : ∀ z : ℝ, |z| ≤ 1 → |Wits.Gaussian.V14.Outer.trial (D.cells i) x z| ≤ 48.4
theorem geo (hD : D.Good) (i : Fin (m+1)) {x : ℝ} (hx : |x| ≤ 1.05) : Geo D i x := by
  obtain ⟨n,E,B,h⟩ := hD.ok x hx
  have h := h i
  rw [hD.phase,hD.cuts,hD.cells] at h
  refine ⟨h.facts.x₀,h.facts.x₁,h.facts.length,h.length,fun z hz => ?_⟩
  have h1 := h.facts.signal z hz; have h2 := h.shift
  have := abs_sub_abs_le_abs_sub (Wits.Gaussian.V14.Outer.trial (D.cells i) x z) (D.fam x).shift
  linarith
theorem cut50 (hD : D.Good) (i : Fin (m+2)) {x : ℝ} (hx : |x| ≤ 1.05) : |cutPos x (D.cuts i)| ≤ 50 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (geo hD (Fin.last m) hx).x₁
  · exact (geo hD j hx).x₀
theorem le105 {x : ℝ} (h : |x| ≤ 1) : |x| ≤ 1.05 := h.trans (by norm_num)
theorem cutC (hD : D.Good) (i : Fin (m+2)) : ∀ c ∈ D.cuts i, |ordinate c| ≤ 100 := cut_coef fun _ hx => cut50 hD i (le105 hx)
theorem cellC (hD : D.Good) (i : Fin (m+1)) : ∀ l ∈ D.cells i, ∀ c ∈ l, |ordinate c| ≤ 194 := cell_coef fun _ hx z hz => (geo hD i (le105 hx)).signal z hz

/-! ### The common part of both tests -/
/-- an affine function from its two integers -/
theorem aff {U : ℕ} {a h : ℤ} (hU : (U:ℤ) = N0+a+h*2^256) {y t : ℝ} (ha : |(a:ℝ)/2^104-y| ≤ 1/2^104) (hh : |(h:ℝ)/2^104-t| ≤ 1/2^104) (hy : |y| ≤ 4) (ht : |t| ≤ 4) :
    ∃ c, Is U 1 c ∧ ∀ v : ℝ, |v| ≤ 1 → |y+t*v-c v| ≤ 2/2^104 := by
  have big : ∀ {a : ℤ} {y : ℝ}, |(a:ℝ)/2^104-y| ≤ 1/2^104 → |y| ≤ 4 → |a| < 2^124 := fun {a y} h hy => by
    have h4 : |(a:ℝ)/2^104| < 2^20 := by
      have := abs_sub_abs_le_abs_sub ((a:ℝ)/2^104) y; linarith [show (1:ℝ)/2^104 ≤ 1 by norm_num,show (5:ℝ) < 2^20 by norm_num]
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_lt_iff₀ (by positivity),← pow_add] at h4; exact_mod_cast h4
  refine ⟨_,affine_is hU (big ha hy) (big hh ht),fun v hv => ?_⟩
  rw [show y+t*v-((a:ℝ)/2^104+(h:ℝ)/2^104*v) = -(((a:ℝ)/2^104-y)+((h:ℝ)/2^104-t)*v) by ring,abs_neg]
  have l : |((h:ℝ)/2^104-t)*v| ≤ 1/2^104 := by rw [abs_mul]; exact (mul_le_mul hh hv (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  exact (abs_add_le _ _).trans ((add_le_add ha l).trans (le_of_eq (by ring)))
theorem par (hD : D.Good) : |D.x₀| ≤ 2 ∧ |D.h| ≤ 2 := by
  constructor
  · have := hD.range 0 (by simp); unfold Desc.X at this; rw [mul_zero,add_zero] at this; linarith
  · rw [abs_of_pos hD.half.1]; linarith [hD.half.2]
theorem ct_x (hD : D.Good) (hF : Fits D g p) : CT D.X p.x 1 2 := by
  obtain ⟨a,h,h1,h2,h3⟩ := hF.x
  exact aff h1 h2 h3 (by linarith [(par hD).1]) (by linarith [(par hD).2])

theorem shift_run (hD : D.Good) (hF : Fits D g p) : Runs (fun _ z k => Pan.mc z p.pin p.x1 k) fun Y => Near Y (fun v => (D.F v).shift) 30 := by
  obtain ⟨s0,s1,s2⟩ := hD.scale
  have he0 : (0:ℝ) ≤ D.e := Nat.cast_nonneg _
  have he1 : (D.e:ℝ) ≤ 1 := by exact_mod_cast s2
  have pn := hF.pin
  obtain ⟨a,h,h1,h2,h3⟩ := hF.x
  obtain ⟨c,hc,hc'⟩ := aff (U := p.x1) (a := a+D.e*2^104) (h := h) (y := D.x₀+D.e) (t := D.h) (by rw [hF.x1]; push_cast; rw [h1]; ring)
    (by rwa [show ((a+D.e*2^104:ℤ):ℝ)/2^104-(D.x₀+D.e) = (a:ℝ)/2^104-D.x₀ by push_cast; field_simp; (try ring)]) h3
    (by have := (abs_le.mp (par hD).1); rw [abs_le]; constructor <;> linarith [this.1,this.2]) (by linarith [(par hD).2])
  have pb : (p.pin:ℝ)/2^104 ≤ 1.66 := by linarith [(abs_le.mp pn).2,show (1:ℝ)/2^104 ≤ 0.01 by norm_num]
  have pq : p.pin ≤ 2^130 := by
    have : (p.pin:ℝ)/2^104 ≤ 2^26 := pb.trans (by norm_num)
    rw [div_le_iff₀ (by positivity),← pow_add] at this; exact_mod_cast this
  refine (Pan.mc_is hc (by norm_num) pq).imp fun Y ⟨w,h4,h5⟩ => ⟨w,h4.mono (by norm_num),fun v hv => ?_⟩
  have k1 := h5 v hv; have k2 := hc' v hv
  have k3 := hD.range v hv
  have e : (D.F v).shift = D.s*(D.e+D.X v) := hD.shift _
  show |(D.F v).shift-w v| ≤ _
  rw [e0_eq] at k1
  generalize (p.pin:ℝ)/2^104 = q at *
  have q0 : 0 ≤ q+1/2^104 := by linarith [(abs_le.mp pn).1]
  have X : D.X v = D.x₀+D.h*v := rfl
  rw [e,show D.s*(D.e+D.X v)-w v = -((q-D.s)*(D.e+D.X v))+q*(D.x₀+D.e+D.h*v-c v)-(w v-c v*q) by rw [X]; ring]
  have k4 : |D.e+D.X v| ≤ 2.05 := by have := abs_le.mp k3; rw [abs_le]; constructor <;> linarith [this.1,this.2]
  have qa : |q| ≤ 1.66 := by rw [abs_le]; constructor <;> linarith [show (1:ℝ)/2^104 ≤ 0.01 by norm_num]
  have l1 : |-((q-D.s)*(D.e+D.X v))| ≤ 1/2^104*2.05 := by rw [abs_neg,abs_mul]; exact mul_le_mul pn k4 (abs_nonneg _) (by positivity)
  have l2 : |q*(D.x₀+D.e+D.h*v-c v)| ≤ 1.66*(2/2^104) := by rw [abs_mul]; exact mul_le_mul qa k2 (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add l1 l2)) k1).trans (by norm_num))

/-- the numbers of the common part, with what they are; `P` is what is left of the test -/
structure Data (D : Desc m) (g : Gd) (p : Pd) (shift : ℕ) (Ts : List ℕ) : Prop where
  goT : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.chebs z p.x k = k Ts
  goS : ∀ {β : Type} (z : β) (k : ℕ → β), Pan.mc z p.pin p.x1 k = k shift
  ts : TsOk D.X Ts
  sh : Near shift (fun v => (D.F v).shift) 30
  len : (combs Ts p.cuts).length = m+2
  ders : 1 ≤ (Pan.ders p.x Ts.tail one N0 []).getD 18 0
  gate : p.cd.length = p.cells.length ∧ ∀ i < p.cells.length, ∀ d0, ∀ As : List (List ℕ), Pan.gate p As = true →
    As.length = p.cells.length ∧ GateAt Ts shift (p.cells.getD i []) (p.cd.getD i d0) (As.getD i []) (i = 0 ∨ i+1 = p.cells.length)
theorem gate_eq (p : Pd) (As : List (List ℕ)) : Pan.gate p As = Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift =>
    Pan.fL false (combs Ts p.cuts) fun ps => Pan.gd (Pan.sameLen ps p.cuts) false
      (Pan.gd (Nat.ble 1 (nthL (Pan.ders p.x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) one N0 []) 18)) false (Pan.gateC Ts shift p.cells p.cd As true)) := by
  cases p; rfl
theorem tail_eq (Ts : List ℕ) : (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts : List ℕ) = Ts.tail := by cases Ts <;> rfl
theorem data (hD : D.Good) (hF : Fits D g p) {As : List (List ℕ)} (h : Pan.gate p As = true) : ∃ shift Ts, Data D g p shift Ts := by
  have h0 := h
  rw [gate_eq] at h
  obtain ⟨Ts,h1,h2,h⟩ := (chebs_is hD.range (ct_x hD hF)).hit h Bool.false_ne_true
  obtain ⟨shift,h3,h4,h⟩ := (shift_run hD hF).hit h Bool.false_ne_true
  rw [fL_eq] at h
  obtain ⟨h5,h⟩ := gdT h
  obtain ⟨h6,h⟩ := gdT h
  have h6 := Nat.le_of_ble_eq_true h6
  rw [nthL_eq,tail_eq] at h6
  refine ⟨shift,Ts,h1 _,h3 _,h2,h4,?_,h6,(gateC_ok Ts shift ⟨0,0,0⟩ _ _ _ _ h).1,fun i hi d0 As h => ?_⟩
  · rw [sameLen_eq h5,hF.cuts,List.length_ofFn]
  · rw [gate_eq,h1] at h
    beta_reduce at h
    rw [h3] at h
    beta_reduce at h
    rw [fL_eq] at h
    obtain ⟨-,k2,k3⟩ := gateC_ok Ts shift d0 _ _ _ _ (gdT (gdT h).2).2
    exact ⟨k2,(k3 i hi).imp fun h => h.imp And.right id⟩
end PanPlan.A
end
