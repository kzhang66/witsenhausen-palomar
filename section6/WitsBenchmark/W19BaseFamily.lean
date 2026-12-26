/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19BaseShift

@[expose] public section

/-! Cell base data for a generic family of trial cells: the kernel tests of a table and of a stored
panel give everything the evaluator needs, for all times and all admissible speeds. -/
namespace W19
open Finset
set_option autoImplicit false
set_option Elab.async false

/-! ### Shape -/
def onesF (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => 1+2^K*onesF K L
theorem onesF_eq (K L : ℕ) : onesF K L = ones K L := by
  unfold ones
  induction L with
  | zero => simp [onesF,encN]
  | succ L ih => rw [onesF,encN_succ,ih]
def Shape.ok (S : Shape) : Bool :=
  Nat.beq S.F.one (onesF (S.F.k+1) S.L) && Nat.beq S.F.off (S.F.one*2^S.F.k) && Nat.beq S.F.low (2^S.F.k-1) &&
  Nat.beq S.F.top (2^(S.F.k+1)-1) && Nat.beq S.lim (2^S.F.k) && Nat.beq S.pad (2*S.L+2) &&
  Nat.beq S.unit (2^S.s) && Nat.ble S.s S.F.k && Nat.ble 112 S.F.k
theorem Shape.ok_fits {S : Shape} (h : S.ok = true) : S.Fits := by
  simp only [Shape.ok,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,onesF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := h
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈,h₉⟩

namespace Table
open Wits.Gaussian.V13.Flow (left right)
open Wits.Gaussian.V13.FixedPath (ruleNode nodes_checked)
open Wits.Gaussian.V14.Outer (curve Polynomial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (state speed)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site ix location)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (Admissible)
open Bridge (PCell off meshY meshJ)
variable {n m : ℕ}

/-- All tests except those of the cells. -/
def testOK (T : Table) (P : Panel) (d : ℕ) : Bool :=
  P.S.ok && rulerCheck (T.n+2) P.S.L (fun i => T.at_ i) && T.headOK P && T.shiftOK d &&
    spacedOK P.steps && Nat.beq P.steps.length d && nodesOK T.nodes && Nat.blt 0 P.H
/-- Radii at scale `2^56` that cover the speeds `cap/1000`. -/
def capOK (T : Table) (cap : Fin n → ℕ) : Bool :=
  decide (∀ j : Fin n, 0 < T.radOf j ∧ cap j*2^56+1000*T.skew ≤ 1000*T.radOf j)
theorem cap_ok {T : Table} {cap : Fin n → ℕ} (h : T.capOK cap = true) {v : Fin n → ℝ}
    (hv : ∀ i, |v i| ≤ (cap i:ℝ)/1000) : T.Cap v := by
  intro j
  have h₁ := of_decide_eq_true h j
  refine ⟨h₁.1,?_⟩
  have h₂ : (cap j:ℝ)*2^56+1000*T.skew ≤ 1000*(T.radOf j:ℝ) := by exact_mod_cast h₁.2
  have h₃ := mul_le_mul_of_nonneg_right (hv j) (by positivity : (0:ℝ) ≤ 2^56)
  linarith
/-- `a` is `p/q` at scale `2^56`. -/
def nearQ (p q a : ℤ) : Bool := decide (0 < q) && decide (|p*2^56-a*q| ≤ q)
theorem nearQ_ok {p q a : ℤ} (h : nearQ p q a = true) : |(p:ℝ)/q*2^56-a| ≤ 1 := by
  simp only [nearQ,Bool.and_eq_true,decide_eq_true_eq] at h
  have hq : (0:ℝ) < q := by exact_mod_cast h.1
  have h₁ : |((p*2^56-a*q:ℤ):ℝ)| ≤ (q:ℝ) := by exact_mod_cast h.2
  push_cast at h₁
  have h₂ : (p:ℝ)/q*2^56-a = ((p:ℝ)*2^56-a*q)/q := by
    field_simp
  rw [h₂,abs_div,abs_of_pos hq,div_le_one hq]
  norm_num at h₁ ⊢
  exact h₁
/-- `r = w*z+μ`, `x = α*z+β` with `w = w₁/w₂` and so on. -/
def windowOK (T : Table) (w₁ w₂ μ₁ μ₂ α₁ α₂ β₁ β₂ : ℤ) : Bool :=
  nearQ w₁ w₂ T.wide && nearQ μ₁ μ₂ T.mid && nearQ α₁ α₂ T.aw && nearQ β₁ β₂ T.am
theorem window_ok {T : Table} {w₁ w₂ μ₁ μ₂ α₁ α₂ β₁ β₂ : ℤ}
    (h : T.windowOK w₁ w₂ μ₁ μ₂ α₁ α₂ β₁ β₂ = true) {x r z : ℝ} (hz : |z| ≤ 1)
    (hr : r = (w₁:ℝ)/w₂*z+(μ₁:ℝ)/μ₂) (hx : x = (α₁:ℝ)/α₂*z+(β₁:ℝ)/β₂) : T.Window x r z := by
  simp only [windowOK,Bool.and_eq_true] at h
  exact ⟨hz,⟨_,_,hx,nearQ_ok h.1.2,nearQ_ok h.2⟩,⟨_,_,hr,nearQ_ok h.1.1.1,nearQ_ok h.1.1.2⟩⟩

/-- Pack of the signal of the observed site `s`, relative to the centre of its cell. -/
def siteQ (T : Table) (P : Panel) (i k : ℕ) : Q :=
  T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U (T.nodes.getD k ⟨0,0,0,0⟩)

/-- **Base data of cells `C`** at time `a`, with offset `r` and lift entries `A`: there is an admissible
shift `e` such that at every observed site `s` (at any time `t`) the stored panel encloses, at one marked
point `M` of the axis cube, the cell data (`PanelOK`), the shifted mesh with its Jacobian (`Rows`) and the
site itself. `U`, `τ` are the centres and reference logarithms of the cells; mass, mean and speeds of the
data do not use them. -/
def Covers (T : Table) (P : Panel) (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (d : ℕ) : Prop :=
  (∀ i, left (C i) a < right (C i) a) ∧ ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ),
      PanelOK P M (Bridge.data C a r A U τ) ∧
      Rows P M (meshY (stepB P d) e P.H) (meshJ (stepB P d) e P.H) ∧
      Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2) ∧
      |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz

variable {T : Table} {P : Panel} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw : ℝ} {d : ℕ}

/-- The kernel tests give the base data of the generic family `fam`. -/
theorem family_ok (h₀ : T.testOK P d = true) (hc : ∀ i < T.m+1, T.cellOK P i = true)
    (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    (ha : a ∈ Set.Icc (0:ℝ) 1) {A : Fin (m+1) → Fin n → ℝ} (hA : ∀ i c, A i c = (mat i c:ℝ)/2^T.lexp) :
    T.Covers P (fam cuts cells sel mat T.lexp x v) a r A d := by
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
    refine Bridge.rows_mesh _ c₆ (fun _ => rfl) hS c₈ ?_ fun j => ?_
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
      ring
    dsimp only at h₃
    rw [←hNdef,h₄,signalR_eq hT _ _ _ (h₂ i hiT).ne,ruleU_eq] at h₃
    have h₅ : off C a r U i (location C t s) = Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.RealCell (C i) r a
        (posR (curve (cuts i.castSucc) x) (curve (cuts i.succ) x) δ (ruleNode k))-U i := by
      unfold off
      rw [Bridge.location_pos]
      rfl
    have h₆ : T.siteQ P i k = T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U N := by
      unfold siteQ
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hkl]
      rfl
    rw [h₅,h₆]
    exact h₃
end Table
end W19
