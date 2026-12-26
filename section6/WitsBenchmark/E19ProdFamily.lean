/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19ProdGeo
public import WitsBenchmark.W19BaseFamily

@[expose] public section

/-! The side conditions of the final box test for the generic family of trial cells, at all times and
for all admissible speeds: distance of the offset from the cuts at the marks of `Covers`, site masses,
slopes at the cuts, row weights. -/
namespace W19
open Finset
set_option autoImplicit false
set_option Elab.async false
namespace Table
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff nodes_checked)
open Wits.Gaussian.V14.Outer (curve Polynomial trial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (state speed)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site ix location)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (Admissible)
open Bridge (PCell off meshY meshJ data)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
variable {n m : ℕ}

/-- `Covers` with the distances of the offset from the cuts at the same marks. -/
def CoversR (T : Table) (P : Panel) (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (d : ℕ) : Prop :=
  (∀ i, left (C i) a < right (C i) a) ∧ ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ),
      PanelOK P M (data C a r A U τ) ∧
      Rows P M (meshY (stepB P d) e P.H) (meshJ (stepB P d) e P.H) ∧
      Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2) ∧
      |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz ∧
      ∀ f : Fin m, Mem P.S M 56 (r-left (C f.succ) a) (T.restQ P f)
theorem CoversR.covers {T : Table} {P : Panel} {C : Fin (m+1) → PCell} {a r : ℝ}
    {A : Fin (m+1) → Fin n → ℝ} {d : ℕ} (h : T.CoversR P C a r A d) : T.Covers P C a r A d := by
  obtain ⟨h₁,e,h₂,h₃⟩ := h
  refine ⟨h₁,e,h₂,fun t ht s => ?_⟩
  obtain ⟨M,U,τ,k₁,k₂,k₃,k₄,-⟩ := h₃ t ht s
  exact ⟨M,U,τ,k₁,k₂,k₃,k₄⟩
/-- One admissible shift serves the sites and the cuts. -/
theorem CoversR.split {T : Table} {P : Panel} {C : Fin (m+1) → PCell} {a r : ℝ}
    {A : Fin (m+1) → Fin n → ℝ} {d : ℕ} (h : T.CoversR P C a r A d) :
    (∀ i, left (C i) a < right (C i) a) ∧ ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ),
        PanelOK P M (data C a r A U τ) ∧
        Rows P M (meshY (stepB P d) e P.H) (meshJ (stepB P d) e P.H) ∧
        Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2) ∧
        |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz) ∧
      ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ), PanelOK P M (data C a r A U τ) ∧
        Rows P M (meshY (stepB P d) e P.H) (meshJ (stepB P d) e P.H) ∧
        ∀ f : Fin m, Mem P.S M 56 (r-left (C f.succ) a) (T.restQ P f) := by
  obtain ⟨h₁,e,h₂,h₃⟩ := h
  refine ⟨h₁,e,h₂,fun t ht s => ?_,?_⟩
  · obtain ⟨M,U,τ,k₁,k₂,k₃,k₄,-⟩ := h₃ t ht s
    exact ⟨M,U,τ,k₁,k₂,k₃,k₄⟩
  · obtain ⟨M,U,τ,k₁,k₂,-,-,k₅⟩ := h₃ 0 ⟨le_rfl,zero_le_one⟩ (⟨0,by positivity⟩ : Fin ((m+1)*48))
    exact ⟨M,U,τ,k₁,k₂,k₅⟩

variable {T : Table} {P : Panel} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw : ℝ} {d : ℕ}

/-- Content of the head test that the side conditions use. -/
structure Ready (T : Table) (P : Panel) : Prop where
  fits : P.S.Fits
  head : HeadFacts T P
  nodes : Fam 48 T.nodes fun k N => NodeOK N (ruleU k) (ruleW k)
  ruler : ∃ R : Ruler (T.n+2) P.S.L, T.Axes P.S R
theorem ready (h₀ : T.testOK P d = true) : T.Ready P := by
  simp only [testOK,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h₀
  obtain ⟨⟨⟨⟨⟨⟨⟨c₁,c₂⟩,c₃⟩,c₄⟩,c₅⟩,c₆⟩,c₇⟩,c₈⟩ := h₀
  exact ⟨Shape.ok_fits c₁,headOK_ok c₃,nodesOK_ok c₇,Ruler.of (fun i => T.at_ i) c₂,⟨fun _ => rfl⟩⟩

section real
variable {S : Shape} {R : Ruler (T.n+2) S.L} {zs : ℝ}

/-- The distance of the offset from a displaced cut. -/
theorem rest_ok (hS : S.Fits) (hs : S.s = 56) (hR : T.Axes S R) (hT : T.Holds cuts cells sel mat)
    (hp : (T.pt v a x r zw zs).OK T) (hl : ∀ k, (T.cutOf k).length ≤ T.deg) (f : Fin m) :
    Mem S (marks R hp) 56 (left (fam cuts cells sel mat T.lexp x v f.succ) a) (T.placeS S (T.chebs S) f) ∧
    Mem S (marks R hp) 56 (r-left (fam cuts cells sel mat T.lexp x v f.succ) a) (T.restS S (T.chebs S) f) := by
  obtain ⟨hC,hlen⟩ := chebs_mem hS hs hR hp
  have h₁ := (curveQ_ok hS hC (T.cutOf (f+1)) ((hl _).trans hlen.ge)).add (vel_ok hR hp (f+1))
  have h₂ : curveR (T.pt v a x r zw zs).x (T.cutOf (f+1))+T.velR (T.pt v a x r zw zs) (f+1) =
      left (fam cuts cells sel mat T.lexp x v f.succ) a := leftR_eq hT f.succ
  rw [h₂] at h₁
  refine ⟨h₁,?_⟩
  obtain ⟨c,e,h₃,h₄,h₅⟩ := hp.off
  have h₆ : r = c*(T.pt v a x r zw zs).z T.n+e := h₃
  have h₇ := (axis_mem hR hp (show T.n < T.n+2 by omega) h₄).add (constQ_ok S (marks R hp) h₅)
  rw [←h₆] at h₇
  exact h₇.sub h₁
end real

/-- **Covering with the cuts.** Same proof as `family_ok`, with one more conclusion at the same marks. -/
theorem family_covers (h₀ : T.testOK P d = true) (hc : ∀ i < T.m+1, T.cellOK P i = true)
    (hT : T.Holds cuts cells sel mat) (hw : T.Window x r zw) (hv : T.Cap v)
    (ha : a ∈ Set.Icc (0:ℝ) 1) {A : Fin (m+1) → Fin n → ℝ} (hA : ∀ i c, A i c = (mat i c:ℝ)/2^T.lexp) :
    T.CoversR P (fam cuts cells sel mat T.lexp x v) a r A d := by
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
    exact ⟨h₃.1,h₃.2,fun f => (rest_ok hS H.s56 hR hT hp H.cuts f).2⟩
end Table
end W19
