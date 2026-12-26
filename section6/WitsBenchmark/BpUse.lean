/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpLink

@[expose] public section

/-! A successful check gives the rows of the project. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit gridDensity singleDensity mesh135 grid135 rowPart retained135 pinned nodes_checked shortRow val430 row430 arcColumns atIndex initial)
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
open Wits.Gaussian.V13.FixedPath.WideSample in
theorem Hn_fit (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (y : ℝ) : Hn uF' (XR θ zr) (UR θ zr) (lR θ) kR y = gridFit θ y+64 := by
  have nx (i : Fin 13) (j : Fin 48) : XR θ zr i j = nodePoint θ i j := by rw [XR,dif_pos i.2,Z.node];rfl
  have nu (i : Fin 13) (j : Fin 48) : UR θ zr i j = nodeSignal θ i j := by
    rw [UR,dif_pos i.2,Z.node,nodeSignal,nodePoint,wide_from_cell ht]
  have nw (i : Fin 13) (j : Fin 48) : wR uF' (XR θ zr i j) (lR θ i) (kR j) = nodeWeight θ i j := by
    rw [nx,lR,dif_pos i.2,kR,dif_pos j.2,wR,nodeWeight,Wits.Gaussian.V13.FixedPath.sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
    ring
  have w (i : Fin 13) (j : Fin 48) : Wy uF' (XR θ zr) (UR θ zr) (lR θ) kR y i j = singleDensity θ y i j := by
    rw [Wy,nw,nu]
    rfl
  have hD : Dn uF' (XR θ zr) (UR θ zr) (lR θ) kR y = gridDensity θ y := by
    rw [Dn,gridDensity,←Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 48, Wy uF' (XR θ zr) (UR θ zr) (lR θ) kR y i j) 13]
    refine sum_congr rfl fun i _ => ?_
    rw [←Fin.sum_univ_eq_sum_range (fun j => Wy uF' (XR θ zr) (UR θ zr) (lR θ) kR y i j) 48]
    exact sum_congr rfl fun j _ => w i j
  have hN : Nn uF' (XR θ zr) (UR θ zr) (lR θ) kR y = ∑ i, ∑ j, singleDensity θ y i j*nodeSignal θ i j+64*gridDensity θ y := by
    rw [Nn,gridDensity,mul_sum,←sum_add_distrib,←Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 48, Wy uF' (XR θ zr) (UR θ zr) (lR θ) kR y i j*(UR θ zr i j+64)) 13]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,←sum_add_distrib,←Fin.sum_univ_eq_sum_range (fun j => Wy uF' (XR θ zr) (UR θ zr) (lR θ) kR y i j*(UR θ zr i j+64)) 48]
    refine sum_congr rfl fun j _ => ?_
    rw [w,nu]
    ring
  have hp := wide_grid_pos ht y
  rw [Hn,hD,hN,gridFit,add_div,mul_div_cancel_right₀ _ hp.ne']
theorem lattice_sum (F : ℝ → ℝ) : ∑ k ∈ retained135, F (grid135 k) = ∑ n ∈ Ico (540:ℕ) 16741, F ((n:ℝ)/135-64) := by
  refine sum_nbij' (fun k : ℤ => (k+8640).toNat) (fun n : ℕ => (n:ℤ)-8640) (fun k hk => ?_) (fun n hn => ?_) (fun k hk => ?_) (fun n hn => ?_) fun k hk => ?_
  · have := mem_Icc.mp hk
    refine mem_Ico.mpr ?_
    (try dsimp only)
    omega
  · have := mem_Ico.mp hn
    refine mem_Icc.mpr ?_
    (try dsimp only)
    omega
  · have := mem_Icc.mp hk
    (try dsimp only)
    omega
  · have := mem_Ico.mp hn
    (try dsimp only)
    omega
  · have := mem_Icc.mp hk
    have e : (((k+8640).toNat:ℕ):ℝ) = (k:ℝ)+8640 := by
      have h : (((k+8640).toNat:ℕ):ℤ) = k+8640 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (fun z : ℤ => (z:ℝ)) h
    (try dsimp only)
    rw [e,grid135]
    congr 1
    ring
theorem RG_mesh (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (i : Fin 13) (r : ℕ) :
    RG uF' (XR θ zr) (UR θ zr) (lR θ) kR i r = mesh135 true θ 0 (cellSeries θ i (zr r))-0.04*pointW (phaseCut θ) i (zr r) := by
  rw [RG,mesh135,XR,UR,dif_pos i.2,dif_pos i.2,lattice_sum (rowPart true (gridFit θ) (cellSeries θ i (zr r)))]
  have e : ∑ n ∈ Ico 540 16741, Fn uF' (XR θ zr) (UR θ zr) (lR θ) kR true (cellSeries θ i (zr r)) n = 2*∑ n ∈ Ico (540:ℕ) 16741, rowPart true (gridFit θ) (cellSeries θ i (zr r)) ((n:ℝ)/135-64) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Fn,Hn_fit ht Z,tv,if_pos rfl,f1,rowPart,if_pos rfl,Wits.Gaussian.V13.FixedPath.forceFactor,Wits.Gaussian.V13.Flow.gauss,G]
    ring
  rw [e,if_pos rfl]
  ring
theorem RJ_mesh (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (i : Fin 13) (r : ℕ) :
    RJ uF' (XR θ zr) (UR θ zr) (lR θ) kR i r = mesh135 false θ (pointW (phaseCut θ) i (zr r)) (cellSeries θ i (zr r)) := by
  rw [RJ,mesh135,XR,UR,dif_pos i.2,dif_pos i.2,lattice_sum (rowPart false (gridFit θ) (cellSeries θ i (zr r)))]
  have e : ∑ n ∈ Ico 540 16741, Fn uF' (XR θ zr) (UR θ zr) (lR θ) kR false (cellSeries θ i (zr r)) n = ∑ n ∈ Ico (540:ℕ) 16741, rowPart false (gridFit θ) (cellSeries θ i (zr r)) ((n:ℝ)/135-64) := by
    refine sum_congr rfl fun n _ => ?_
    rw [Fn,Hn_fit ht Z,tv,if_neg (by decide),rowPart,if_neg (by decide),Wits.Gaussian.V13.FixedPath.lossFactor,Wits.Gaussian.V13.Flow.gauss,G]
    ring
  rw [e,if_neg (by decide)]
  ring
/-- shape of the results: every slope entry positive, two cost entries per cell -/
def Shape (n : ℕ) (gs es : List (List ℕ)) : Prop := ∀ i < 13, (gs.getD i []).length = n ∧ (∀ g ∈ gs.getD i [], 1 ≤ g ∧ g ≤ 2^97) ∧ (es.getD i []).length = 2 ∧ ∀ e ∈ es.getD i [], e ≤ 2^96
instance (n : ℕ) (gs es : List (List ℕ)) : Decidable (Shape n gs es) := by unfold Shape;infer_instance
def KShape (ks : List ℕ) : Prop := KOk ks ∧ 2200 ≤ klF ks 0 ∧ klF ks 12 ≤ 15100
instance (ks : List ℕ) : Decidable (KShape ks) := by unfold KShape;infer_instance
/-- proved rows of a phase -/
structure Rows (θ : ℝ) (zr : ℕ → ℝ) (n : ℕ) (gs es : List (List ℕ)) : Prop where
  slope : ∀ i : Fin 13, ∀ r < n, |((gs.getD i []).getD r 0:ℝ)/2^96-1-(val430 (row430 true θ 0 (cellSeries θ i (zr r)))-0.04*pointW (phaseCut θ) i (zr r))| ≤ 1.4e-24
  cost : ∀ i : Fin 13, ∀ j < 2, |zr (48+j)| ≤ 1 → |((es.getD i []).getD j 0:ℝ)/2^96-val430 (row430 false θ (pointW (phaseCut θ) i (zr (48+j))) (cellSeries θ i (zr (48+j))))| ≤ 1e-24
open Wits.Gaussian.V13.FixedPath.WideSample in
theorem rows_of (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (C : COk θ Cs cs) (K : KShape ks) (S : Shape Zs.length gs es) (h50 : 50 ≤ Zs.length)
    (h : check table Zs qs Cs cs ks gs es = true) : Rows θ zr Zs.length gs es := by
  have I := inp_of ht Z C
  have O : Ok Zs qs Cs cs ks gs es uF' (XR θ zr) (UR θ zr) (lR θ) kR := ⟨I,K.1,K.2,h,fun i hi => (S i hi).1⟩
  have hu (i : Fin 13) (r : ℕ) (hr : r < Zs.length) : |cellSeries θ i (zr r)| ≤ 45 := (Wits.Gaussian.V14.Outer.Debit.Common.Shell.extended_node_near ht i (Z.hz r hr)).1
  have obs := full_phase_grid_exact ht
  constructor
  · intro i r hr
    have h1 := O.slope i.2 hr ((S i i.2).2.1 _ (mem_getD _ _ _ (by rw [(S i i.2).1];exact hr))).1
    rw [RG_mesh ht Z] at h1
    have h2 := abs_le.mp (obs true 0 _ (by norm_num) (hu i r hr))
    have h3 := abs_le.mp (full_row430 ht true (x:=0) (by norm_num) (hu i r hr))
    have h1 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  · intro i j hj hz
    have hr : 48+j < Zs.length := by omega
    have hx : |pointW (phaseCut θ) i (zr (48+j))| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i hz)).le
    have h1 := O.cost i.2 (by rw [(S i i.2).2.2.1];exact hj) (by rw [XR,dif_pos i.2];exact hx)
    rw [RJ_mesh ht Z] at h1
    have h2 := abs_le.mp (obs false _ _ hx (hu i _ hr))
    have h3 := abs_le.mp (full_row430 ht false hx (hu i _ hr))
    have h1 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
end Bp
