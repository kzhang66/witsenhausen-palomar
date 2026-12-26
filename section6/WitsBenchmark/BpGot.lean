/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpUse

@[expose] public section

/-! Node rows, cut rows and the numeric force of a phase. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit mesh135 rowPart pinned nodes_checked shortRow val430 row430 sf430 arcColumns atIndex initial g430 jump430 force430 weight430 source430 nodeEll cutSpeed seam realSignal eps430 d430 eps430_tiny eps430_pos d430_pos phase_width sourcePdf)
open Wits.Gaussian.V13.FixedPath.WideSample
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
theorem mesh_x (θ x u : ℝ) : mesh135 true θ x u = mesh135 true θ 0 u-0.04*x := by
  rw [mesh135,mesh135,if_pos rfl,if_pos rfl]
  ring
def γ (gs : List (List ℕ)) (i j : ℕ) : ℝ := ((gs.getD i []).getD j 0:ℝ)/2^96-1
/-- all results of a phase which later arguments use; the weights are the integers of the evaluator -/
structure Got (θ : ℝ) (qs : List ℕ) (Zs : List (List ℕ)) (cs : List ℕ) (zr : ℕ → ℝ) (gs es : List (List ℕ)) : Prop where
  ht : |θ-pinned| ≤ 0.004
  node : ∀ (i : Fin 13) (j : Fin 48), |γ gs i j-val430 (g430 θ i j)| ≤ 1.4e-24
  strip : ∀ i : Fin 13, ∀ r < Zs.length, |γ gs i r-(val430 (row430 true θ 0 (cellSeries θ i (zr r)))-0.04*pointW (phaseCut θ) i (zr r))| ≤ 1.4e-24
  right : ∀ i : Fin 13, |((es.getD i []).getD 1 0:ℝ)/2^96-val430 (row430 false θ (phaseCut θ i.succ) (realSignal θ i (phaseCut θ i.succ)))| ≤ 1e-24
  left : ∀ i : Fin 13, |((es.getD i []).getD 0 0:ℝ)/2^96-val430 (row430 false θ (phaseCut θ i.castSucc) (realSignal θ i (phaseCut θ i.castSucc)))| ≤ 1e-24
  wt : ∀ (i : Fin 13) (j : Fin 48), |(wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-val430 (weight430 θ i j)| ≤ 1e-60
  src : ∀ i : Fin 14, |(wei (cs.getD i 0) one one:ℝ)/2^224-val430 (source430 (phaseCut θ i))| ≤ 1e-60
  small : ∀ i : Fin 13, (∀ j : Fin 48, |γ gs i j| ≤ 1) ∧ ∀ j, ((es.getD i []).getD j 0:ℝ)/2^96 ≤ 1
theorem got_of (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (z48 : zr 48 = -1) (z49 : zr 49 = 1) (C : COk θ Cs cs) (K : KShape ks) (S : Shape Zs.length gs es) (h50 : 50 ≤ Zs.length)
    (h : check table Zs qs Cs cs ks gs es = true) : Got θ qs Zs cs zr gs es := by
  have R := rows_of ht Z C K S h50 h
  have I := inp_of ht Z C
  have hS : (0:ℝ) < 2^224 := by positivity
  have ends := Wits.Gaussian.V13.FixedPath.phase_endpoints θ
  have ep := eps430_tiny
  refine ⟨ht,fun i j => ?_,R.slope,fun i => ?_,fun i => ?_,fun i j => ?_,fun i => ?_,fun i => ⟨fun j => ?_,fun j => ?_⟩⟩
  · have hx : |nodePoint θ i j| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
    have hj : (j:ℕ) < Zs.length := j.2.trans_le Z.h48
    have O : Ok Zs qs Cs cs ks gs es uF' (XR θ zr) (UR θ zr) (lR θ) kR := ⟨I,K.1,K.2,h,fun i hi => (S i hi).1⟩
    have h1 := O.slope i.2 hj ((S i i.2).2.1 _ (mem_getD _ _ _ (by rw [(S i i.2).1];exact hj))).1
    rw [RG_mesh ht Z,Z.node,show pointW (phaseCut θ) i (ruleNode j) = nodePoint θ i j from rfl,←mesh_x] at h1
    have eu : cellSeries θ i (ruleNode j) = nodeSignal θ i j := by rw [nodeSignal,nodePoint,wide_from_cell ht]
    rw [eu] at h1
    have hu : |nodeSignal θ i j| ≤ 45 := (wide_grid_amplitude ht i j).le
    have h2 := abs_le.mp (full_phase_grid_exact ht true _ _ hx hu)
    have h3 := abs_le.mp (full_row430 ht true hx hu)
    have h1 := abs_le.mp h1
    rw [γ,g430,abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  · have := R.cost i 1 (by norm_num) (by rw [z49];norm_num)
    rw [z49,←wide_from_cell ht,(ends i).1] at this
    exact this
  · have := R.cost i 0 (by norm_num) (by rw [z48];norm_num)
    rw [z48,←wide_from_cell ht,(ends i).2] at this
    exact this
  · have h1 := (mkPF I K.1 (Ok.lat ⟨I,K.1,K.2,h,fun i hi => (S i hi).1⟩)).hw i i.2 j j.2
    have h2 := wei_err I.hc (I.hX i i.2 j j.2) (I.hl i i.2).1 (I.hl i i.2).2 (I.hk j j.2).1 (I.hk j j.2).2 (I.ix i i.2 j (j.2.trans_le Z.h48)) (I.iL i i.2) (I.iq j j.2)
    have e : wR uF' (XR θ zr i j) (lR θ i) (kR j) = nodeWeight θ i j := by
      rw [XR,dif_pos i.2,Z.node,lR,dif_pos i.2,kR,dif_pos j.2,wR,nodeWeight,sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
      change ruleCoeff j/2*phaseLength θ i*(uF'/5)*Real.exp (-(nodePoint θ i j^2/50)) = _
      ring
    rw [e] at h2
    have h3 := wide_node_weight_error ht i j
    have h4 : |(wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-nodeWeight θ i j| ≤ 5000/2^224 := by
      rw [show (wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-nodeWeight θ i j = (wei (xF Zs cs i j) (LF cs i) (qF qs j)-nodeWeight θ i j*2^224)/2^224 by field_simp;(try ring),abs_div,abs_of_pos hS]
      exact div_le_div_of_nonneg_right h2 hS.le
    have h5 : (5000:ℝ)/2^224 ≤ 5e-61 := by norm_num
    have h6 : 10261*eps430 ≤ 5e-61 := by linarith
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (nodeWeight θ i j) _).trans ?_
    linarith
  · have hc : |phaseCut θ i| ≤ 50 := by
      have h := wide_phase_switch_motion ht i
      rw [Wits.Gaussian.V13.FixedPath.switch_zero] at h
      linarith [(abs_sub_abs_le_abs_sub (phaseCut θ i) (Wits.Gaussian.V13.FixedPath.cutRef i)).trans h,Wits.Gaussian.V13.FixedPath.cut_radius i]
    have h1 : |(one:ℝ)-1*2^224| ≤ 2 := by rw [one_real,one_mul,sub_self,abs_zero];norm_num
    have h2 := wei_err (l:=1) (k:=1) I.hc hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((C.hc i).trans (by norm_num)) (h1.trans (by norm_num)) h1
    have e : wR uF' (phaseCut θ i) 1 1 = sourcePdf (phaseCut θ i) := by
      rw [wR,sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
      ring
    rw [e] at h2
    have h3 := Wits.Gaussian.V13.FixedPath.phase_source hc
    have h4 : |(wei (cs.getD i 0) one one:ℝ)/2^224-sourcePdf (phaseCut θ i)| ≤ 5000/2^224 := by
      rw [show (wei (cs.getD i 0) one one:ℝ)/2^224-sourcePdf (phaseCut θ i) = (wei (cs.getD i 0) one one-sourcePdf (phaseCut θ i)*2^224)/2^224 by field_simp;(try ring),abs_div,abs_of_pos hS]
      exact div_le_div_of_nonneg_right h2 hS.le
    have h5 : (5000:ℝ)/2^224 ≤ 5e-61 := by norm_num
    have h6 : 1026*eps430 ≤ 5e-61 := by linarith
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (sourcePdf (phaseCut θ i)) _).trans ?_
    linarith
  · have hj : (j:ℕ) < Zs.length := j.2.trans_le Z.h48
    have h1 := (S i i.2).2.1 _ (mem_getD _ j 0 (by rw [(S i i.2).1];exact hj))
    have h2 : ((gs.getD i []).getD j 0:ℝ) ≤ 2^97 := by rw [←castQ];exact_mod_cast h1.2
    have h3 : ((gs.getD i []).getD j 0:ℝ)/2^96 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (h2.trans (by norm_num))
    have h4 : (0:ℝ) ≤ ((gs.getD i []).getD j 0:ℝ)/2^96 := by positivity
    rw [γ,abs_le]
    constructor <;> linarith
  · rw [div_le_one (by positivity),←castQ]
    rcases lt_or_ge j (es.getD i []).length with hj|hj
    · exact_mod_cast (S i i.2).2.2.2 _ (mem_getD _ j 0 hj)
    · rw [List.getD_eq_default _ _ hj]
      exact_mod_cast Nat.zero_le _
end Bp
