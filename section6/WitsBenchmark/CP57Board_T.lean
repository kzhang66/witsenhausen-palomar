/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP57Round_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_ax7 (n : Fin 11) : ℤ := 13*cosDigit 10 n.val
def nominal_den7 : ℤ := 200*cosScale
def nominal_scale7 : ℤ := nominal_den7^4*arcScale
theorem nominal_den7_pos : 0 < nominal_den7 := by decide +kernel
theorem nominal_scale7_pos : 0 < nominal_scale7 := by decide +kernel

theorem nominal_index7 (n : Fin 11) : phaseVar (roundedPhase n) = (nominal_ax7 n:ℝ)/nominal_den7 := by
  rw [phaseVar,roundedPhase,show phase = pinned from rfl,add_sub_cancel_left,
    cosDigit_real _ _ (by decide),nominal_ax7,nominal_den7]
  push_cast
  ring

theorem nominal_within7 (n : Fin 11) : |roundedPhase n-pinned| ≤ 0.004 := rounded_phase n

def nominal_blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * nominal_den7^(4-k)).sum
def nominal_value7 (n : Fin 11) (i : Fin 157) := nominal_blend i (ct (nominal_ax7 n) nominal_den7)

theorem nominal_blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    nominal_blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * nominal_den7^(4-k) :=
  range_sum _ _

theorem nominal_value_cast (n : Fin 11) (i : Fin 157) :
    arcSeries (arcColumns i) (phaseVar (roundedPhase n)) = (nominal_value7 n i:ℝ)/nominal_scale7 := by
  rw [arcSeries,take5 i,nominal_value7,nominal_blend_eq,nominal_index7,nominal_scale7]
  push_cast
  have hs : 0 < (nominal_den7:ℝ) := by exact_mod_cast nominal_den7_pos
  rw [div_mul_eq_div_div,eq_div_iff (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    div_mul_cancel₀ _ (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    eq_div_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [ct_eq _ _ nominal_den7_pos]
  rw [show (nominal_den7:ℝ)^4 = (nominal_den7:ℝ)^k*nominal_den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring


def nominal_cellD (d : ℤ) := d^10*nominal_scale7
def nominal_signal7 (n : Fin 11) (i : Fin 13) (x d : ℤ) :=
  sum11 i (nominal_value7 n) (ct x d) d

theorem nominal_double_cast (i : Fin 13) {w : Fin 157 → ℤ} {v : ℕ → ℤ}
    {g h : ℕ → ℂ} {d : ℤ} (hd : 0 < d)
    (hw : ∀ b, phaseOp (atIndex (arcColumns b)) g = (w b:ℂ)/nominal_scale7)
    (hv : ∀ k, (v k:ℂ) = h k * (d:ℂ)^k) :
    doubleOp i g h = (sum11 i w v d:ℂ)/nominal_cellD d := by
  have hs : (nominal_scale7:ℂ) ≠ 0 := by exact_mod_cast nominal_scale7_pos.ne'
  have ha : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [doubleOp,sum11,List.sum_ofFn,nominal_cellD]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,indexU,coeffRow,hw,hv]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ha) hs),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (d:ℂ)^10 = (d:ℂ)^k.val*d^(10-k.val) by
    rw [← pow_add,show k.val+(10-k.val) = 10 by omega]]
  field_simp

theorem nominal_phase_value7 (n : Fin 11) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (roundedPhase n)) = (nominal_value7 n b:ℂ)/nominal_scale7 := by
  rw [V13.FixedPath.original_extension,nominal_value_cast]
  push_cast
  rfl


theorem nominal_series_cast (n : Fin 11) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (roundedPhase n) i (x/(d:ℝ)) = (nominal_signal7 n i x d:ℝ)/nominal_cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,nominal_double_cast i hd (nominal_phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl


def nominal_end7 (n : Fin 11) (b : Fin 14) := nominal_value7 n (V13.FixedPath.initial b)

def nominal_span7 (n : Fin 11) (i : Fin 13) := nominal_end7 n i.succ - nominal_end7 n i.castSucc

theorem nominal_end_eq (n : Fin 11) (b : Fin 14) :
    phaseCut (roundedPhase n) b = (nominal_end7 n b:ℝ)/nominal_scale7 := nominal_value_cast n _


theorem nominal_span_eq (n : Fin 11) (i : Fin 13) :
    phaseLength (roundedPhase n) i = (nominal_span7 n i:ℝ)/nominal_scale7 := by
  rw [phaseLength,nominal_end_eq,nominal_end_eq,← sub_div,nominal_span7,Int.cast_sub]


theorem nominal_point_eq (n : Fin 11) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (roundedPhase n)) i (x/(d:ℝ)) =
    (coord7 i (nominal_end7 n) x d:ℝ)/(2*nominal_scale7*d) := by
  have hs : (0:ℝ) < nominal_scale7 := by exact_mod_cast nominal_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,nominal_end_eq,coord7]
  push_cast
  field_simp


def nominal_nodeD7 : ℤ := 2*nominal_scale7*meshScale
def nominal_nodeX7 (n : Fin 11) (i : Fin 13) (j : Fin 48) :=
  coord7 i (nominal_end7 n) (rootW j) meshScale
def nominal_source7 (n : Fin 11) (i : Fin 13) (j : Fin 48) :=
  rawSource (nominal_nodeX7 n i j) nominal_nodeD7
def nominal_mass7 (n : Fin 11) (i : Fin 13) (j : Fin 48) :=
  nominal_source7 n i j * nominal_span7 n i * weightW j / nominal_nodeD7

def nominal_nodeS7 (n : Fin 11) (i : Fin 13) (j : Fin 48) :=
  nominal_signal7 n i (rootW j) meshScale * (d430:ℤ) / nominal_cellD meshScale
def nominal_nodeA7 (n : Fin 11) (i : Fin 13) (j : Fin 48) :=
  nominal_nodeX7 n i j * (d430:ℤ) / nominal_nodeD7

theorem nominal_nodeD_pos : 0 < nominal_nodeD7 := by decide +kernel
theorem nominal_site7_eq (n : Fin 11) (i : Fin 13) (j : Fin 48) :
    nodePoint (roundedPhase n) i j = (nominal_nodeX7 n i j:ℝ)/nominal_nodeD7 := by
  rw [nodePoint,ruleNode,nominal_point_eq _ _ _ _ mesh_pos,nominal_nodeX7,nominal_nodeD7]
  push_cast
  rfl

theorem nominal_nodeA_eq (n : Fin 11) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (roundedPhase n) i j) = nominal_nodeA7 n i j := by
  rw [nominal_site7_eq,V14.Phase.scaled _ _ nominal_nodeD_pos,nominal_nodeA7]

theorem nominal_nodeS_eq (n : Fin 11) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (roundedPhase n) i j) = nominal_nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (nominal_within7 n),ruleNode,
    nominal_series_cast _ _ _ _ mesh_pos,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD meshScale),nominal_nodeS7]


theorem nominal_mass7_eq (n : Fin 11) (i : Fin 13) (j : Fin 48) :
    weight430 (roundedPhase n) i j = nominal_mass7 n i j := by
  rw [weight430,nominal_mass7,nominal_source7,nominal_site7_eq,raw_source _ _ nominal_nodeD_pos,
    ← Reference.Rule.floor_divided nominal_nodeD_pos]
  congr 1
  have ha : 0 < (nominal_scale7:ℝ) := by exact_mod_cast nominal_scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [nominal_span_eq,ruleCoeff,show (nominal_nodeD7:ℝ) = 2*(nominal_scale7:ℝ)*meshScale by simp [nominal_nodeD7]]
  push_cast
  ring_nf

def nominal_entry7 (n : Fin 11) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (nominal_nodeS7 n i j) k * nominal_mass7 n i j

def nominal_density7 (n : Fin 11) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (nominal_entry7 n k i)).sum).sum

def nominal_moment7 (n : Fin 11) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => nominal_entry7 n k i j * nominal_nodeS7 n i j).sum).sum

def nominal_fit7 (n : Fin 11) (k : ℤ) := nominal_moment7 n k / nominal_density7 n k

theorem nominal_entry7_eq (n : Fin 11) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (roundedPhase n) k i j = nominal_entry7 n k i j := by
  rw [entry430,nominal_entry7,nominal_nodeS_eq,nominal_mass7_eq,mesh7_eq]

theorem nominal_density7_eq (n : Fin 11) (k : ℤ) : mass430 (roundedPhase n) k = nominal_density7 n k := by
  simp only [mass430,nominal_density7,List.sum_ofFn,nominal_entry7_eq]

theorem nominal_moment7_eq (n : Fin 11) (k : ℤ) : mean430 (roundedPhase n) k = nominal_moment7 n k := by
  simp only [mean430,nominal_moment7,List.sum_ofFn,nominal_entry7_eq,nominal_nodeS_eq]

theorem nominal_fit7_eq (n : Fin 11) : fit430 (roundedPhase n) = nominal_fit7 n := by
  funext k
  rw [fit430,nominal_fit7,nominal_density7_eq,nominal_moment7_eq]

def nominal_g7 (n : Fin 11) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (nominal_nodeA7 n i j) (nominal_nodeS7 n i j)


def nominal_edgeU7 (n : Fin 11) (i : Fin 13) (v : ℤ) :=
  nominal_signal7 n i v 1 * (d430:ℤ) / nominal_cellD 1


theorem nominal_edgeU_eq (n : Fin 11) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (roundedPhase n) i (pointW (phaseCut (roundedPhase n)) i v)) = nominal_edgeU7 n i v := by
  have h := nominal_series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (nominal_within7 n),h,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD 1),nominal_edgeU7]


theorem nominal_g7_eq (n : Fin 11) (i : Fin 13) (j : Fin 48) :
    g430 (roundedPhase n) i j = nominal_g7 n (nominal_fit7 n) i j := by
  rw [g430,nominal_g7,row7_eq,nominal_fit7_eq,nominal_nodeA_eq,nominal_nodeS_eq]


end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_edge (n : Fin 11) (h : ℤ → ℤ) (k : Fin 11) :=
  let v := nominal_end7 n (free k)*(d430:ℤ)/nominal_scale7
  row7 false h v (nominal_edgeU7 n (leftCell k) 1) -
  row7 false h v (nominal_edgeU7 n (rightCell k) (-1))

def nominal_energy (n : Fin 11) (h : ℤ → ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (nominal_mass7 n i j+10261)*nominal_g7 n h i j^2).sum).sum

def nominal_jumps (n : Fin 11) (h : ℤ → ℤ) :=
  (List.ofFn fun k =>
    (rawSource (nominal_end7 n (free k)) nominal_scale7+1026)*nominal_edge n h k^2).sum

theorem nominal_edge_eq (n : Fin 11) (k : Fin 11) :
    edge430 (roundedPhase n) k = nominal_edge n (nominal_fit7 n) k := by
  have hl := nominal_edgeU_eq n (leftCell k) 1
  have hr := nominal_edgeU_eq n (rightCell k) (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1,(at_cut k).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2,(at_cut k).2] at hr
  have hx := congrArg sf430 (nominal_end_eq n (free k))
  rw [V14.Phase.scaled _ _ nominal_scale7_pos] at hx
  rw [edge430,boundary430,boundary430,row7_eq,row7_eq,nominal_fit7_eq,hx,hl,hr]
  rfl

theorem nominal_energy_eq (n : Fin 11) :
    weightedEnergy (roundedPhase n) = nominal_energy n (nominal_fit7 n) := by
  simp only [weightedEnergy,nominal_energy,List.sum_ofFn,nominal_mass7_eq,nominal_g7_eq]

theorem nominal_jumps_eq (n : Fin 11) :
    weightedJumps (roundedPhase n) = nominal_jumps n (nominal_fit7 n) := by
  simp only [weightedJumps,nominal_jumps,List.sum_ofFn,nominal_edge_eq,
    nominal_end_eq,raw_source _ _ nominal_scale7_pos]

def nominal_pos (k : Fin 25) := 23*cosDigit 24 k
def nominal_div : ℤ := 20*cosScale
def nominal_coordD := 25*(2*nominal_scale7*nominal_div)
def nominal_strip (n : Fin 11) (h : ℤ → ℤ) (i : Cell) (k : Fin 25) :=
  row7 true h 0 (nominal_signal7 n i (nominal_pos k) nominal_div * (d430:ℤ)/nominal_cellD nominal_div)
    - coord7 i (nominal_end7 n) (nominal_pos k) nominal_div * (d430:ℤ)/nominal_coordD

theorem nominal_div_pos : 0 < nominal_div := by decide +kernel

theorem nominal_pos_eq (k : Fin 25) :
    roundedCell k = (nominal_pos k:ℝ)/nominal_div := by
  rw [roundedCell,cosDigit_real _ _ (by decide),nominal_pos,nominal_div]
  push_cast
  ring

theorem nominal_coord_eq (n : Fin 11) (i : Cell) (k : Fin 25) :
    0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k) =
      (coord7 i (nominal_end7 n) (nominal_pos k) nominal_div:ℝ)/nominal_coordD := by
  rw [nominal_pos_eq,nominal_point_eq _ _ _ _ nominal_div_pos,nominal_coordD]
  push_cast
  ring

theorem nominal_strip_eq (n : Fin 11) (i : Cell) (k : Fin 25) :
    strip430 (roundedPhase n) i (roundedCell k) = nominal_strip n (nominal_fit7 n) i k := by
  rw [strip430,row7_eq,nominal_fit7_eq,nominal_coord_eq,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_coordD),
    nominal_pos_eq,nominal_series_cast _ _ _ _ nominal_div_pos,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD nominal_div),
    show sf430 0 = 0 by norm_num [sf430],nominal_strip]

/-- Only natural/integer arithmetic, finite indexing and finite lists occur
    in the three tests. The fitted receiver can be shared across all rows. -/
structure PureSamples : Prop where
  energy : ∀ j : Fin 11, 10^32*nominal_energy j (nominal_fit7 j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : Fin 11, 10^33*nominal_jumps j (nominal_fit7 j) ≤ 147*(d430:ℤ)^3
  strips : ∀ j : Fin 11, ∀ i : Cell, ∀ k : Fin 25,
    10^14*|nominal_strip j (nominal_fit7 j) i k| ≤ 114*(d430:ℤ)

theorem PureSamples.rational (h : PureSamples) : RationalSamples where
  energy j hj := by
    rw [nominal_energy_eq ⟨j,by omega⟩]
    exact h.energy _
  jumps j hj := by
    rw [nominal_jumps_eq ⟨j,by omega⟩]
    exact h.jumps _
  strips i k hk j hj := by
    rw [nominal_strip_eq ⟨j,by omega⟩ i ⟨k,by omega⟩]
    exact h.strips _ _ _

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_edgeX7 (n : Fin 11) (k : Fin 12) :=
  nominal_end7 n k.succ.castSucc * (d430:ℤ) / nominal_scale7

def nominal_d7 (n : Fin 11) (h : ℤ → ℤ) (k : Fin 12) :=
  row7 false h (nominal_edgeX7 n k) (nominal_edgeU7 n k.castSucc 1) -
  row7 false h (nominal_edgeX7 n k) (nominal_edgeU7 n k.succ (-1))

structure NominalTargets where
  force : Fin 13 → Fin 48 → ℤ
  nominal_jump : Fin 12 → ℤ
  left : Fin 12 → ℤ
  strip : Fin 13 → Fin 25 → ℤ

def nominal_Fits7 (n : Fin 11) (h : ℤ → ℤ) :=
  ∀ k ∈ retained135,
    0 < nominal_density7 n k ∧
    h k * nominal_density7 n k ≤ nominal_moment7 n k ∧
    nominal_moment7 n k < h k * nominal_density7 n k + nominal_density7 n k

theorem nominal_fits7_eq {n : Fin 11} {h : ℤ → ℤ} (hh : nominal_Fits7 n h)
    {k : ℤ} (hk : k ∈ retained135) : nominal_fit7 n k = h k := by
  rw [nominal_fit7,Int.ediv_eq_iff_of_pos (hh k hk).1]
  exact (hh k hk).2

theorem nominal_row_fit7 {n : Fin 11} {h : ℤ → ℤ} (hh : nominal_Fits7 n h)
    (q : Bool) (x u : ℤ) : row7 q (nominal_fit7 n) x u = row7 q h x u := by
  have hc : double7 (rowCoeff7 q (nominal_fit7 n) u) retained135 u =
      double7 (rowCoeff7 q h u) retained135 u := by
    rw [double7_eq,double7_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [rowCoeff7,nominal_fits7_eq hh hk]
  rw [row7,row7,hc]

structure NominalMatches7 (n : Fin 11) (v : NominalTargets) (h : ℤ → ℤ) : Prop where
  receiver : nominal_Fits7 n h
  gradients : ∀ i j, nominal_g7 n h i j = v.force i j
  differences : ∀ k, nominal_d7 n h k = v.nominal_jump k

def nominal_core7 (n : Fin 11) (v : NominalTargets) (i : Fin 13) (j : Fin 48) : Fields7 :=
  ⟨nominal_nodeA7 n i j,nominal_nodeS7 n i j,nominal_mass7 n i j,true,v.force i j⟩

def nominal_boardPanel7 (n : Fin 11) (v : NominalTargets) (i : Fin 13) := List.ofFn (nominal_core7 n v i)
def nominal_boardCore7 (n : Fin 11) (v : NominalTargets) := (List.ofFn (nominal_boardPanel7 n v)).flatten

def nominal_seamL7 (n : Fin 11) (v : NominalTargets) (k : Fin 12) : Fields7 :=
  ⟨nominal_edgeX7 n k,nominal_edgeU7 n k.castSucc 1,0,false,v.left k⟩

def nominal_seamR7 (n : Fin 11) (v : NominalTargets) (k : Fin 12) : Fields7 :=
  ⟨nominal_edgeX7 n k,nominal_edgeU7 n k.succ (-1),0,false,v.left k - v.nominal_jump k⟩

def nominal_boardEnds7 (n : Fin 11) (v : NominalTargets) :=
  (List.ofFn fun k => [nominal_seamL7 n v k,nominal_seamR7 n v k]).flatten

def nominal_board7 (n : Fin 11) (v : NominalTargets) :=
  nominal_boardCore7 n v ++ nominal_boardEnds7 n v

def nominal_rightInputs7 (n : Fin 11) (v : NominalTargets) (rows : List RayRow) :=
  rows.map fields7 = nominal_board7 n v ∧ rows.all seedCheck7 = true ∧ rows.length ≤ 648

theorem nominal_core7_mem (n : Fin 11) (v : NominalTargets) (i : Fin 13) (j : Fin 48) :
    nominal_core7 n v i j ∈ nominal_board7 n v := by
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨nominal_boardPanel7 n v i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)

theorem nominal_ends7_mem (n : Fin 11) (v : NominalTargets) (k : Fin 12) :
    nominal_seamL7 n v k ∈ nominal_board7 n v ∧ nominal_seamR7 n v k ∈ nominal_board7 n v := by
  constructor <;> apply List.mem_append_right (nominal_boardCore7 n v) <;>
    refine List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩ <;> simp

theorem nominal_board7_map (n : Fin 11) (v : NominalTargets) (f : Fields7 → ℤ)
    (hz : ∀ p, p.m = 0 → f p = 0) :
    ((nominal_board7 n v).map f).sum =
      (List.ofFn fun i => (List.ofFn fun j => f (nominal_core7 n v i j)).sum).sum := by
  simp only [nominal_board7,nominal_boardCore7,nominal_boardEnds7,List.map_append,List.sum_append,
    List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn]
  have hl (k : Fin 12) : f (nominal_seamL7 n v k) = 0 := hz _ rfl
  have hr (k : Fin 12) : f (nominal_seamR7 n v k) = 0 := hz _ rfl
  simp [Function.comp_def,nominal_boardPanel7,hl,hr]

theorem nominal_board7_density {rows : List RayRow} {n : Fin 11} {v : NominalTargets}
    (he : rows.map fields7 = nominal_board7 n v) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum = nominal_density7 n k ∧
    (rows.map (weightedS7 (rowMesh7 k))).sum = nominal_moment7 n k := by
  let f (p : Fields7) := mesh7 p.u k * p.m
  let g (p : Fields7) := f p * p.u
  have hf := nominal_board7_map n v f (fun p h => by simp [f,h])
  have hg := nominal_board7_map n v g (fun p h => by simp [f,g,h])
  rw [← he,List.map_map] at hf hg
  exact ⟨hf,hg⟩

theorem nominal_board7_charge {rows : List RayRow} {n : Fin 11} {v : NominalTargets}
    (he : rows.map fields7 = nominal_board7 n v) {h : ℤ → ℤ}
    (hc : ∀ p ∈ rows, row7 p.q h p.x p.u = p.target) (p : Fields7) (hp : p ∈ nominal_board7 n v) :
    row7 p.q h p.x p.u = p.target := by
  rw [← he] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact hc _ hr

theorem nominal_board7_matches {rows : List RayRow} {n : Fin 11} {v : NominalTargets} {d H K : ℕ}
    (hi : nominal_rightInputs7 n v rows)
    (hc : ledger7 attenuation.toNat H K rows d)
    (ha : ∀ u j, coeffs7 u j ≤ full7)
    (hr : receiverCheck7 d = (H,K,true)) :
    NominalMatches7 n v (restored7 (recovered7 d)) := by
  obtain ⟨hH,hK,hh,hp⟩ := receiver7_ok hr
  obtain ⟨he,hs,hl⟩ := hi
  have hall : ∀ p ∈ rows, isSeed7 p :=
    fun p h => by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hs p h)
  have ht (p : RayRow) (h : p ∈ rows) :
      row7 p.q (restored7 (recovered7 d)) p.x p.u = p.target := by
    have hv := domain7 (hc.2 p h).1
    have hh₀ := (hc.2 p h).2
    rw [hH,hK] at hh₀
    exact (charge_row p (hall p h) (ha _) hh hv.1 hv.2.1).symm.trans hh₀
  have hx := nominal_board7_charge he ht
  constructor
  · intro k hk
    obtain ⟨hd,hm⟩ := reads_eq7 hl hc hall ha hk
    obtain ⟨h₀,h₁⟩ := nominal_board7_density he k
    rw [h₀] at hd
    rw [h₀,h₁] at hm
    exact receiver7_ineq (hp k hk) hk hd hm
  · intro i j
    exact hx _ (nominal_core7_mem n v i j)
  · intro k
    obtain ⟨hl,hr⟩ := nominal_ends7_mem n v k
    have hv := congrArg₂ (fun a b : ℤ => a-b) (hx _ hl) (hx _ hr)
    exact hv.trans (sub_sub_cancel _ _)


end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_cut (k : Fin 11) : Fin 12 := if k.val < 6 then ⟨k.val,by omega⟩ else ⟨k.val+1,by omega⟩

theorem nominal_cut_eq (k : Fin 11) :
    (nominal_cut k).succ.castSucc = free k ∧
    (nominal_cut k).castSucc = leftCell k ∧ (nominal_cut k).succ = rightCell k := by
  revert k
  decide +kernel

def nominal_stripCell (n : Fin 11) (v : NominalTargets) (i : Cell) (k : Fin 25) : Fields7 :=
  ⟨0,nominal_signal7 n i (nominal_pos k) nominal_div * (d430:ℤ)/nominal_cellD nominal_div,
    0,true,v.strip i k⟩
def nominal_stripPanel (n : Fin 11) (v : NominalTargets) (i : Cell) :=
  List.ofFn (nominal_stripCell n v i)
def nominal_stripBoard (n : Fin 11) (v : NominalTargets) :=
  (List.ofFn (nominal_stripPanel n v)).flatten

def nominal_totalEnergy (n : Fin 11) (v : NominalTargets) :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (nominal_mass7 n i j+10261)*v.force i j^2).sum).sum
def nominal_totalJumps (n : Fin 11) (v : NominalTargets) :=
  (List.ofFn fun k =>
    (rawSource (nominal_end7 n (free k)) nominal_scale7+1026)*v.nominal_jump (nominal_cut k)^2).sum
def nominal_totalStrip (n : Fin 11) (v : NominalTargets) (i : Cell) (k : Fin 25) :=
  v.strip i k-coord7 i (nominal_end7 n) (nominal_pos k) nominal_div * (d430:ℤ)/nominal_coordD

structure NominalCase (n : Fin 11) : Prop where
  energy : 10^32*nominal_energy n (nominal_fit7 n) ≤ 299*(d430:ℤ)^3
  jumps : 10^33*nominal_jumps n (nominal_fit7 n) ≤ 147*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : Fin 25, 10^14*|nominal_strip n (nominal_fit7 n) i k| ≤ 114*(d430:ℤ)

theorem nominal_charge_strip {more : List RayRow} {n : Fin 11} {v : NominalTargets} {d H K : ℕ}
    (hs : checkedList7 more (nominal_stripBoard n v))
    (hc : ledger7 attenuation.toNat H K more 0)
    (hr : receiverCheck7 d = (H,K,true))
    (hh : nominal_Fits7 n (restored7 (recovered7 d))) (i : Cell) (k : Fin 25) :
    nominal_strip n (nominal_fit7 n) i k = nominal_totalStrip n v i k := by
  have hm : nominal_stripCell n v i k ∈ nominal_stripBoard n v := List.mem_flatten.mpr
    ⟨nominal_stripPanel n v i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩
  rw [←hs.1] at hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  have hseed : isSeed7 p := by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hs.2 p hp)
  obtain ⟨hH,hK,hu,_⟩ := receiver7_ok hr
  obtain ⟨h₀,h₁⟩ := hc.2 p hp
  have hv := domain7 h₀
  rw [hH,hK] at h₁
  have hg := (charge_row p hseed (weights7_bound _) hu hv.1 hv.2.1).symm.trans h₁
  have he' : row7 (fields7 p).q (restored7 (recovered7 d)) (fields7 p).x (fields7 p).u =
      (fields7 p).target := hg
  rw [he] at he'
  simp only [nominal_stripCell] at he'
  rw [nominal_strip,nominal_totalStrip,nominal_row_fit7 hh,he']

theorem nominal_case_verified {rows more : List RayRow} {n : Fin 11} {v : NominalTargets} {d H K : ℕ}
    (hi : nominal_rightInputs7 n v rows) (hs : checkedList7 more (nominal_stripBoard n v))
    (hc : ledger7 attenuation.toNat H K rows d) (ht : ledger7 attenuation.toNat H K more 0)
    (hr : receiverCheck7 d = (H,K,true))
    (he : 10^32*nominal_totalEnergy n v ≤ 299*(d430:ℤ)^3)
    (hj : 10^33*nominal_totalJumps n v ≤ 147*(d430:ℤ)^3)
    (hz : ∀ i : Cell, ∀ k : Fin 25, 10^14*|nominal_totalStrip n v i k| ≤ 114*(d430:ℤ)) :
    NominalCase n := by
  have hh := nominal_board7_matches hi hc weights7_bound hr
  have hg (i j) : nominal_g7 n (nominal_fit7 n) i j = v.force i j := by
    rw [←hh.gradients,nominal_g7,nominal_g7,nominal_row_fit7 hh.receiver]
  have hd (k) : nominal_edge n (nominal_fit7 n) k = v.nominal_jump (nominal_cut k) := by
    simp only [←hh.differences,nominal_edge,nominal_d7,nominal_edgeX7,
      (nominal_cut_eq k).1,(nominal_cut_eq k).2.1,(nominal_cut_eq k).2.2,(at_cut k).2,nominal_row_fit7 hh.receiver]
  constructor
  · simpa only [nominal_energy,nominal_totalEnergy,List.sum_ofFn,hg] using he
  · simpa only [nominal_jumps,nominal_totalJumps,List.sum_ofFn,hd] using hj
  intro i k
  rw [nominal_charge_strip hs ht hr hh.receiver]
  exact hz _ _

theorem pure_of_cases (h : ∀ n, NominalCase n) : PureSamples :=
  ⟨fun n => (h n).energy,fun n => (h n).jumps,fun n => (h n).strips⟩

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 30000
set_option maxHeartbeats 160000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

theorem nominal_center_zero : roundedPhase 5 = pinned := by
  rw [roundedPhase,cosDigit_real _ _ (by decide),
    show cosDigit 10 5 = 0 by decide +kernel,Int.cast_zero,zero_div,mul_zero,add_zero]
  rfl


end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end

