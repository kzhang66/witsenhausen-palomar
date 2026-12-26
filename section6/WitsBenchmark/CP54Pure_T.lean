/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP54Rounded_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Round
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false

def piDigits : ℤ := 3141592653589793238462643383279502884197169399375105820974944
def cosScale : ℤ := 10^55

def cosTotal (a b : ℤ) : ℤ :=
  ((List.range 34).map fun k => (-1:ℤ)^k * a^(2*k) * b^(68-2*k) *
    (Nat.factorial 68/Nat.factorial (2*k):ℕ)).sum

def cosUnit (b : ℤ) := b^68*(Nat.factorial 68:ℤ)

theorem cosTotal_real (a b : ℤ) (hb : 0 < b) :
    Csum 34 (a/(b:ℝ)) = (cosTotal a b:ℝ)/cosUnit b := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hf : (0:ℝ)<(Nat.factorial 68:ℝ) := by exact_mod_cast Nat.factorial_pos 68
  rw [cosTotal,V14.Phase.range_sum,cosUnit,Csum]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum,Int.cast_natCast]
  rw [eq_div_iff (mul_pos (pow_pos hb' _) hf).ne',Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2*k ≤ 68 := by have := Finset.mem_range.mp hk;omega
  have hd : ((↑(Nat.factorial 68/Nat.factorial (2*k):ℕ)):ℝ)*(Nat.factorial (2*k):ℝ) =
      (Nat.factorial 68:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk')
  have hg : (0:ℝ)<(Nat.factorial (2*k):ℝ) := by exact_mod_cast Nat.factorial_pos (2*k)
  rw [Bernstein.Round.term,div_pow,show (b:ℝ)^68 = (b:ℝ)^(2*k)*b^(68-2*k) by
    rw [←pow_add,Nat.add_sub_of_le hk'],←hd]
  field_simp

def cosDigit (n j : ℕ) : ℤ :=
  max (-cosScale) (min cosScale (cosTotal (piDigits*j) (10^60*n)*cosScale/cosUnit (10^60*n)))

theorem cosDigit_real (n j : ℕ) (hn : 0<n) :
    roundedCos n j = (cosDigit n j:ℝ)/cosScale := by
  have hb : (0:ℤ)<10^60*n := by positivity
  have hp : (0:ℤ)<cosUnit (10^60*n) := mul_pos (pow_pos hb _)
    (by exact_mod_cast Nat.factorial_pos _)
  have he : decimalPi*j/n = ((piDigits*j:ℤ):ℝ)/((10^60*n:ℤ):ℝ) := by
    push_cast
    norm_num [piDigits,decimalPi]
    ring
  have hs : (cosScale:ℝ)=10^55 := by norm_num [cosScale]
  rw [roundedCos,he,cosTotal_real _ _ hb,div_mul_eq_mul_div,←hs,
    ←Int.cast_mul,Rule.floor_divided hp,cosDigit]
  have hu : (0:ℝ)<cosScale := by rw [hs];positivity
  rw [Int.cast_max,Int.cast_neg,Int.cast_min,←max_div_div_right hu.le,←min_div_div_right hu.le,
    neg_div,div_self hu.ne']

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_ax7 (n : Fin 71) : ℤ := cosDigit 70 n.val
def nominal_den7 : ℤ := cosScale
def nominal_scale7 : ℤ := nominal_den7^4*arcScale
theorem nominal_den7_pos : 0 < nominal_den7 := by decide +kernel
theorem nominal_scale7_pos : 0 < nominal_scale7 := by decide +kernel

theorem nominal_index7 (n : Fin 71) : phaseVar (roundedPhase n) = (nominal_ax7 n:ℝ)/nominal_den7 := by
  rw [phaseVar,roundedPhase,show phase = pinned from rfl,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by norm_num : (0.004:ℝ) ≠ 0)]
  exact cosDigit_real _ _ (by norm_num)

theorem nominal_within7 (n : Fin 71) : |roundedPhase n-pinned| ≤ 0.004 := rounded_phase n

def nominal_blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * nominal_den7^(4-k)).sum
def nominal_value7 (n : Fin 71) (i : Fin 157) := nominal_blend i (ct (nominal_ax7 n) nominal_den7)

theorem nominal_blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    nominal_blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * nominal_den7^(4-k) :=
  range_sum _ _

theorem nominal_value_cast (n : Fin 71) (i : Fin 157) :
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
def nominal_signal7 (n : Fin 71) (i : Fin 13) (x d : ℤ) :=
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

theorem nominal_phase_value7 (n : Fin 71) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (roundedPhase n)) = (nominal_value7 n b:ℂ)/nominal_scale7 := by
  rw [V13.FixedPath.original_extension,nominal_value_cast]
  push_cast
  rfl


theorem nominal_series_cast (n : Fin 71) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (roundedPhase n) i (x/(d:ℝ)) = (nominal_signal7 n i x d:ℝ)/nominal_cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,nominal_double_cast i hd (nominal_phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl


def nominal_end7 (n : Fin 71) (b : Fin 14) := nominal_value7 n (V13.FixedPath.initial b)

def nominal_span7 (n : Fin 71) (i : Fin 13) := nominal_end7 n i.succ - nominal_end7 n i.castSucc

theorem nominal_end_eq (n : Fin 71) (b : Fin 14) :
    phaseCut (roundedPhase n) b = (nominal_end7 n b:ℝ)/nominal_scale7 := nominal_value_cast n _


theorem nominal_span_eq (n : Fin 71) (i : Fin 13) :
    phaseLength (roundedPhase n) i = (nominal_span7 n i:ℝ)/nominal_scale7 := by
  rw [phaseLength,nominal_end_eq,nominal_end_eq,← sub_div,nominal_span7,Int.cast_sub]


theorem nominal_point_eq (n : Fin 71) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (roundedPhase n)) i (x/(d:ℝ)) =
    (coord7 i (nominal_end7 n) x d:ℝ)/(2*nominal_scale7*d) := by
  have hs : (0:ℝ) < nominal_scale7 := by exact_mod_cast nominal_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,nominal_end_eq,coord7]
  push_cast
  field_simp


def nominal_nodeD7 : ℤ := 2*nominal_scale7*meshScale
def nominal_nodeX7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  coord7 i (nominal_end7 n) (rootW j) meshScale
def nominal_source7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  rawSource (nominal_nodeX7 n i j) nominal_nodeD7
def nominal_mass7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_source7 n i j * nominal_span7 n i * weightW j / nominal_nodeD7

def nominal_nodeS7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_signal7 n i (rootW j) meshScale * (d430:ℤ) / nominal_cellD meshScale
def nominal_nodeA7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_nodeX7 n i j * (d430:ℤ) / nominal_nodeD7

theorem nominal_nodeD_pos : 0 < nominal_nodeD7 := by decide +kernel
theorem nominal_site7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    nodePoint (roundedPhase n) i j = (nominal_nodeX7 n i j:ℝ)/nominal_nodeD7 := by
  rw [nodePoint,ruleNode,nominal_point_eq _ _ _ _ mesh_pos,nominal_nodeX7,nominal_nodeD7]
  push_cast
  rfl

theorem nominal_nodeA_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (roundedPhase n) i j) = nominal_nodeA7 n i j := by
  rw [nominal_site7_eq,V14.Phase.scaled _ _ nominal_nodeD_pos,nominal_nodeA7]

theorem nominal_nodeS_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (roundedPhase n) i j) = nominal_nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (nominal_within7 n),ruleNode,
    nominal_series_cast _ _ _ _ mesh_pos,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD meshScale),nominal_nodeS7]


theorem nominal_mass7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    weight430 (roundedPhase n) i j = nominal_mass7 n i j := by
  rw [weight430,nominal_mass7,nominal_source7,nominal_site7_eq,raw_source _ _ nominal_nodeD_pos,
    ← Reference.Rule.floor_divided nominal_nodeD_pos]
  congr 1
  have ha : 0 < (nominal_scale7:ℝ) := by exact_mod_cast nominal_scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [nominal_span_eq,ruleCoeff,show (nominal_nodeD7:ℝ) = 2*(nominal_scale7:ℝ)*meshScale by simp [nominal_nodeD7]]
  push_cast
  ring_nf

def nominal_entry7 (n : Fin 71) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (nominal_nodeS7 n i j) k * nominal_mass7 n i j

def nominal_density7 (n : Fin 71) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (nominal_entry7 n k i)).sum).sum

def nominal_moment7 (n : Fin 71) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => nominal_entry7 n k i j * nominal_nodeS7 n i j).sum).sum

def nominal_fit7 (n : Fin 71) (k : ℤ) := nominal_moment7 n k / nominal_density7 n k

theorem nominal_entry7_eq (n : Fin 71) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (roundedPhase n) k i j = nominal_entry7 n k i j := by
  rw [entry430,nominal_entry7,nominal_nodeS_eq,nominal_mass7_eq,mesh7_eq]

theorem nominal_density7_eq (n : Fin 71) (k : ℤ) : mass430 (roundedPhase n) k = nominal_density7 n k := by
  simp only [mass430,nominal_density7,List.sum_ofFn,nominal_entry7_eq]

theorem nominal_moment7_eq (n : Fin 71) (k : ℤ) : mean430 (roundedPhase n) k = nominal_moment7 n k := by
  simp only [mean430,nominal_moment7,List.sum_ofFn,nominal_entry7_eq,nominal_nodeS_eq]

theorem nominal_fit7_eq (n : Fin 71) : fit430 (roundedPhase n) = nominal_fit7 n := by
  funext k
  rw [fit430,nominal_fit7,nominal_density7_eq,nominal_moment7_eq]

def nominal_g7 (n : Fin 71) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (nominal_nodeA7 n i j) (nominal_nodeS7 n i j)


def nominal_edgeU7 (n : Fin 71) (i : Fin 13) (v : ℤ) :=
  nominal_signal7 n i v 1 * (d430:ℤ) / nominal_cellD 1


theorem nominal_edgeU_eq (n : Fin 71) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (roundedPhase n) i (pointW (phaseCut (roundedPhase n)) i v)) = nominal_edgeU7 n i v := by
  have h := nominal_series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (nominal_within7 n),h,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD 1),nominal_edgeU7]


theorem nominal_g7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    g430 (roundedPhase n) i j = nominal_g7 n (nominal_fit7 n) i j := by
  rw [g430,nominal_g7,row7_eq,nominal_fit7_eq,nominal_nodeA_eq,nominal_nodeS_eq]


end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_edge (n : Fin 71) (h : ℤ → ℤ) (k : Fin 11) :=
  let v := nominal_end7 n (free k)*(d430:ℤ)/nominal_scale7
  row7 false h v (nominal_edgeU7 n (leftCell k) 1) -
  row7 false h v (nominal_edgeU7 n (rightCell k) (-1))

def nominal_energy (n : Fin 71) (h : ℤ → ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (nominal_mass7 n i j+10261)*nominal_g7 n h i j^2).sum).sum

def nominal_jumps (n : Fin 71) (h : ℤ → ℤ) :=
  (List.ofFn fun k =>
    (rawSource (nominal_end7 n (free k)) nominal_scale7+1026)*nominal_edge n h k^2).sum

theorem nominal_edge_eq (n : Fin 71) (k : Fin 11) :
    edge430 (roundedPhase n) k = nominal_edge n (nominal_fit7 n) k := by
  have hl := nominal_edgeU_eq n (leftCell k) 1
  have hr := nominal_edgeU_eq n (rightCell k) (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1,(at_cut k).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2,(at_cut k).2] at hr
  have hx := congrArg sf430 (nominal_end_eq n (free k))
  rw [V14.Phase.scaled _ _ nominal_scale7_pos] at hx
  rw [edge430,boundary430,boundary430,row7_eq,row7_eq,nominal_fit7_eq,hx,hl,hr]
  rfl

theorem nominal_energy_eq (n : Fin 71) :
    weightedEnergy (roundedPhase n) = nominal_energy n (nominal_fit7 n) := by
  simp only [weightedEnergy,nominal_energy,List.sum_ofFn,nominal_mass7_eq,nominal_g7_eq]

theorem nominal_jumps_eq (n : Fin 71) :
    weightedJumps (roundedPhase n) = nominal_jumps n (nominal_fit7 n) := by
  simp only [weightedJumps,nominal_jumps,List.sum_ofFn,nominal_edge_eq,
    nominal_end_eq,raw_source _ _ nominal_scale7_pos]

def nominal_pos (k : Fin 25) := 23*cosDigit 24 k
def nominal_div : ℤ := 20*cosScale
def nominal_coordD := 25*(2*nominal_scale7*nominal_div)
def nominal_strip (n : Fin 71) (h : ℤ → ℤ) (i : Cell) (k : Fin 25) :=
  row7 true h 0 (nominal_signal7 n i (nominal_pos k) nominal_div * (d430:ℤ)/nominal_cellD nominal_div)
    - coord7 i (nominal_end7 n) (nominal_pos k) nominal_div * (d430:ℤ)/nominal_coordD

theorem nominal_div_pos : 0 < nominal_div := by decide +kernel

theorem nominal_pos_eq (k : Fin 25) :
    roundedCell k = (nominal_pos k:ℝ)/nominal_div := by
  rw [roundedCell,cosDigit_real _ _ (by decide),nominal_pos,nominal_div]
  push_cast
  ring

theorem nominal_coord_eq (n : Fin 71) (i : Cell) (k : Fin 25) :
    0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k) =
      (coord7 i (nominal_end7 n) (nominal_pos k) nominal_div:ℝ)/nominal_coordD := by
  rw [nominal_pos_eq,nominal_point_eq _ _ _ _ nominal_div_pos,nominal_coordD]
  push_cast
  ring

theorem nominal_strip_eq (n : Fin 71) (i : Cell) (k : Fin 25) :
    strip430 (roundedPhase n) i (roundedCell k) = nominal_strip n (nominal_fit7 n) i k := by
  rw [strip430,row7_eq,nominal_fit7_eq,nominal_coord_eq,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_coordD),
    nominal_pos_eq,nominal_series_cast _ _ _ _ nominal_div_pos,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD nominal_div),
    show sf430 0 = 0 by norm_num [sf430],nominal_strip]

/-- Only natural/integer arithmetic, finite indexing and finite lists occur
    in the three tests. The fitted receiver can be shared across all rows. -/
structure PureSamples : Prop where
  energy : ∀ j : Fin 71, 10^32*nominal_energy j (nominal_fit7 j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : Fin 71, 10^33*nominal_jumps j (nominal_fit7 j) ≤ 147*(d430:ℤ)^3
  strips : ∀ j : Fin 71, ∀ i : Cell, ∀ k : Fin 25,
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

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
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

