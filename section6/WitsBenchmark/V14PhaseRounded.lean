/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseBinaryRows
public import WitsBenchmark.V14PhaseFast3FullInput
public import WitsBenchmark.V14PhaseMovedNodes

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option exponentiation.threshold 1000
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
variable {θ z x : ℝ} {v : Fin 14 → ℝ}

theorem anchor3 : τ7 3 = pinned := by norm_num [τ7,sweep,sample7,show (3:Fin 7).val=3 by decide]

theorem center_fields64 (p : Fields7) (hp : p ∈ board7 3 leftVector3) :
    fields64 p.x p.u p.m = true := by
  rw [← completeInputs3.1] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact List.all_eq_true.mp center_nearest r hr

def sourceX (i : Fin 13) (z : ℝ) := sf430 (pointW cutRef i z)
def sourceU (i : Fin 13) (z : ℝ) := sf430 (cellSeries pinned i z)

theorem interior_bits (i : Fin 13) (j : Fin 48) :
    fields64 (sourceX i (ruleNode j)) (sourceU i (ruleNode j)) (weight430 pinned i j) = true := by
  have h := center_fields64 _ (core7_mem 3 leftVector3 i j)
  change fields64 (nodeA7 3 i j) (nodeS7 3 i j) (mass7 3 i j) = true at h
  have hp : phaseCut pinned = cutRef := funext switch_zero
  rw [← nodeA_eq,← nodeS_eq,← mass7_eq,anchor3,nodeSignal,nodePoint,
    from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035),hp] at h
  exact h

def sourceEdge (b : Fin 14) := end7 3 b * (d430:ℤ) / scale7

set_option maxHeartbeats 40000000 in
private theorem endpoint_numbers : ∀ (i : Fin 13),
    fields64 (sourceEdge i.castSucc) (edgeU7 3 i (-1)) 0 = true ∧
    fields64 (sourceEdge i.succ) (edgeU7 3 i 1) 0 = true := by
  decide +kernel

theorem endpoint_bits (i : Fin 13) (hz : z = -1 ∨ z = 1) :
    fields64 (sourceX i z) (sourceU i z) 0 = true := by
  have hx (b) : sf430 (phaseCut (τ7 3) b) = sourceEdge b := by
    rw [end_eq,scaled _ _ scale7_pos,sourceEdge]
  have hu (t : ℤ) : sourceU i t = edgeU7 3 i t := by
    have hh := edgeU_eq 3 i t
    rw [anchor3,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)] at hh
    exact hh
  have hp : phaseCut (τ7 3) = cutRef := by rw [anchor3];exact funext switch_zero
  unfold sourceX
  rw [←hp]
  rcases hz with rfl|rfl
  · have hn := hu (-1)
    rw [Int.cast_neg,Int.cast_one] at hn
    rw [(phase_endpoints _ _).2,hx,hn]
    exact (endpoint_numbers i).1
  have hn := hu 1
  rw [Int.cast_one] at hn
  rw [(phase_endpoints _ _).1,hx,hn]
  exact (endpoint_numbers i).2

def rounded64 (a : ℤ) := val430 (decode64 (word64 a))

theorem close64_error {a : ℤ} (h : close64 a = true) :
    |rounded64 a-val430 a| < 1/10^12 := by
  simp only [close64,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := h.2
  have hh : |((decode64 (word64 a)-a:ℤ):ℝ)| *10^12 < (d430:ℝ) := by
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast (show (decode64 (word64 a)-a).natAbs*10^12 < d430 from he)
  rw [rounded64,val430,val430,←sub_div,←Int.cast_sub,abs_div,abs_of_pos d430_pos,
    div_lt_div_iff₀ d430_pos (by norm_num),one_mul]
  exact hh

theorem decoded_position (h : close64 (sf430 x) = true) :
    |x-rounded64 (sf430 x)| ≤ 1/10^8 := by
  rw [abs_sub_comm]
  exact (abs_sub_le _ (val430 (sf430 x)) _).trans
    (by linarith only [close64_error h,phase_width x,eps430_tiny])

/-- The exact words read by the Hessian calculation give simultaneous
radius bounds for all 650 source coordinates. -/
theorem decoded_radius (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13)
    (hz : z = -1 ∨ z = 1 ∨ ∃ j, z = ruleNode j) :
    |pointW (displaced θ v) i z-rounded64 (sourceX i z)| < 0.00200011 ∧
    |raised θ v i (pointW (displaced θ v) i z)-rounded64 (sourceU i z)| < 0.00234011 := by
  have hh : |z| ≤ 1 ∧ ∃ m, fields64 (sourceX i z) (sourceU i z) m = true := by
    rcases hz with h|h|⟨j,rfl⟩
    · exact ⟨by norm_num [h],0,endpoint_bits i (.inl h)⟩
    · exact ⟨by norm_num [h],0,endpoint_bits i (.inr h)⟩
    exact ⟨(nodes_checked j).2.le,_,interior_bits i j⟩
  obtain ⟨h,_,he⟩ := hh
  simp only [fields64,Bool.and_eq_true] at he
  have hn := he.1
  exact phase_node_box ht hv i h (decoded_position hn.1)
    ((decoded_position hn.2).trans (by norm_num))

end Wits.Gaussian.V14.Phase
