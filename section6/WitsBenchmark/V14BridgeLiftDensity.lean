/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeLiftCaps
public import WitsBenchmark.V14BridgeWindowSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

def nearEdge : Fin 13 → Fin 12 := ![11,10,9,8,7,6,0,0,1,2,3,4,5]
def capDensity (i : Fin 13) : ℝ :=
  if i.val = 6 then 0.08 else highD (level (nearEdge i))

def labelsOk (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  ∀ x ∈ mid, x ∈ Icc (displaced θ v (l x).castSucc) (displaced θ v (l x).succ)

theorem edge_rule : ∀ i : Fin 13, i.val ≠ 6 →
    (rank (nearEdge i) = i.castSucc ∧ side (nearEdge i) = true) ∨
    (rank (nearEdge i) = i.succ ∧ side (nearEdge i) = false) := by decide +kernel

theorem weighted_caps (i : Fin 13) :
    capDensity i * ((liftCap i:ℝ)/10^14)^2 ≤ 3e-23 := by
  fin_cases i
  · change (5.65e-16:ℝ) * (((5000000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (1.07e-10:ℝ) * (((11000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (6.8e-7:ℝ) * (((150000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (2.71e-4:ℝ) * (((10000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0111:ℝ) * (((3000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0645:ℝ) * (((2000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.08:ℝ) * (((1300:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0645:ℝ) * (((2000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0111:ℝ) * (((3000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (2.71e-4:ℝ) * (((10000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (6.8e-7:ℝ) * (((150000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (1.07e-10:ℝ) * (((11000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (5.65e-16:ℝ) * (((5000000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
theorem density_at_label (hd : narrow (offset θ v)) (hl : labelsOk θ v l) (hx : x ∈ mid) :
    dens classical x ≤ capDensity (l x) := by
  unfold capDensity
  split
  next h =>
    apply (dens_in (show |(0:ℝ)| ≤ |x| by rw [abs_zero];exact abs_nonneg _)).trans
    rw [density_identity,show classical.σ = 5 by rfl]
    have hc : unitFactor ≤ 0.4 := (V13.Fin.factor).le
    unfold unitFactor at hc
    norm_num [mul_inv_rev] at *
    linarith only [hc]
  next h =>
    apply high_on
    have hc := abs_le.mp (hd (nearEdge (l x)))
    rw [offset,Strips.center] at hc
    have H := hl x hx
    rcases edge_rule (l x) h with ⟨hr,hb⟩|⟨hr,hb⟩
    · rw [hr,if_pos hb] at hc
      linarith only [H.1,hc.1,le_abs_self x]
    rw [hr,if_neg (by simp [hb])] at hc
    linarith only [H.2,hc.2,neg_le_abs x]

/-- Bound the lift on a label by its exact coefficient row and the
    continuous Gaussian density there. The estimate permits unequal cells. -/
theorem integrated_lift (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l)
    (hm : Measurable l) :
    Bound classical.source (adjustment v l) 5.5e-11 := by
  have hd := narrow_for_phase ht hs
  obtain ⟨ha,hi⟩ := adjustment_square v hm
  refine ⟨ha,hi,?_⟩
  obtain ⟨hf,he⟩ := Gain.to_density hi
  have heq : mid = Icc (-49.4:ℝ) 49.4 := by
    ext y;change (¬ (49.4:ℝ) < |y|) ↔ _
    rw [not_lt,abs_le,mem_Icc]
  have hg : Integrable (mid.indicator (fun _ => (3e-23:ℝ))) := by
    rw [heq,integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  rw [← he]
  apply le_trans (b:=∫ x, mid.indicator (fun _ => (3e-23:ℝ)) x)
  · apply integral_mono hf hg
    intro x
    change dens classical x * (adjustment v l x)^2 ≤ _
    by_cases hx : x ∈ mid
    · rw [indicator_of_mem hx,adjustment,indicator_of_mem hx]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (lift_bound ht hs (l x)) 2
      rw [sq_abs] at hp
      have hb := density_at_label hd hl hx
      exact (mul_le_mul hb hp (sq_nonneg _) ((gaussianPDFReal_nonneg ..).trans hb)).trans
        (weighted_caps (l x))
    rw [indicator_of_notMem hx,adjustment,indicator_of_notMem hx]
    norm_num
  rw [integral_indicator mid_meas,setIntegral_const,smul_eq_mul,heq,Real.volume_real_Icc]
  norm_num

end Wits.Gaussian.V14.Inward.Arc
