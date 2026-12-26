/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZMass
public import WitsBenchmark.V14InlineTransferPacket
public import Wits.Packets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ w b : ℝ} {T : ℝ → ℝ} {k : Fin 4}

theorem region_ne (hm : M k ≤ classical.source.real (region c k)) :
    classical.source (region c k) ≠ 0 := by
  intro hh
  have h := (M_pos _).trans_le hm
  rw [measureReal_def,hh,ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

theorem law_probability (hm : M k ≤ classical.source.real (region c k)) :
    IsProbabilityMeasure (law c k) := cond_isProbabilityMeasure (region_ne hm)

theorem restrict_lp (hm : M k ≤ classical.source.real (region c k))
    (ht : MemLp T 2 classical.source) : MemLp T 2 (law c k) :=
  (memLp_two_iff_integrable_sq
    (ht.aestronglyMeasurable.mono_ac (show law c k ≪ classical.source from cond_absolutelyContinuous))).mpr
      (Packet.cond_integrable (region_ne hm) ht.integrable_sq)

theorem localized (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8) (k : Fin 4) :
    region c k ⊆ Icc (-49.4) 49.4 := by
  have hd := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hh : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hd j]
  intro x hx
  have hl : c 0 ≤ c (row k).castSucc := hh (Fin.zero_le _)
  have hu : c (row k).succ ≤ c 13 := hh (Fin.le_last _)
  rw [hc.1] at hl
  rw [hc.2.1] at hu
  exact ⟨hl.trans hx.1.le,hx.2.trans hu⟩

theorem energy (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hm : M k ≤ classical.source.real (region c k))
    (ht : MemLp T 2 classical.source) :
    M k*(∫ x, (T x-(continued θ c x+∑ j, q k j * diffcut c θ j))^2 ∂law c k) ≤
      (Transport.W θ c T)^2 := by
  have hd := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hq := (M_pos _).trans_le hm
  apply (mul_le_mul_of_nonneg_right hm (integral_nonneg fun _ => sq_nonneg _)).trans
  have hi : (∫ x, (T x-(continued θ c x+∑ j, q k j * diffcut c θ j))^2 ∂law c k) =
      ∫ x, (T x-anchorSignal θ c x)^2 ∂law c k := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
    rw [apply_q,continued,correction_eq hd (i:=row k) hx]
    change (T x - (anchorSignal θ c x - shift c (refcut θ) (row k) + shift c (refcut θ) (row k)))^2 = _
    rw [sub_add_cancel]
  rw [hi,law,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ←Measure.real,←mul_assoc,mul_inv_cancel₀ hq.ne',one_mul,Transport.W,norm_sq]
  exact setIntegral_mono_set (ht.sub (anchor_lp classical θ c)).integrable_sq.integrableOn
    (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (localized hc hθ k))

end LiftCost
end Wits.Gaussian.V14.InlineTransfer
