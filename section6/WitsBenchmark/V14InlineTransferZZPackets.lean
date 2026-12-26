/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZLaw
public import WitsBenchmark.V14InlineTransferZZZone
public import WitsBenchmark.V14InlineTransferPacketData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen Rebase
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ w b : ℝ} {T : ℝ → ℝ} {k : Fin 4}

theorem polynomial_continuous (k : Fin 4) : Continuous (continuationAt k) := by
  have hh (xs : List ℝ) (j : ℕ) : Continuous (fun z => evaluate z id j xs) := by
    induction xs generalizing j with
    | nil => exact continuous_const
    | cons d ds ih => exact ((cheb_cont j).mul continuous_const).add (ih (j+1))
  unfold continuationAt continued94
  exact continuous_const.mul ((hh _ 0).comp (by fun_prop))

theorem polynomial_lp (hm : M k ≤ classical.source.real (region c k)) :
    MemLp (continuationAt k) 2 (law c k) := by
  haveI := law_probability hm
  exact compose_sq (V:=id) (l:=c (row k).castSucc) (u:=c (row k).succ)
    (polynomial_continuous k) measurable_id
    ((ae_cond_mem (μ:=classical.source) (show MeasurableSet (region c k) from measurableSet_Ioc)).mono
      fun _ hx => Ioc_subset_Icc_self hx)

theorem uniform_cell (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, |continued θ c x-continuationAt k x| ≤ 1.2e-7 := by
  have he := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hh (j : Fin 14) : |c j-refcut phase j| ≤ 0.0021 := by
    have hm : |refcut θ j-refcut phase j| ≤ 1.34*|θ-phase| :=
      (Align.movement (hθ.trans (by norm_num)) j 0).1
    linarith only [hm,hd j,hθ,abs_sub_le (c j) (refcut θ j) (refcut phase j)]
  filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
  rw [continued_eq he (i:=row k) hx]
  refine zone_error hθ ?_ ?_
  · exact (show refcut phase (row k).castSucc - 0.0021 ≤ c (row k).castSucc by
      linarith only [(abs_le.mp (hh (row k).castSucc)).1]).trans hx.1.le
  exact hx.2.trans (by linarith only [(abs_le.mp (hh (row k).succ)).2])

theorem classical_packet_error (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002)
    (ht : MemLp T 2 classical.source) (hb : 0 ≤ b)
    (hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b) (k : Fin 4) :
    M k ≤ classical.source.real (region c k) ∧
    sqrt (∫ x, (T x-continuationAt k x)^2 ∂law c k) ≤ packetError b (F k) (M k) := by
  have hm := lower_mass hc hθ hr hb k
  haveI := law_probability hm
  exact ⟨hm,packet_error (free_floor (θ:=θ)) (F_pos k) (M_pos k)
    (by unfold V;positivity) (Real.sqrt_nonneg _) hr (Lift13.squared classical θ c).symm.le
    (weighted (hθ.trans (by norm_num)) k) (restrict_lp hm ht)
    (restrict_lp hm (Transport.continued_lp θ c)) (polynomial_lp hm) (uniform_cell hθ hc hd k)
    (energy hc hθ hm ht)⟩
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
