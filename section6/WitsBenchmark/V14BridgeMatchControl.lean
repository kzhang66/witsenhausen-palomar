/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatchNorm
public import WitsBenchmark.V14BridgeCoreEnter
public import WitsBenchmark.V14InlineTransferZEnvPackets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open InlineTransfer Outer.Local13
namespace Match
open InlineTransfer.Envelope
variable {a d b : ℝ}

theorem centers (θ : ℝ) (k : Fin 4) :
    LiftCost.center θ k = phaseCenter θ (LiftCost.row k) := by
  let i := LiftCost.row k
  have he : ∀ j : Fin 13, Outer.Local13.constant j = coeffRow j 0 := by decide +kernel
  rw [LiftCost.center,Outer.Local13.value,he,curves _ (((same_tables i).2 0).2.1)]
  rfl

/-- The conditional packet laws give zero mass to each moving endpoint.
    The interval convention here is open on the left, closed on the right. -/
theorem located (hm : Moved c (refcut θ)) (hc : InCells T θ (moves θ c))
    (hl : EndCell (flipLaw T) (-(hi θ (moves θ c) 0)) a)
    (hr : EndCell T (lo θ (moves θ c) 12) d)
    (k : Fin 4) : LiftCost.Located θ c T k := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  have hn : ∀ᵐ x ∂classical.source, x ≠ c (LiftCost.row k).succ := by
    rw [ae_iff]
    simp
  have hd : LiftCost.law c k ≪ classical.source := cond_absolutelyContinuous
  filter_upwards [ae_cond_mem (μ:=classical.source)
    (show MeasurableSet (LiftCost.region c k) from measurableSet_Ioc),
      hn.filter_mono hd.ae_le] with x hx he
  have hs : x ∈ Ioo (c (LiftCost.row k).castSucc) (c (LiftCost.row k).succ) :=
    ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
  have inner (j : Fin 4) (hj : Inner (LiftCost.row j))
      (hy : x ∈ Ioo (c (LiftCost.row j).castSucc) (c (LiftCost.row j).succ)) :
      |T x-LiftCost.center θ j| ≤ 0.45 := by
    rw [centers]
    exact (hc _ hj _ (by rw [lo,hi,reroute];exact hy)).2.le.trans (by norm_num)
  fin_cases k
  · rw [if_pos (by decide)]
    change ((-1:ℤ):ℝ)*T x ∈ Icc 44.49 45.20
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
    change c 0 < x ∧ x < c 1 at hs
    have hb := hl.band (-x) (by
      rw [hi,reroute]
      change -c 1 < -x ∧ -x < 49.4
      rw [hm.1] at hs
      exact ⟨neg_lt_neg hs.2,by linarith only [hs.1]⟩)
    rw [flipLaw,neg_neg] at hb
    exact ⟨hl.anchor.1.trans hb.1,hb.2.trans (by linarith only [hl.anchor.2])⟩
  · rw [if_neg (by decide)]
    exact inner 1 (by unfold Inner;decide) hs
  · rw [if_neg (by decide)]
    exact inner 2 (by unfold Inner;decide) hs
  rw [if_pos (by decide)]
  change ((1:ℤ):ℝ)*T x ∈ Icc 44.49 45.20
  rw [Int.cast_one,one_mul]
  change c 12 < x ∧ x < c 13 at hs
  rw [hm.2.1] at hs
  have hb := hr.band x (by rw [lo,reroute];exact hs)
  exact ⟨hr.anchor.1.trans hb.1,hb.2.trans (by linarith only [hr.anchor.2])⟩

theorem norm_id (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026) (T : ℝ → ℝ) :
    radius T θ (moves θ c) = Fine.size (V classical θ c) (Transport.W θ c T) := by
  rw [radius,speed hm,error hm hθ]
  rfl

theorem control (ht : T ∈ classical.canonical) (hm : Moved c (refcut θ))
    (he : Entry T θ (moves θ c) a d) (hb : 0 ≤ b)
    (hp : radius T θ (moves θ c) ≤ Fine.rad b) :
    Control θ c T b := by
  obtain ⟨hg,hc,hl,hr⟩ := he.cells ht
  rw [norm_id hm (hg.phase.trans (by norm_num))] at hp
  have ha := (canonical_policy ht).adm
  exact ⟨hg.phase,hm,hg.smallV,ha.sig,Transport.signal_lp ha,hb,hp,located hm hc hl hr⟩
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
