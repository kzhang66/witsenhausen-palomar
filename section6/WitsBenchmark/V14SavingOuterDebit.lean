/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterObservations
public import WitsBenchmark.V14SavingOuterCone
public import WitsBenchmark.V14SavingFrontMean_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {A Q L c ξ : ℝ}

def b0 (A Q ξ : ℝ) := 7.26+0.06*(A-10)+0.32*(Q-4)-ξ

theorem b0_bounds (ha : A ∈ Icc (10:ℝ) 41) (hq : Q ∈ Icc (1.2:ℝ) 5.75)
    (hx : ξ ∈ Icc (0:ℝ) 0.25) :
    b0 A Q ξ ∈ Icc (5:ℝ) 10 ∧ Q ≤ b0 A Q ξ := by
  unfold b0
  rcases ha with ⟨_,_⟩
  rcases hq with ⟨_,_⟩
  rcases hx with ⟨_,_⟩
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

def bill (p : Parameters) (l A e Q L ξ d : ℝ) :=
  let v := b0 A Q ξ
  0.04*(rightEffort p (l+e) (v-Q)+leftEffort p (A+Q) (v-e)) +
    obsTable d v (envelope p A Q L) (coverB v)

structure Box (a q r l A e Q L ξ d : ℝ) : Prop where
  aCell : a ∈ Icc l A
  center : A ∈ Icc (10:ℝ) 41
  qCell : q ∈ Icc e Q
  interval : Q ∈ Icc (1.2:ℝ) 5.75
  incoming : a-r ≤ L
  saving : ξ ∈ Icc (0:ℝ) 0.25
  radius : RadiusOK a (a-r) d

theorem trial_bill (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Box a q r l A e Q L ξ d) :
    (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))) +
      Packet.L p.source (Iic (a+q)) T (p.fit T) ≤ bill p l A e Q L ξ d := by
  have hv := b0_bounds hb.center hb.interval hb.saving
  have hs := obs_upper ht hk hp hb.aCell.2 (hb.aCell.2.trans hb.center.2) hb.qCell.2
    hb.incoming hb.interval.2 hi ho hb.radius hv.1 (U:=envelope p A Q L) (B:=coverB (b0 A Q ξ))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have he := trial_upper hp (show a+q ∈ Icc (l+e) (A+Q) from
    ⟨add_le_add hb.aCell.1 hb.qCell.1,add_le_add hb.aCell.2 hb.qCell.2⟩) hb.qCell hv.2
  rw [add_sub_cancel_right] at he
  have hc := frame_from ht hi ho
  have hm := lemma_S3_6 p ht.1 ht.2.1 (fun x hx => upper_value hc ho.upper hx)
  dsimp only at hm
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hm
  exact (hm.1 (a+b0 A Q ξ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hs)

theorem test_bill (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Box a q r l A e Q L ξ d) :
    coneMean p (a+q) (baseRisk a (R (p.fit T) a)+0.032*q^2) ≤ bill p l A e Q L ξ d := by
  refine (cone_cap ht hk ho).trans ((le_add_of_nonneg_right ?_).trans
    (trial_bill ht hk hp hi ho hb))
  exact integral_nonneg fun y => mul_nonneg ((density_data ht (a+q)).2 y).le (sq_nonneg _)


end Wits.Gaussian.V14.Geo.OuterTrial
