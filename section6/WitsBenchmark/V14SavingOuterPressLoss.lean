/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPress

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
variable {g N : ℝ} {E : Set ℝ} {B : ℝ → ℝ}

theorem restricted_dual (ht : T ∈ p.canonical) (hn : 0 < N)
    (he : MeasurableSet E) (hl : E ⊆ Ici l) (hv : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, dualCost N B z) ≤ ∫ y in Ici (l+u),
      harm (Packet.P p.source (Iic r) T y) (N*φ u y) := by
  let J := fun y => harm (Packet.P p.source (Iic r) T y) (N*φ u y)
  obtain ⟨hp,hh⟩ := density_data ht r
  have hi : Integrable (fun z => (Ici (l+u)).indicator J (z+u)) :=
    ((integrated hp hh u hn.le).indicator measurableSet_Ici).comp_add_right u
  have hh' (z : ℝ) : 0 ≤ (Ici (l+u)).indicator J (z+u) :=
    indicator_nonneg (fun y _ => (sum_harm (hh y) (mul_pos hn (phi_pos u y)).le).1) _
  conv_rhs => rw [← integral_indicator measurableSet_Ici,←integral_add_right_eq_self _ u]
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi (.of_forall hh'))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (div_pos (mul_pos hn (hv z)) (add_pos (hv z) hn)).le))
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz
  rw [indicator_of_mem (show z+u ∈ Ici (l+u) from add_le_add (show l ≤ z from hl hz) (le_refl u))]
  exact dual_point hn (hv z) (hb z hz)

theorem departure_debit (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r)
    (hn : 0 < N) (he : MeasurableSet E) (hl : E ⊆ Ici l)
    (hv : ∀ z, 0 < B z) (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    g^2*(∫ z in E, dualCost N B z)-N*R (p.fit T) u ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  have hh := (switch_order (Saving.pair ht) ho hgap).1
  have hj := (lemma_S3_6 p ht.1 ht.2.1 hh).2 u (l+u) N
    (sub_le_self u hg.le) hn.le
  rw [sub_sub_cancel] at hj
  exact le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (restricted_dual ht hn he hl hv hb) (sq_nonneg g)) le_rfl) hj


end Wits.Gaussian.V14.Geo.OuterTrial
