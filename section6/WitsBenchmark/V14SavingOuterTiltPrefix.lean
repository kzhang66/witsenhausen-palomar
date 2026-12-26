/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTiltIntegral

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
variable {L β A Q M : ℝ}

theorem band_prefix (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) (a+q))*bell (y+β) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have h₁ := integrated_tangent ht hp hk hi ho hl hw hy
  have h₂ := outward_piece ht hi ho hw hy
  have hq : a ≤ a+q := by linarith only [ho.lower]
  have ha : a-L ≤ a := sub_le_self _ (band_data hw).1.le
  have he : Ioc (a-L) (a+q) = Ioc (a-L) a ∪ Ioc a (a+q) :=
    (Ioc_union_Ioc_eq_Ioc ha hq).symm
  have hd : Disjoint (Ioc (a-L) a) (Ioc a (a+q)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hj := piece_int ht.1.sig p (a+q) (a+y)
  apply le_trans _ (setIntegral_le_integral (s:=Ioc (a-L) (a+q)) hj
    (.of_forall (piece_nn _ _ _)))
  rw [he,measureReal_union hd measurableSet_Ioc,add_mul,
    setIntegral_union hd measurableSet_Ioc hj.integrableOn hj.integrableOn]
  exact add_le_add h₁ h₂

theorem prior_charge (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y)
    (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) :
    M*bell (y+β) ≤ Packet.P p.source (Iic (a+q)) T (a+y) := by
  have hb := block_mono (L:=-L) hp ha hq hq
  simp only [←sub_eq_add_neg] at hb
  have ht' : Ioc (a-L) (a+Q) ⊆ Ioc (a-L) (a+q) :=
    Ioc_subset_Ioc_right (by linarith)
  have he := span p (show A-L ≤ A+Q by linarith only [hQ,(band_data hw).1])
  have hs : M ≤ p.source.real (Ioc (a-L) (a+q))/tail p (a+q) := by
    apply le_trans _ (hb.trans (div_le_div_of_nonneg_right
      (measureReal_mono ht') (tpos p _).le))
    rw [he,sub_div,div_self (tpos p _).ne']
    exact hm
  rw [prefix_integral ht.1.sig]
  apply (mul_le_mul_of_nonneg_right hs (positive_bell _).le).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (band_prefix ht hp hk hi ho hl hw hy) (tpos p _).le


end Wits.Gaussian.V14.Geo.OuterTrial
