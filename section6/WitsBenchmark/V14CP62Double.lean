/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPressPair

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 35000
set_option Elab.async false
variable {L β A Q M W B a r q y u z D : ℝ} {p : Parameters} {T : ℝ → ℝ}

/-- Apply a common tangent to the incoming and outgoing subintervals.
The mass W may be certified independently of the total M. -/
theorem split_bell (hy : 1 ≤ y) (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B) :
    M*bell (y+B) ≤ M*bell (y+β) + W*(bell y-bell (y+β)) := by
  have h₀ : 1 ≤ y+B := by linarith only [hB,hy]
  have ht := bell_tangent h₀ (show 1 ≤ y+β by linarith only [hb,hy])
  have hn : deriv bell (y+B) ≤ 0 := by
    rw [(bell_diff _).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hB,hy]) (positive_bell _).le
  have hh := mul_le_mul_of_nonpos_right hc hn
  linarith only [hh,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hM),
    mul_le_mul_of_nonneg_left (bell_tangent h₀ hy) hW]

theorem split_prefix (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) (a+q))*bell (y+β) +
      p.source.real (Ioc a (a+q))*(bell y-bell (y+β)) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have h₁ := integrated_tangent ht hp hk hi ho hl hw hy
  have h₂ : p.source.real (Ioc a (a+q))*bell y ≤
      ∫ x in Ioc a (a+q), piece T (a+q) (a+y) x ∂p.source := by
    rw [show bell y=bell (y+0) by rw [add_zero]]
    refine piece_lower ht.1.sig p measurableSet_Ioc (fun _ hx => hx.2) ?_
    intro x hx hx'
    obtain ⟨hl',_⟩ := (frame_from ht hi ho).live x ⟨hx.1,hx'⟩
    have hh := ho.slab (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    simp only [sideValue,if_neg (show x-a ≠ q by linarith only [hx']),add_sub_cancel] at hh
    constructor <;> linarith only [hl',hy,hh.2.2.1]
  have hq : a ≤ a+q := by linarith only [ho.lower]
  have ha : a-L ≤ a := sub_le_self _ (band_data hw).1.le
  have he : Ioc (a-L) (a+q) = Ioc (a-L) a ∪ Ioc a (a+q) :=
    (Ioc_union_Ioc_eq_Ioc ha hq).symm
  have hd : Disjoint (Ioc (a-L) a) (Ioc a (a+q)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hj := piece_int ht.1.sig p (a+q) (a+y)
  apply le_trans _ (setIntegral_le_integral (s:=Ioc (a-L) (a+q)) hj
    (.of_forall (piece_nn _ _ _)))
  rw [he,measureReal_union hd measurableSet_Ioc,
    setIntegral_union hd measurableSet_Ioc hj.integrableOn hj.integrableOn]
  linarith only [h₁,h₂]

theorem prefix_mass (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hl : 0 ≤ L) (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) :
    M ≤ p.source.real (Ioc (a-L) (a+q))/tail p (a+q) := by
  have hb := block_mono (L:=-L) hp ha hq hq
  simp only [←sub_eq_add_neg] at hb
  have ht' : Ioc (a-L) (a+Q) ⊆ Ioc (a-L) (a+q) :=
    Ioc_subset_Ioc_right (by linarith)
  have he := span p (show A-L ≤ A+Q by linarith only [hQ,hl])
  apply le_trans _ (hb.trans (div_le_div_of_nonneg_right (measureReal_mono ht') (tpos p _).le))
  rw [he,sub_div,div_self (tpos p _).ne']
  exact hm

theorem split_charge (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y)
    (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1)
    (hm' : W ≤ tail p (A-0)/tail p (A+Q)-1)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B) :
    M*bell (y+B) ≤ Packet.P p.source (Iic (a+q)) T (a+y) := by
  have h₀ := (band_data hw).2.1
  have h₁ := prefix_mass hp ha hq hQ (band_data hw).1.le hm
  have h₂ := prefix_mass hp ha hq hQ le_rfl hm'
  rw [sub_zero] at h₂
  have h₃ : 0 ≤ bell y-bell (y+β) := sub_nonneg.mpr
    (bell_order (by linarith only [hy]) (by linarith only [h₀]))
  apply (split_bell hy h₀.le hB hW hM hc).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (positive_bell _).le)
    (mul_le_mul_of_nonneg_right h₂ h₃)).trans
  rw [prefix_integral ht.1.sig,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
  exact div_le_div_of_nonneg_right (split_prefix ht hp hk hi ho hl hw hy) (tpos p _).le

theorem split_odds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1)
    (hm' : W ≤ tail p (A-0)/tail p (A+Q)-1)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z) :
    baseOdds M (D+B) z ≤ prob p.source (Iic (a+q)) T u z := by
  rw [prob,le_div_iff₀ (phi_pos _ _),odds_identity]
  have hh := split_charge ht hp hk hi ho hl hw hz ha hq hQ hm hm' hB hW hM hc
  rw [show a+(u-a+z) = u+z by ring] at hh
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_left
    (bell_order (by linarith only [hz,hB]) (by linarith only [hD])) (hW.trans hM)
end Wits.Gaussian.V14.Geo.OuterTrial
