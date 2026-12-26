/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP63Moment_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 13000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {u z r a g K L q β D A Q M : ℝ}


namespace Extra
variable {b c J H : ℝ}

theorem part (ht : T ∈ p.canonical) (hc : c ≤ r)
    (he : ∀ x ∈ Ioc b c, K ≤ u-g-T x) :
    (K / φ 0 z) * (∫ x in Ioc b c, piece T r (u+z) x ∂p.source) ≤
      ∫ x in Ioc b c, term u z g (T x) ∂p.source := by
  have hh := (term_formula (μ:=p.source) ht.1.sig u z g).1
  rw [←integral_const_mul]
  apply setIntegral_mono_on ((piece_int ht.1.sig p r (u+z)).const_mul _).integrableOn
    hh.integrableOn measurableSet_Ioc
  intro x hx
  have hx' : x ∈ Iic r := hx.2.trans hc
  change K / φ 0 z * piece T r (u+z) x ≤ term u z g (T x)
  rw [piece,indicator_of_mem hx',φ,φ,normalize,normalize,term]
  have h₀ := norm_pos.ne'
  have h₁ := Wpos z 0
  have h₃ := mul_le_mul_of_nonneg_right (he x hx) (Wpos (u+z) (T x)).le
  calc
    _ = K * W (u+z) (T x) / W z 0 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h₃ h₁.le

theorem split (ht : T ∈ p.canonical) (hupper : ∀ x < r, T x ≤ u-g)
    (ha : a ≤ r) (hc : c ≤ r)
    (he : ∀ x ∈ Ioc b a, K ≤ u-g-T x) (hf : ∀ x ∈ Ioc a c, J ≤ u-g-T x) :
    (K / φ 0 z) * (∫ x in Ioc b a, piece T r (u+z) x ∂p.source) +
      (J / φ 0 z) * (∫ x in Ioc a c, piece T r (u+z) x ∂p.source) ≤
      ∫ x in Iic r, term u z g (T x) ∂p.source := by
  have hh := (term_formula (μ:=p.source) ht.1.sig u z g).1
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by rw [ae_iff];simp
  have hd : Disjoint (Ioc b a) (Ioc a c) := Ioc_disjoint_Ioc_of_le le_rfl
  have hs : Ioc b a ∪ Ioc a c ⊆ Iic r := by
    rintro x (hx|hx)
    · exact hx.2.trans ha
    · exact hx.2.trans hc
  refine (add_le_add (part ht ha he) (part ht hc hf)).trans ?_
  rw [←setIntegral_union hd measurableSet_Ioc hh.integrableOn hh.integrableOn]
  apply setIntegral_mono_set hh.integrableOn _ (Eventually.of_forall hs)
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hne
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hupper x (lt_of_le_of_ne hx hne)))
    (Wpos _ _).le) (Wpos _ _).le

theorem credit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 1.2 < Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q)) (hM : 0 ≤ M)
    (hb : H ≤ tail p A/tail p (A+Q)-tail p (A+1.2)/tail p (A+Q)) (hH : 0 ≤ H)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z)
    (hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hg : g ≤ u-leftSignal T (a+q)) (he : K ≤ u-g-a) (hK : 0.216 ≤ K) :
    K * baseOdds M (D+β) z + (K-0.216)*baseOdds H D z ≤ Trace.U p.source (Iic (a+q)) T u z -
      prob p.source (Iic (a+q)) T u z * g := by
  have hh := integrated_tangent ht hp hk hi ho hl hw hz
  rw [show a+(u-a+z) = u+z by ring] at hh
  have hm' := incoming_mass hp ha hq (by linarith only [hQ]) (band_data hw).1.le hm
  have h₀ := hQ.trans_le hq
  have h₁ := ho.slab 1.2 ⟨by norm_num,h₀.le⟩
  simp only [sideValue,if_neg h₀.ne] at h₁
  have ht' : T (a+1.2)-a ≤ 0.216 := by
    linarith only [h₁.2.2.2.2 ⟨le_rfl,by norm_num⟩]
  have hx₀ : a+1.2 ≤ a+q := by linarith only [h₀]
  have hmon := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hh' := split (z:=z) (b:=a-L) (K:=K) (J:=K-0.216) ht
    (switch_order (Saving.pair ht) hopt hg).1 (le_add_of_nonneg_right (by linarith only [h₀] : 0 ≤ q)) hx₀
    (fun x hx => by linarith only [he,(frame_from ht hi ho).prior x hx.2])
    (fun x hx => by linarith only [he,hmon hx.2,ht'])
  rw [moment_formula ht.1.sig]
  refine le_trans ?_ (div_le_div_of_nonneg_right hh' (tpos p _).le)
  have h₂ : M*bell (z+(D+β)) ≤
      (∫ x in Ioc (a-L) a, piece T (a+q) (u+z) x ∂p.source)/tail p (a+q) := by
    refine (mul_le_mul_of_nonneg_left
      (bell_order (by linarith only [hz,(band_data hw).2.1])
        (show u-a+z+β ≤ z+(D+β) by linarith only [hD])) hM).trans ?_
    apply (mul_le_mul_of_nonneg_right hm' (positive_bell _).le).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh (tpos p _).le
  have hb' : H ≤ p.source.real (Ioc a (a+1.2))/tail p (a+q) := by
    have h := block_mono (L:=0) (U:=1.2) hp ha hq h₀.le
    rw [add_zero,add_zero] at h
    apply le_trans _ h
    rwa [span p (by linarith : A ≤ A+1.2),sub_div]
  have h₃ : H*bell (z+D) ≤
      (∫ x in Ioc a (a+1.2), piece T (a+q) (u+z) x ∂p.source)/tail p (a+q) := by
    refine (mul_le_mul_of_nonneg_left
      (bell_order (by linarith only [hz]) (show u-a+z ≤ z+D by linarith only [hD])) hH).trans ?_
    apply (mul_le_mul_of_nonneg_right hb' (positive_bell _).le).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (tpos p _).le
    rw [show u+z=a+(u-a+z) by ring,show bell (u-a+z)=bell (u-a+z+0) by rw [add_zero]]
    refine piece_lower ht.1.sig p measurableSet_Ioc (fun _ hx => hx.2.trans hx₀) ?_
    intro x hx hx'
    have h := (frame_from ht hi ho).live x ⟨hx.1,hx'⟩
    constructor <;> linarith only [h.1,hmon hx.2,ht',hz]
  rw [←odds_identity] at h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (phi_pos 0 z)).mpr h₂)
    (show 0 ≤ K by linarith only [hK])
  have h₅ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (phi_pos 0 z)).mpr h₃) (sub_nonneg.mpr hK)
  exact (add_le_add h₄ h₅).trans_eq (by ring)
end Extra
end Wits.Gaussian.V14.Geo.OuterTrial
