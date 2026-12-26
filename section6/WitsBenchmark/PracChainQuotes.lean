/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainBracket_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem whole_quote (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (hx : |x| ≤ 20) (u : ℝ) :
    Quote x (R h u+0.04*(x-u)^2) (offer S h x) := by
  have hw (a : ℝ) := accounted hc hb hh a
  unfold offer
  split
  next hax =>
    have ha := ((hS x).mp hax).1
    have hl := outside_all hc hm hb hh ha hx (fun c _ _ => (abs_sub_comm c x).le) u
    have hr := ray_near (hw x).2.1 ha (x:=x) (by rw [sub_self,abs_zero];split <;> norm_num)
    have he := quote_outside (hw x).1 hl
    rwa [outsideBid,if_pos hr] at he
  next hn =>
    cases hp : predC S x with
    | none =>
      cases hq : succC S x with
      | none =>
        apply constant_quote
        apply empty_all hc hm hb hh hx _ u
        intro y hy hd
        have hu := (hS y).mpr ⟨hy,hd⟩
        exact hn ((le_antisymm (ends_here.mp hq y hu) (starts_here.mp hp y hu)) ▸ hu)
      | some z =>
        obtain ⟨hz,hl,hr⟩ := after_iff.mp hq
        apply quote_outside (hw z).1
        apply outside_all hc hm hb hh ((hS z).mp hz).1 hx _ u
        intro c hy hd
        have hu := (hS c).mpr ⟨hy,hd⟩
        have hxc := (starts_here.mp hp c hu).lt_of_ne (by rintro rfl;contradiction)
        have hzc := hr c hu hxc
        rw [abs_of_nonneg (sub_nonneg.mpr hzc),abs_of_neg (sub_neg.mpr hxc)]
        linarith
    | some a =>
      cases hq : succC S x with
      | none =>
        obtain ⟨ha,hl,hr⟩ := before_iff.mp hp
        apply quote_outside (hw a).1
        apply outside_all hc hm hb hh ((hS a).mp ha).1 hx _ u
        intro c hy hd
        have hu := (hS c).mpr ⟨hy,hd⟩
        have hcx := (ends_here.mp hq c hu).lt_of_ne (by rintro rfl;contradiction)
        have hca := hr c hu hcx
        rw [abs_of_nonpos (sub_nonpos.mpr hca),abs_of_pos (sub_pos.mpr hcx)]
        linarith
      | some z =>
        obtain ⟨ht,hi⟩ := surrounds hn hp hq
        apply quote_inside (hw a).1 (hw z).1 ht.2.2.1
        apply between_all hc hm hb hh ((hS a).mp ht.1).1 ((hS z).mp ht.2.1).1 hi hx _ u
        exact fun y hy hd h => not_le.mpr h.2 (ht.2.2.2 _ ((hS y).mpr ⟨hy,hd⟩) h.1)

theorem window_bound {i : ℤ} (hi : i ∈ Numbers.window) : |site i| ≤ 20 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have ha : (-500:ℝ) ≤ i := by exact_mod_cast hl
  have hz : (i:ℝ) ≤ 500 := by exact_mod_cast hu
  rw [site,abs_le];constructor <;> linarith

open Parameters
variable {T : ℝ → ℝ}
theorem source_quotes (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    ∀ i ∈ Numbers.window, Quote (site i) (Remote.score p T (p.fit T) (site i))
      (quotes S (p.fit T) i) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  intro i hi
  rw [Remote.score,row,hk,add_comm,sub_sq_comm]
  exact whole_quote (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hS (window_bound hi) _

end Wits.Gaussian.Local.Chain
