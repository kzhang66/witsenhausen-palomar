/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreShort
public import WitsBenchmark.V14BridgeCorePermitted

@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Remote V13.FixedPath
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {v r c u a d θ : ℝ}

/-- Residual *analytic* inequalities. These are not inferred from a
    finite mesh by this file. They concern only a possible long exit. -/
structure BandBounds (h : ℝ → ℝ) (r v : ℝ) : Prop where
  first : r ≤ 49.25 → 0.895 ≤ onBand h r v 0
  second : 49.25 ≤ r → r ≤ 49.35 → 0.927 ≤ onBand h r v 0
  third : 49.35 ≤ r → v-r ≤ 4.15 → 0.944 ≤ onBand h r v 0
  fourth : 49.35 ≤ r → 4.15 ≤ v-r → 0.9419 ≤ onBand h r v 0.125
  omitted : 49.35 ≤ r → 4.15 ≤ v-r → -0.0003 ≤ offBand h v 0.125

structure Outer (T : ℝ → ℝ) (c u : ℝ) : Prop where
  start : Start T c u
  old : ∀ r v, Exit T (classical.fit T) c u r v → Incumbent (classical.fit T)
  long : ∀ r v, Exit T (classical.fit T) c u r v →
    52.63 < v → 3.23 < v-r → v-r < 4.9 → BandBounds (classical.fit T) r v

theorem long_exclusion (hb : Best T h) (e : Exit T h c u r v)
    (h0 : Incumbent h) (ha : BandBounds h r v) : False := by
  have hh : onBand h r v 0 ≤ row 0.04 (R h) r v := by
    rw [hb.band_identity e.best 0]
    exact le_add_of_nonneg_right (off_nonneg h v)
  rcases le_total r 49.25 with h₁|h₁
  · linarith only [hh,ha.first h₁,row_ceiling e h0 h₁]
  rcases le_total r 49.35 with h₂|h₂
  · linarith only [hh,ha.second h₁ h₂,row_ceiling e h0 h₂]
  have hu := row_ceiling e h0 e.where_at.2.le
  rcases le_total (v-r) 4.15 with h₃|h₃
  · linarith only [hh,ha.third h₂ h₃,hu]
  rw [hb.band_identity e.best 0.125] at hu
  linarith only [ha.fourth h₂ h₃,ha.omitted h₂ h₃,hu]

theorem close_end (hm : Measurable T) (hb : Best T (classical.fit T))
    (hj : Outer T c u) : EndCell T c u := by
  refine ⟨hj.start.anchor,?_⟩
  rcases hj.start.alternative hb with h'|⟨r,v,e⟩
  · exact h'
  have ht := hj.old r v e
  obtain ⟨hv,hg,hk⟩ := long_only hm hj.start hb e ht
  exact False.elim (long_exclusion hb e ht (hj.long r v e hv hg hk))

theorem close_both {w : Fin 14 → ℝ} (ht : T ∈ classical.canonical)
    (hl : Outer (flipLaw T) (-(hi θ w 0)) a) (hr : Outer T (lo θ w 12) d) :
    EndCell (flipLaw T) (-(hi θ w 0)) a ∧ EndCell T (lo θ w 12) d := by
  have hb := best_of_canonical ht
  have hf := hb.flip
  rw [←reflect_fit classical ht.1.sig] at hf
  exact ⟨close_end (ht.1.sig.comp measurable_neg).neg hf hl,close_end ht.1.sig hb hr⟩

end Wits.Gaussian.V14.Inward.Reach
