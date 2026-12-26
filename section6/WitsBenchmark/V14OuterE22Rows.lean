/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Region

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ I : ℝ} {c : Cut → ℝ} {u : Bool → ℝ}

def lastError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (alt : Bool) (z : ℝ) :=
  Real.sqrt (∫ x in Ioc (position alt c) z, (orient alt T x-edge alt θ x)^2 ∂p.source)

namespace Region
variable (b : Region p T h θ I c u)
include b

theorem first_comparison (hg : gramBound p T θ c 47) :
    |θ-phase| < 1.76e-7 ∧ (∀ i, |diffcut c θ i| < 0.00965) ∧ |rowError p T θ c 47| < 6.63e-10 ∧
    ∀ alt, position alt c ∈ Ioo (40.36:ℝ) 40.382 ∧ lastError p T θ c alt 47 < 8.7e-10 ∧
      44.40 < u alt ∧ ∀ x ∈ Ioc (position alt c) 48.5, orient alt T x-u alt ∈ Ico (0:ℝ) 0.5 := by
  have hw (alt : Bool) : orient alt T 47-u alt < 0.5 :=
    (first_stop (b.terminal alt).1 b.cost (b.terminal alt).2.1.le
      ⟨by linarith only [(b.side alt).endcut.2],le_rfl⟩).2
  obtain ⟨hh,ha⟩ := b.end_budget le_rfl hw (d:=13.6) (fun _ => Or.inl ⟨rfl,rfl⟩) hg
  obtain ⟨hθ,hd,hh'⟩ := initial b.scale b.phaseBound (drop_term b.baseline hh)
  refine ⟨hθ,hd,hh',fun alt => ?_⟩
  have hpos := (offsets (fun i => (hd i).le) alt).1
  have hc := cut_first alt hθ.le hpos
  have he : lastError p T θ c alt 47 < 8.7e-10 :=
    (norm_transfer b.scale (b.phaseBound.trans (by norm_num)) b.moved ha (b.ray alt) alt
      hc.1.le (by norm_num : (47:ℝ) < 49.4) (terminal_kept T alt
        (by linarith only [hc.1]) (by norm_num)) (fun i => (hd i).le) hh'.le).trans_lt (by norm_num)
  exact ⟨hc,he,to_second (b.terminal alt).1 b.cost (b.terminal alt).2.1.le alt hθ.le hpos
    (Real.sqrt_le_iff.mp he.le).2⟩

theorem second_comparison (hg : gramBound p T θ c 47) (hg' : gramBound p T θ c 48.5) :
    |θ-phase| < 3.45e-8 ∧ (∀ i, |diffcut c θ i| < 0.00189) ∧ |rowError p T θ c 48.5| < 1.30e-10 ∧
    V p θ c < 8.35e-11 ∧ |rowError p T θ c 48.5|+2.8*V p θ c < 3.65e-10 ∧
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T 48.5) h ∧
    ∀ alt, lastError p T θ c alt 48.5 < 1.70e-10 ∧ position alt c ∈ Ioo (40.369:ℝ) 40.382 ∧
      u alt ∈ Ioo (44.49:ℝ) 44.66 ∧ ∀ x ∈ Ioc (position alt c) 48.5,
        orient alt T x ∈ Ioo (44.49:ℝ) 45.20 := by
  have hf := (b.first_comparison hg).2.2.2
  have hw (alt : Bool) : orient alt T 48.5-u alt < 0.5 :=
    ((hf alt).2.2.2 _ ⟨by linarith only [(hf alt).1.2],le_rfl⟩).2
  obtain ⟨hh,ha⟩ := b.end_budget (by norm_num) hw (d:=11.2)
    (fun alt => Or.inr ⟨rfl,by linarith only [(hf alt).2.2.1],rfl⟩) hg'
  obtain ⟨hθ,hd,hh',hv,hin⟩ := final b.scale b.phaseBound (drop_term b.baseline hh)
  refine ⟨hθ,hd,hh',hv,hin,ha,fun alt => ?_⟩
  have hpos := (offsets (fun i => (hd i).le) alt).1
  have hc := cut_second alt hθ.le hpos
  have he : lastError p T θ c alt 48.5 < 1.70e-10 :=
    (norm_transfer b.scale (b.phaseBound.trans (by norm_num)) b.moved ha (b.ray alt) alt
      (by linarith only [hc.1]) (by norm_num : (48.5:ℝ) < 49.4) (terminal_kept T alt
        (by linarith only [hc.1]) (by norm_num)) (fun i => (hd i).le) hh'.le).trans_lt (by norm_num)
  exact ⟨he,conclusion (b.terminal alt).1 b.cost (b.terminal alt).2.1.le alt hθ.le hpos
    (Real.sqrt_le_iff.mp he.le).2⟩
end Region
end Debit

end Wits.Gaussian.V14.Outer
