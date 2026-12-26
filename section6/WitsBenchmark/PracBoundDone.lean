/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundBundle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {ρ L : ℝ}
theorem rectangles_checked (hb : LocalBox ρ L) : LocalChecks ρ L := by
  constructor
  · intro d hd
    apply certify_curve hb region0
    norm_num [num];constructor <;> linarith only [hd.1,hd.2.le]
  intro d hd
  by_cases hu : 0.90 ≤ d
  · obtain ⟨μ,ℓ,θ,c,ht,hs⟩ := certify_shift hb (by decide : 4 ≠ 0) region4
      (d:=d) (by norm_num [num];constructor <;> linarith only [hu,hd.2])
    exact ⟨μ,ℓ,θ,c,ht,fun h => (not_lt.mpr hu h).elim,fun _ => hs⟩
  have hu' := lt_of_not_ge hu
  rcases le_total d 0.54 with hh|hh
  · obtain ⟨μ,ℓ,θ,c,ht,hs⟩ := certify_shift hb (by decide : 1 ≠ 0) region1
      (d:=d) (by norm_num [num];constructor <;> linarith only [hd.1,hh])
    rw [need] at hs
    refine ⟨μ,ℓ,θ,c,ht,fun _ => lt_of_le_of_lt ?_ hs,fun h => (hu h).elim⟩
    apply max_le (by linarith only [hd.1])
    apply le_trans (min_le_right _ _)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rcases le_total d 0.60 with ht|ht
  · obtain ⟨μ,ℓ,θ,c,hq,hs⟩ := certify_shift hb (by decide : 2 ≠ 0) region2
      (d:=d) (by norm_num [num];constructor <;> linarith only [hh,ht])
    rw [need] at hs
    exact ⟨μ,ℓ,θ,c,hq,fun _ =>
      lt_of_le_of_lt (max_le (by linarith only [ht]) (min_le_left _ _)) hs,fun h => (hu h).elim⟩
  obtain ⟨μ,ℓ,θ,c,hq,hs⟩ := certify_shift hb (by decide : 3 ≠ 0) region3
    (d:=d) (by norm_num [num];constructor <;> linarith only [ht,hu'.le])
  rw [need] at hs
  exact ⟨μ,ℓ,θ,c,hq,fun _ =>
    lt_of_le_of_lt (max_le le_rfl (le_trans (min_le_left _ _) (by linarith only [ht]))) hs,
    fun h => (hu h).elim⟩

open Parameters
theorem three_rectangles {T : ℝ → ℝ} {p : Parameters} (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) :
    NearConclusion (R (p.fit T)) a L :=
  lemma_S4_6_boxes ht ha hr hb (rectangles_checked hb)

end Wits.Gaussian.Local.Low.Probe
