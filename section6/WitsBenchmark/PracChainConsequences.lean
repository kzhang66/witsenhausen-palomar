/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainS1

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

open Parameters
variable {T : ℝ → ℝ} {D : Vertex → ℤ}

theorem path_at_budget (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    ∃ t ∈ Ico (0:ℝ) 1, ∃ c, costs.program.Complete c ∧
      Traced S (R (p.fit T)) costs.program t c ∧ money c ≤ p.optimum+1/37500 := by
  obtain ⟨hi,hb⟩ := full_expectation ht hs hk hS
  let d := down (p.optimum+1/37500)
  by_contra! hno
  have he : ∀ᵐ t ∂uniform, money (d+1) ≤ fullCost S (p.fit T) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t hl
    obtain ⟨c,h1,h2,h3⟩ := all_path_charges ht hS hl
    have hh : d < c := by
      apply Int.floor_lt.mpr
      have hp := (lt_div_iff₀ (by norm_num : (0:ℝ)<10^11)).mp (hno t hl c h1 h2)
      rwa [mul_comm]
    exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (show d+1 ≤ c by omega))
      (by norm_num : (0:ℝ) ≤ 10^11)) h3
  have hh := (integral_mono_ae (integrable_const _) hi he).trans hb
  rw [integral_const,probReal_univ,one_smul,money,div_le_iff₀ (by norm_num),
    Int.cast_add,Int.cast_one,mul_comm] at hh
  exact (not_le.mpr (Int.lt_floor_add_one _)) hh

theorem path_from_parameters (hs : p.σ=5) (hk : p.k^2=0.04) :
    ∃ c, costs.program.Complete c ∧ money c ≤ p.optimum+1/37500 := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  obtain ⟨S,hS⟩ := center_set_exists ht
  obtain ⟨_,_,c,h1,_,h2⟩ := path_at_budget ht hs hk hS
  exact ⟨c,h1,h2⟩

theorem marks_from_S1 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) (hu : p.optimum ≤ 0.166922311)
    (hd : Tests costs.program D) :
    PriceData S (R (p.fit T)) (fun t => 10^11*fullCost S (p.fit T) t) := by
  apply price_data hd
  · intro t h
    obtain ⟨c,_,h1,h2⟩ := all_path_charges ht hS h
    exact ⟨_,h1,by change (c:ℝ) ≤ 10^11*fullCost S (p.fit T) t;rw [mul_comm];exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mp h2⟩
  obtain ⟨hi,hb⟩ := full_expectation ht hs hk hS
  apply budget_of_upper (hi.const_mul _) _ hu
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem central_from_S1 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hu : p.optimum ≤ 0.166922311) (hd : Tests costs.program D) :
    Located (R (p.fit T)) ∧
    (∀ a z, Neighbors (R (p.fit T)) a z → Meets a z 4 → SingleSwitch (R (p.fit T)) a z) ∧
    ∃ S, CompleteCenters S (R (p.fit T)) ∧
      ((coreSet S).card = 1 ∨ (coreSet S).card = 2) ∧
      (∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ R (p.fit T) a < 0.16) ∧
      (∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ R (p.fit T) z < 0.16) := by
  obtain ⟨S,hS⟩ := center_set_exists ht
  have hh := marks_from_S1 ht hs hk hS hu hd
  have hl := located hh hS (apart_actual ht)
  exact ⟨hl,fun _ _ => switch_localized ht hl,S,hS,count_central hh,first_left hh,first_right hh⟩

end Wits.Gaussian.Local.Chain
