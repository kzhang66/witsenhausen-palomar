/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V14SavingNearArtificial_M
public import WitsBenchmark.V14GeoEffortBound
public import WitsBenchmark.V14GeoCrossOrder_M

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


open Saving Saving.Near
variable {c ρ : ℝ}

theorem cost_movement (hc : 0 ≤ c) (h₀ : c ≤ row 0.04 (R h) r v) (hs : 0 ≤ s) :
    cone c s ≤ row 0.04 (R h) (r+s) v := by
  let m := row 0.04 (R h) (r+s) v
  have hn : 0 ≤ m := add_nonneg (by positivity) (R_nn h _)
  have h₂ : 0.2*(v-r-s) ≤ sqrt m := by
    apply Real.le_sqrt_of_sq_le
    unfold m row
    linarith only [R_nn h v]
  have h₃ : sqrt c ≤ sqrt m+0.2*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hc,add_sq,Real.sq_sqrt hn]
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs
    unfold m row at *
    linarith only [h₀,h₄]
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (Real.sqrt_nonneg m) (sub_le_iff_le_add.mpr h₃)) 2) (Real.sq_sqrt hn).le

def coneMean (p : Parameters) (r c : ℝ) :=
  ∫ x, cone c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)

theorem cone_lower (ht : T ∈ p.canonical) (hc : 0 ≤ c)
    (he : ∀ v, c ≤ row 0.04 (R (p.fit T)) r v) :
    coneMean p r c ≤ ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  rw [coneMean,conditional_formula,conditional_formula]
  refine div_le_div_of_nonneg_right ?_ (tpos p _).le
  apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) (row_int ht.1 0.04).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hh := cost_movement hc (he (T x)) (sub_nonneg.mpr (le_of_lt hx))
  rwa [add_sub_cancel] at hh

def baseRisk (a ρ : ℝ) :=
  if 25 ≤ a then (0:ℝ) else if 0.20 ≤ ρ then 0.20 else if 0.16 ≤ ρ then 0.16 else 0

theorem goal_class (hρ : 0 ≤ ρ) :
    0 ≤ baseRisk a ρ ∧ baseRisk a ρ ≤ ρ ∧
    (goal a ρ,baseRisk a ρ) ∈ ({(4.55,0.20),(4.95,0.16),(5.45,0),(5.75,0)} : Set (ℝ × ℝ)) := by
  unfold goal baseRisk
  split_ifs
  · exact ⟨le_rfl,hρ,by simp⟩
  · exact ⟨by norm_num,by assumption,Set.mem_insert _ _⟩
  · exact ⟨by norm_num,by assumption,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  exact ⟨le_rfl,hρ,by simp⟩

theorem cone_cap (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q) :
    coneMean p (a+q) (baseRisk a (R (p.fit T) a)+0.032*q^2) ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)) := by
  have hm := (Remote.canonical_policy ht).opt
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hm
  have hg := goal_class (a:=a) (R_nn (p.fit T) a)
  apply cone_lower ht (add_nonneg hg.1 (by positivity))
  intro v
  have hh := ho.price q ⟨by linarith only [ho.lower],le_rfl⟩ _ (hm (a+q))
  exact (add_le_add hg.2.1 (le_refl _)).trans (hh.trans (hm _ v))


end Wits.Gaussian.V14.Geo.OuterTrial
