/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterAmount
public import WitsBenchmark.V14SavingOuterChecks0_M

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

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

open Saving.Near
variable {i j : ℕ}

theorem pt_start (i : ℕ) : pt (start i) = centerLo i := by
  simp only [pt,start,centerLo,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem pt_high (i : ℕ) : pt (start i+250) = centerHi i := by
  rw [sum_val,pt_start,centerHi,show pt 250=0.25 by norm_num [pt]]

theorem pt_length (A : ℕ) : pt (length A) = maxLength (pt A) := by
  have he (n : ℕ) : A ≤ 1000*n ↔ pt A ≤ n := by
    have hh : A ≤ 1000*n ↔ (A:ℝ) ≤ (1000:ℝ)*n := by norm_cast
    rw [hh,pt,div_le_iff₀ (by norm_num),mul_comm (n:ℝ)]
  have h₁ : A ≤ 20000 ↔ pt A ≤ 20 := by simpa using he 20
  have h₂ : A ≤ 26000 ↔ pt A ≤ 26 := by simpa using he 26
  have h₃ : A ≤ 34000 ↔ pt A ≤ 34 := by simpa using he 34
  simp only [length,maxLength,h₁,h₂,h₃]
  split_ifs <;> norm_num [pt]

theorem pt_trial (i j : ℕ) : b0 (pt (start i+250)) (pt (level j)) 0 = pt (trial i j) := by
  rw [pt_high,b0,centerHi,centerLo,trial,level]
  split_ifs <;> simp only [pt,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] <;> ring

theorem table_covered (hi : i < 124) (hr : Regime i q d) :
    ∃ j, tested i j ∧ q=pt (level j) ∧ 0 ≤ pt (high j) ∧ pt (high j) ≤ d := by
  unfold Regime at hr
  split at hr
  next h =>
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨0,verify0 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
    · refine ⟨1,verify1 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
    · refine ⟨2,verify2 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
  next h =>
    rcases hr with ⟨rfl,rfl⟩
    have hh : tested (i-60+60) 3 := verify3 ⟨i-60,by omega⟩
    rw [Nat.sub_add_cancel (by omega)] at hh
    refine ⟨3,hh,?_⟩;norm_num [pt,level,high]

theorem all_cuts (hp : p.σ=5) : CutTests p := by
  intro i hi q d hr
  obtain ⟨j,hc,rfl,hn,hd⟩ := table_covered hi hr
  have hh := certified_cell hp hc (pt_trial i j)
  rw [pt_length,pt_high,pt_start] at hh
  apply hh.trans_le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←trial_left hp _ hn,←trial_left hp _ (hn.trans hd)]
  apply cond_le (left_integrable _ _ _) (left_integrable _ _ _)
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hd _) le_rfl) _

theorem limit_verified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    LimitTest T (R (p.fit T)) a := cut_limit ht hk hp hi ha (all_cuts hp)

theorem exit_verified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q :=
  forced_exit ht hk hp hi ha (all_cuts hp)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
