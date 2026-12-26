/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck15
public import WitsBenchmark.V14SavingCaps

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open PacketEstimate Hard.Price
def Matches (n : ℕ) (a q d v : ℝ) :=
  let u := Hard.row n
  EntryGrid a q d v (Hard.I u) (Hard.J u) (Hard.D u) (Hard.V u)

theorem bounds {n : ℕ} (hn : n < 11963)
    (he : Geo.Exterior f T a b r) (hr : Regular f a l r) (hl : l ≤ a)
    (hc : Matches n a (r-a) (T r-r) (f (T r))) :
    jump n ≤ T r-leftSignal T r ∧ 3.5 ≤ jump n ∧ jump n ≤ 10.4 ∧
    base n ≤ r ∧ r ≤ right n ∧ 0 ≤ dlo n ∧ dlo n ≤ T r-r ∧
    T r-r ≤ dhi n ∧ dhi n ≤ 32 ∧ vlo n ≤ f (T r) ∧ f (T r) ≤ vhi n ∧
    0.025 ≤ testAt n ∧ testAt n ≤ 1 := by
  let u := Hard.row n
  change EntryGrid a (r-a) (T r-r) (f (T r)) (Hard.I u) (Hard.J u) (Hard.D u) (Hard.V u) at hc
  have hg := entry_jump he hr hl hc
  have hm := Hard.residual_inputs n hn
  obtain ⟨_,hd,hR,hG⟩ := hm
  have hb : (Hard.G u:ℝ)/20000 ≤ T r-leftSignal T r := by
    rw [hG]
    unfold gapMin at hg
    rw [mul_div_assoc]
    exact hg
  obtain ⟨ht,ht',h₁,h₂,h₃,_,_,h₄,_⟩ := through11963 n hn
  obtain ⟨hrs,hD,hD',hv⟩ := entry_source hc
  unfold leftGrid at hrs
  have h₅ : (gap u:ℝ)*2000 ≤ Hard.G u := by exact_mod_cast h₃
  have h₆ : (12000:ℝ)+500*bucket u ≤ Hard.R u := by exact_mod_cast h₄
  have h₇ : (53:ℝ) ≤ gap u := by exact_mod_cast h₁
  have h₈ : (gap u:ℝ) ≤ 62 := by exact_mod_cast h₂
  have h₉ : (18:ℝ) ≤ choice n := by exact_mod_cast ht
  have h₀ : (choice n:ℝ) ≤ 31 := by exact_mod_cast ht'
  unfold jump base right dlo dhi vlo vhi testAt
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hD',?_,hv.1,hv.2.le,?_,?_⟩
  · linarith only [h₅,hb]
  · linarith only [h₇]
  · linarith only [h₈]
  · linarith only [h₆,hR,hrs.1]
  · linarith only [hR,hrs.2]
  · linarith only [hd]
  · linarith only [hc.D_mem.1]
  · linarith only [hD]
  · linarith only [h₉]
  · linarith only [h₀]

end Wits.Gaussian.V14.Saving
