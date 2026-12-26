/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPayCode

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {I J X Y : ℕ}

theorem box_debit (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) :
    tableBase*testDebit p X Y ≤ ((boxStage i j I J + boxCode i j I J:ℕ):ℝ) := by
  have hv := box_upper hp hQ hs h hx hy
  rw [show (100:ℝ)*prec = tableBase by rw [tableBase,Nat.cast_mul,Nat.cast_ofNat],
    le_div_iff₀ tableBase_pos,mul_comm] at hv
  rw [testDebit,mul_add,Nat.cast_add]
  exact add_le_add (box_effort hp hQ h hx hy) hv

theorem box_from_digits (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (ht : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n)
    (hm : (m:ℝ) = tableBase*(x+0.0001))
    (hc : m+(boxStage i j I J + boxCode i j I J) ≤ boxMoney i j I J F) :
    x ≤ tableDelta p X Y f 0 := by
  have hu := box_debit hp hQ hs h hx hy
  have hv := box_total hp hQ h hx hy ht
  have he : (m:ℝ) + ((boxStage i j I J+boxCode i j I J:ℕ):ℝ) ≤ boxMoney i j I J F := by
    exact_mod_cast hc
  apply le_of_mul_le_mul_left _ tableBase_pos
  unfold tableDelta
  linarith only [hv,he,hu,hm]

theorem sector_far (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hx : X ∈ Icc (iL k) (iH k)) (hy : Y ∈ Icc (jL k) (jH k))
    (ht : regionTest k = true) (hc : regionPay k = true) :
    0.0150 ≤ tableDelta p X Y (farValues Y) 0 := by
  rw [regionTest,decide_eq_true_eq] at ht
  dsimp only [regionPay] at hc
  rw [decide_eq_true_eq,← ht] at hc
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  have h : Sector (iL k) (jL k) (iH k) (jH k) :=
    ⟨h1,h3,h2,h4,hx.1.trans hx.2,hy.1.trans hy.2⟩
  exact box_from_digits hp hQ hs h hx hy (fun n _ => box_far hy.2 n)
    (by norm_num [tableBase,prec]) h5

end Wits.Gaussian.V14.Geo
