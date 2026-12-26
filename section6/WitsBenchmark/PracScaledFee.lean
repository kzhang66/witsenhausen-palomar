/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSlopes

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s i : ℕ} {l : List ℕ}

def Accurate (s : ℕ) (l : List ℕ) := ∀ i, i ≤ 256 → ordinateRow l i ≤ (gridInt s i : ℝ)

theorem accurate_origin (s : ℕ) (l : List ℕ) : ordinateRow l 0 ≤ (gridInt s 0:ℝ) := by
  rw [ordinateRow,entry];simp

theorem lower_nodes (ha : Accurate s l) (hi : i < 256) (hw : w ∈ Icc (0:ℝ) 1) (hm : 0 ≤ m) :
    (m*((1-w)*ordinateRow l i+w*ordinateRow l (i+1)) / 10^8)/10^11 ≤
      blend s i w (m/10^11) := by
  rw [blend]
  have h1 := mul_le_mul_of_nonneg_left (ha i hi.le) (sub_nonneg.mpr hw.2)
  have h2 := mul_le_mul_of_nonneg_left (ha (i+1) hi) hw.1
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm]

theorem pay_bound (ha : Accurate s l) (hm : 0 < m) (hn : n ≤ m) (hf : Fits i m (65536*n)) :
    (Price (ordinateRow l) i m n:ℝ)/10^11 ≤ blend s i (frac i m n) (m/10^11) := by
  rw [Price,max_eq_left hn,min_eq_right hn,frac_cost _ _ hm]
  exact (div_le_div_of_nonneg_right (Int.floor_le _) (by norm_num : (0:ℝ) ≤ 10^11)).trans
    (lower_nodes ha hf.1 (frac_mem hf hm) hm.le)

variable {p q : ℕ}

theorem payment_bound (ha : Accurate s l) (hc : checked l = true) (hp : q ≤ p) (hq : 0 < q)
    (h1 : (p:ℝ)/10^11 ≤ a) (h2 : (q:ℝ)/10^11 ≤ b) :
    ∃ w k, (payment l p q:ℝ)/10^11 ≤ blend s (band p q) w k ∧ VertexMix a b (band p q) w k := by
  have hm : 0 < (p:ℝ) := by exact_mod_cast hq.trans_le hp
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : (payment l p q:ℝ)=(Price (ordinateRow l) (band p q) p q:ℝ) := by
    rw [← charge_price hc hp];norm_cast
  rw [ht]
  exact ⟨_,_,pay_bound ha hm (by exact_mod_cast hp) (band_fits hp),
    same_units _ hm hn (band_fits hp) h1 h2⟩

end Wits.Gaussian.Local.Table
