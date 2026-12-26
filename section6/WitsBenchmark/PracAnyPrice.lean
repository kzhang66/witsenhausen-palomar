/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPrepared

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

open Route Sites
variable {s : ℕ} {p q : ℕ}

theorem formula_bound (hs : 88 ≤ s) (hS : s ≤ 200) (hp : q ≤ p) (hq : 0 < q)
    (h1 : (p:ℝ)/10^11 ≤ a) (h2 : (q:ℝ)/10^11 ≤ b) :
    ∃ w k, (payment (tableList s) p q:ℝ)/10^11 ≤ blend s (band p q) w k ∧
      VertexMix a b (band p q) w k := by
  have hm : 0 < (p:ℝ) := by exact_mod_cast hq.trans_le hp
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : (payment (tableList s) p q:ℝ)=(Price (ordinateRow (tableList s)) (band p q) p q:ℝ) := by
    rw [← bill_formula _ hp];norm_cast
  rw [ht]
  exact ⟨_,_,Table.pay_bound (accurate_all hs hS) hm (by exact_mod_cast hp) (band_fits hp),
    same_units _ hm hn (band_fits hp) h1 h2⟩

def due (s p q : ℕ) := (Route.charge (tableList s) p q:ℝ)/10^11

theorem due_payable (hs : 88 ≤ s) (hS : s ≤ 200)
    (h1 : (p:ℝ)/10^11 ≤ m) (h2 : (q:ℝ)/10^11 ≤ n) :
    Payable s m n (due s p q) := by
  rw [due,Route.charge]
  rcases le_total q p with h|h
  · rw [max_eq_left h,min_eq_right h]
    rcases Nat.eq_zero_or_pos q with hq|hq
    · left;rw [payment,if_pos hq,Nat.cast_zero,zero_div]
    obtain ⟨w,k,hu,hv⟩ := formula_bound hs hS h hq h1 h2
    exact Or.inr ⟨_,_,_,hu,Or.inl hv⟩
  rw [max_eq_right h,min_eq_left h]
  rcases Nat.eq_zero_or_pos p with hp|hp
  · left;rw [payment,if_pos hp,Nat.cast_zero,zero_div]
  obtain ⟨w,k,hu,hv⟩ := formula_bound hs hS h hp h2 h1
  exact Or.inr ⟨_,_,_,hu,Or.inr hv⟩

theorem due_increases (s : ℕ) {x y : ℕ} (hx : p ≤ x) (hy : q ≤ y) :
    due s p q ≤ due s x y := by
  have mono {p q x y : ℕ} (h1 : q ≤ p) (h2 : y ≤ x) (h3 : p ≤ x) (h4 : q ≤ y) :
      payment (tableList s) p q ≤ payment (tableList s) x y := by
    rw [← Int.ofNat_le,bill_formula _ h1,bill_formula _ h2]
    apply price_mono (prepared_good s) _ _ (by exact_mod_cast h3) (by exact_mod_cast h4)
    · have hh : (q:ℝ) ≤ p := by exact_mod_cast h1
      rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
    have hh : (y:ℝ) ≤ x := by exact_mod_cast h2
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (mono min_le_max min_le_max (max_le_max hx hy) (min_le_min hx hy))) (by norm_num : (0:ℝ)≤10^11)

end Wits.Gaussian.Local.Table
