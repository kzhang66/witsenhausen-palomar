/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSplitPrice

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

open Sites
variable {r v d : ℕ} {i j k l : ℤ}

theorem stops (hl : 16 ≤ r) (hr : r ≤ 35) (hd : 60 ≤ d) :
    35000000 ≤ profileInt r d := by
  have ha : (16:ℝ) ≤ r := by exact_mod_cast hl
  have hb : (60:ℝ) ≤ d := by exact_mod_cast hd
  have hh := (d_far (by linarith : 0.16 ≤ (r:ℝ)/100)
    (by linarith : 2.4 ≤ (d:ℝ)/25)).trans (exact_floor hr d).2
  have hu : (35000000:ℝ) < (profileInt r d:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hu)

theorem low_stop (hl : 16 ≤ r) (hr : r ≤ 35) (hd : 60 ≤ (l-i).natAbs) :
    lowNat i r l = Route.pay (pointMass l) 35000000 := by
  rw [lowNat,dUnit,min_eq_right (stops hl hr hd)]

theorem d_intervals (hl : 16 ≤ r) (hr : r ≤ 35) (hu : 16 ≤ v) (hv : v ≤ 35)
    (hij : 200 ≤ j-i) :
    lowNat i r l = Route.pay (pointMass l) 35000000 ∨
    lowNat j v l = Route.pay (pointMass l) 35000000 := by
  by_cases hk : 60 ≤ (l-i).natAbs
  · exact Or.inl (low_stop hl hr hk)
  exact Or.inr (low_stop hu hv (by omega))

def splitCost (i j k : ℤ) (r v : ℕ) :=
  (∑ l ∈ Finset.Ioc i k, lowNat i r l) + (∑ l ∈ Finset.Ioo k j, lowNat j v l)

theorem low_le {l : ℤ} (h : dUnit i r l ≤ dUnit j v l) : lowNat i r l ≤ lowNat j v l :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min h le_rfl))

theorem dd_payment (hi : i ≤ k) (hj : k < j)
    (hk : ∀ l ∈ Finset.Ioo i j, l ≤ k ↔ dUnit i r l ≤ dUnit j v l) :
    splitCost i j k r v = ∑ l ∈ Finset.Ioo i j, min (lowNat i r l) (lowNat j v l) := by
  have hu : Finset.Ioo i j = Finset.Ioc i k ∪ Finset.Ioo k j := by
    ext l;rw [Finset.mem_Ioo,Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ioo];omega
  have hd : Disjoint (Finset.Ioc i k) (Finset.Ioo k j) := by
    rw [Finset.disjoint_left];intro l hl hm
    rw [Finset.mem_Ioc] at hl
    rw [Finset.mem_Ioo] at hm
    omega
  rw [splitCost,hu,Finset.sum_union hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hl
    exact (min_eq_left (low_le ((hk _ (Finset.mem_Ioo.mpr ⟨h1,h2.trans_lt hj⟩)).mp h2))).symm
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hl
  have hh := (hk _ (Finset.mem_Ioo.mpr ⟨hi.trans_lt h1,h2⟩)).not.mp (not_le.mpr h1)
  exact (min_eq_right (low_le (le_of_not_ge hh))).symm

theorem both_red (hr : r ≤ 35) (hv : v ≤ 35) (i j l : ℤ) :
    feeMass (min (lowNat i r l) (lowNat j v l)) ≤
      cash l * min (mixed0 (red i r) l) (mixed0 (red j v) l) := by
  rw [min_mass]
  rcases le_total (mixed0 (red i r) l) (mixed0 (red j v) l) with h|h
  · rw [min_eq_left h];exact (min_le_left _ _).trans (low_red hr i l)
  rw [min_eq_right h];exact (min_le_right _ _).trans (low_red hv j l)

theorem pay_split (hr : r ≤ 35) (hv : v ≤ 35) (hij : i < j) :
    ∃ k, i ≤ k ∧ k < j ∧ (∀ l ∈ Finset.Ioo i j, (l ≤ k ↔ dUnit i r l ≤ dUnit j v l)) ∧
      feeMass (splitCost i j k r v) ≤
        budget (Finset.Ioo i j) cash (fun l => min (mixed0 (red i r) l) (mixed0 (red j v) l)) := by
  obtain ⟨k,hi,hj,hk⟩ := cut_rule hr hv hij
  refine ⟨k,hi,hj,hk,?_⟩
  rw [dd_payment hi hj hk,cash_sum]
  exact Finset.sum_le_sum fun l _ => both_red hr hv i j l

end Wits.Gaussian.Local.Table
