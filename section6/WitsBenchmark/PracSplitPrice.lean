/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRedSites
public import WitsBenchmark.PracRoundedDD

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
variable {r v u d : ℕ} {i j k l : ℤ}

theorem profile_rises (hr : r ≤ 35) : Monotone (profileInt r) := by
  intro u d h
  have ha : (r:ℝ) ≤ 35 := by exact_mod_cast hr
  have hb := (exact_floor hr u).1.trans
    (d_up (by linarith : (r:ℝ)/100 ≤ 0.35) (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ)≤25)))
  have hh := hb.trans_lt (exact_floor hr d).2
  rw [div_lt_div_iff_of_pos_right (by norm_num)] at hh
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem meet_prefix (hr : r ≤ 35) (hv : v ≤ 35)
    (hi : i ≤ k) (hk : k ≤ l) (hj : l ≤ j)
    (he : dUnit i r l ≤ dUnit j v l) : dUnit i r k ≤ dUnit j v k := by
  exact (profile_rises hr (show (k-i).natAbs ≤ (l-i).natAbs by omega)).trans
    (he.trans (profile_rises hv (show (l-j).natAbs ≤ (k-j).natAbs by omega)))

theorem cut_rule (hr : r ≤ 35) (hv : v ≤ 35) (hij : i < j) :
    ∃ k, i ≤ k ∧ k < j ∧ ∀ l ∈ Finset.Ioo i j, (l ≤ k ↔ dUnit i r l ≤ dUnit j v l) := by
  let S := (Finset.Ico i j).filter (fun d => d=i ∨ dUnit i r d ≤ dUnit j v d)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hij⟩,.inl rfl⟩
  let k := S.max' ⟨i,hi⟩
  have h0 : k ∈ S := Finset.max'_mem _ _
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h0
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp ha
  refine ⟨k,h1,h2,?_⟩
  intro l hl
  obtain ⟨h3,h4⟩ := Finset.mem_Ioo.mp hl
  constructor
  · intro hx
    rcases hb with h|h
    · omega
    exact meet_prefix hr hv h3.le hx h2.le h
  intro hx
  exact Finset.le_max' S l (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨h3.le,h4⟩,Or.inr hx⟩)

end Wits.Gaussian.Local.Table
