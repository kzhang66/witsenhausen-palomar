/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainSplit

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

theorem high_pair (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hd : 200 ≤ coord v-coord u) (hq : qualify h a z) :
    longFee u v ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  obtain ⟨L,l,h1⟩ := (label_info hu).2.1.mpr hq.1
  obtain ⟨r,U,h2⟩ := (label_info hv).2.1.mpr hq.2.1
  have hh := reserve_pair hp ht hu hv h1 h2 hq
  rw [if_neg (not_lt.mpr hd)] at hh
  have hh' (k : ℤ) (hk : k ∈ betweenSet u v) : 0.45 ≤ quotes S h k t :=
    (both_green hp ht hu hv h1 h2 hq.2.2.2.le hk).ge
  have ha := tail_high (U:=wingL u v) h1 (fun k hk => hh' k (Finset.mem_filter.mp hk).1)
  have hz := tail_high (U:=wingR u v) h2 (fun k hk => hh' k (Finset.mem_filter.mp hk).1)
  rw [longFee,← wing_split]
  linarith only [ha,hz,hh]

theorem long_paid (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (hd : 200 ≤ coord v-coord u) :
    longFee u v ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  by_cases hq : qualify h a z
  · exact high_pair hp ht hu hv hd hq
  have ha := tail_bill ht hu (local_left (accounted hc hb hh z).1 hp ht hu hv)
    (half_nonneg h a).2 (fun _ hk => Or.inl ⟨(along_block hu.1 hv.1 ht (Finset.mem_filter.mp hk).1).1.le,rfl⟩)
  have hz := tail_bill ht hv (local_right (accounted hc hb hh a).1 hp ht hu hv hd)
    (half_nonneg h z).1 (fun _ hk => Or.inr ⟨(along_block hu.1 hv.1 ht (Finset.mem_filter.mp hk).1).2.le,rfl⟩)
  rw [longFee,← wing_split,no_extra hp hq,outShare,inShare]
  linarith only [ha,hz]

theorem left_paid (ha : a ∈ S) (hp : predC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) :
    tailCost (untilFirst v) v ≤ siteBill S h t (untilFirst v)+inShare h a v+allowance S h a t := by
  rw [vanishes hp];simp only [add_zero]
  apply tail_bill ht hv (first_outlet ha hp ht hv) (half_nonneg h a).1
  intro k hk
  exact .inr ⟨((no_cross a ht).1 (by rw [← hv.1];exact (Finset.mem_Ico.mp hk).2.trans_le (surrounding v).2.1)).le,rfl⟩

theorem right_paid (ha : a ∈ S) (hp : succC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) :
    tailCost (beyondLast v) v ≤ siteBill S h t (beyondLast v)+outShare h a v := by
  apply tail_bill ht hv (last_outlet ha hp ht hv) (half_nonneg h a).2
  intro k hk
  exact .inl ⟨((no_cross a ht).2 (by rw [← hv.1];exact (surrounding v).2.2.1.trans_lt (Finset.mem_Ioc.mp hk).1)).le,rfl⟩

end Wits.Gaussian.Local.Chain
