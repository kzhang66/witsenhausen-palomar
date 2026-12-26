/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedSet

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

open Classical
variable {C : ℝ → ℝ} {S : Finset ℝ}

def coreSet (S : Finset ℝ) := S.filter (fun a => |a| ≤ 4)

theorem has_central (hn : PriceData S f C) : (coreSet S).Nonempty := by
  obtain ⟨a,z,h1,h2,h3⟩ := span_at (x:=0) hn (by norm_num)
  have h4 := (crosses_four hn.budget ⟨by linarith,by linarith⟩ (hn.inner _ _ h1)).2.2.2
  rcases le_total (-4) a with ha|ha
  · exact ⟨a,Finset.mem_filter.mpr ⟨h1.1,abs_le.mpr ⟨ha,by linarith⟩⟩⟩
  exact ⟨z,Finset.mem_filter.mpr ⟨h1.2.1,abs_le.mpr ⟨by linarith,by linarith⟩⟩⟩

theorem any_central_gap (hn : PriceData S f C) (ha : a ∈ coreSet S)
    (hz : z ∈ S) (haz : a < z) : 6.193 < z-a := by
  obtain ⟨ha',h0⟩ := Finset.mem_filter.mp ha
  obtain ⟨l,r,h1,h2,h3⟩ := span_at (x:=a) hn (h0.trans (by norm_num))
  have he : l=a := h2.eq_or_lt.resolve_right (fun h => not_le.mpr h3 (h1.2.2.2 a ha' h))
  subst l
  have hm : Meets a r 4 := ⟨(abs_le.mp h0).2,(abs_le.mp h0).1.trans h3.le⟩
  have hh := (crosses_four hn.budget hm (hn.inner _ _ h1)).2.2.1
  exact hh.trans_le (sub_le_sub (h1.2.2.2 z hz haz) le_rfl)

theorem count_central (hn : PriceData S f C) :
    (coreSet S).card=1 ∨ (coreSet S).card=2 := by
  have hp := Finset.card_pos.mpr (has_central hn)
  obtain ⟨l,r,h1,h2,h3⟩ := span_at (x:=0) hn (by norm_num)
  have hs : coreSet S ⊆ ({l,r} : Finset ℝ) := by
    intro a ha
    obtain ⟨ha',hv⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_insert,Finset.mem_singleton]
    rcases lt_trichotomy a l with h|h|h
    · linarith only [any_central_gap hn ha h1.1 h,(abs_le.mp hv).1,h2]
    · exact .inl h
    have hr := h1.2.2.2 a ha' h
    right
    apply le_antisymm _ hr
    by_contra! h4
    have hm : r ∈ coreSet S :=
      Finset.mem_filter.mpr ⟨h1.2.1,abs_le.mpr ⟨by linarith,hr.trans (abs_le.mp hv).2⟩⟩
    linarith only [any_central_gap hn hm ha' h4,(abs_le.mp hv).2,h3]
  have := (Finset.card_le_card hs).trans Finset.card_le_two
  omega

end Wits.Gaussian.Local.Marked
