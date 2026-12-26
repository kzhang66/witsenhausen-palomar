/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCompare

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem ray_geometry (hx : y ∈ uIcc a x) :
    |y-a| ≤ |x-a| ∧ (a ≤ x → a ≤ y) ∧ (x ≤ a → y ≤ a) := by
  rw [mem_uIcc] at hx
  rcases hx with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact ⟨sub_le_sub_right h.2 _,fun _ => h.1,fun he => h.2.trans he⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
  exact ⟨neg_le_neg (sub_le_sub_right h.1 _),fun he => he.trans h.1,fun _ => h.2⟩

theorem opp_geometry (hx : x ∈ uIcc a z) (hy : y ∈ uIcc a x) : |x-z| ≤ |y-z| := by
  rw [mem_uIcc] at hx hy
  rcases hx with h|h
  · have hyx : y ≤ x := by rcases hy with h'|h' <;> linarith [h.1,h'.1,h'.2]
    rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (hyx.trans h.2))]
    exact neg_le_neg (sub_le_sub_right hyx _)
  have hyx : x ≤ y := by rcases hy with h'|h' <;> linarith [h.2,h'.1,h'.2]
  rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans hyx))]
  exact sub_le_sub_right hyx _

theorem guard_order (h : ℝ → ℝ) (hy : y ∈ uIcc a x) :
    restraint h a x ≤ restraint h a y := by
  obtain ⟨h0,h1,h2⟩ := ray_geometry hy
  rw [restraint]
  split
  next hh =>
    rw [restraint,if_pos]
    · have hp := pow_le_pow_left₀ (show 0 ≤ 5.2-|x-a| by linarith [hh.2.1])
        (sub_le_sub_left h0 5.2) 2
      exact min_le_min_left _ (by linarith)
    refine ⟨hh.1,h0.trans hh.2.1,?_⟩
    rcases hh.2.2 with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact .inl ⟨h1 hl,hr⟩
    exact .inr ⟨h2 hl,hr⟩
  exact (restraint_bounds h a y).1

theorem guard_local (hG : R h a < 0.16) (hx : |x-a| ≤ 3.45)
    (hu : ¬(R h a < 0.16 ∧ R h z < 0.16 ∧ |z-a| ≤ 8)) :
    restraint h z x = 0.35 := by
  rw [restraint,if_neg]
  intro hh
  apply hu
  have hi := abs_sub_le z x a
  rw [abs_sub_comm z x] at hi
  exact ⟨hG,hh.1,by linarith [hh.2.1]⟩

theorem spare_decreasing (hG : R h a < 0.16) (hx : |x-a| ≤ 3.45)
    (hy : y ∈ uIcc a x) (z : ℝ) : spare h a z x ≤ spare h a z y := by
  unfold spare
  split
  · exact le_rfl
  next hu =>
    rw [guard_local hG hx hu,max_eq_left (restraint_bounds h a x).1]
    exact (guard_order h hy).trans (le_max_left _ _)

end Wits.Gaussian.Local.Sites
