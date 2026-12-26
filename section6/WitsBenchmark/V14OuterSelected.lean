/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterRay

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows
variable {T : ℝ → ℝ} {a s b B A r U d g : ℝ} {p : Parameters} {μ : Measure ℝ}

def Diameter (E : Set ℝ) (δ : ℝ) := ∀ x ∈ E, ∀ y ∈ E, x-y ≤ δ

theorem Diameter.band {E : Set ℝ} (h : Diameter E d) (hl : ∀ x ∈ E, g ≤ x) :
    ∃ v, g ≤ v ∧ ∀ x ∈ E, x ∈ Icc v (v+d) := by
  rcases E.eq_empty_or_nonempty with h₀|h₀
  · exact ⟨g,le_rfl,by simp [h₀]⟩
  have hb : BddBelow E := ⟨g,hl⟩
  refine ⟨sInf E,le_csInf h₀ hl,fun x hx => ⟨csInf_le hb hx,?_⟩⟩
  rw [←sub_le_iff_le_add]
  exact le_csInf h₀ (fun y hy => by linarith only [h x hx y hy])

def Core (μ : Measure ℝ) (T : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ᵐ y ∂μ, |T y-A| ≤ 0.57) ∧ ∃ E, Diameter E 0.42 ∧ ∀ᵐ y ∂μ, T y ∈ E

theorem Core.band (h : Core μ T A) :
    ∃ l h, (∀ᵐ y ∂μ, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧ A-0.57 ≤ l ∧ h ≤ A+0.57 := by
  obtain ⟨ha,E,hd,he⟩ := h
  let F := E ∩ Icc (A-0.57) (A+0.57)
  have ht : Diameter F 0.42 := fun x hx y hy => hd x hx.1 y hy.1
  obtain ⟨v,hv,hh⟩ := ht.band (g:=A-0.57) (fun _ hx => hx.2.1)
  refine ⟨v,min (v+0.42) (A+0.57),?_,by linarith only [min_le_left (v+0.42) (A+0.57)],hv,
    min_le_right _ _⟩
  filter_upwards [ha,he] with y hy hy'
  have hm := abs_le.mp hy
  have he' := hh (T y) ⟨hy',by constructor <;> linarith only [hm.1,hm.2]⟩
  exact ⟨he'.1,le_min he'.2 (by linarith only [hm.2])⟩

namespace Ray
variable (q : Ray p T a s b A)

def Last12 (U B : ℝ) : Prop :=
  EqOn T (fun _ => U) (Ioo b B) ∨
    (Diameter (T '' Ioo b B) 0.42 ∧ ∀ x ∈ Ioo b B, 7.35 ≤ T x-q.g q.z)

theorem last12 (he : q.Last12 U B) :
    ∃ l h, InBand T b B l h ∧ h-l ≤ 0.42 ∧ (U ≤ l ∨ 7.35 ≤ l-q.g q.z) := by
  rcases he with he|⟨hd,hg⟩
  · exact ⟨U,U,fun x hx => by rw [he hx];exact ⟨le_rfl,le_rfl⟩,
      by norm_num,Or.inl le_rfl⟩
  have hl : ∀ y ∈ T '' Ioo b B, 7.35+q.g q.z ≤ y := by
    rintro _ ⟨x,hx,rfl⟩
    linarith only [hg x hx]
  obtain ⟨v,hv,hh⟩ := hd.band hl
  exact ⟨v,v+0.42,fun x hx => hh _ ⟨x,hx,rfl⟩,by linarith,Or.inr (by linarith)⟩

def Last13 (U B : ℝ) : Prop :=
  EqOn T (fun _ => U) (Ioo b B) ∨
    (q.r = b ∧ q.z = b ∧ ∃ P h w, Remote.Policy p P h ∧ EqOn P q.g (Ioo s b) ∧
      Opt (p.k^2) (R h) b w ∧ 4.2 ≤ w-q.g b ∧ R h w < 0.22 ∧ InBand T b B w (w+0.52))

theorem last13 (he : q.Last13 U B) (hp : p.σ = 5) (hs : s ∈ Icc (31.47:ℝ) 32.47)
    (hb : b ∈ Icc (39.76:ℝ) 40.99) :
    ∃ l h, InBand T b B l h ∧ h-l ≤ 0.52 ∧ (U ≤ l ∨ Thirteen.TailGap p s b (l-q.g q.z)) := by
  rcases he with he|⟨hr,hz,P,h,w,ht,hq,ho,hd,hu,hw⟩
  · exact ⟨U,U,fun x hx => by rw [he hx];exact ⟨le_rfl,le_rfl⟩,
      by norm_num,Or.inl le_rfl⟩
  have hg := q.outward
  rw [hr] at hg
  have hi := (Gap.traces ht (by linarith only [hs.2,hb.1] : s < b) hg hq).2
  refine ⟨w,w+0.52,hw,by linarith,Or.inr ?_⟩
  rw [hz]
  exact Gap.jump hp ht hs hb hg hi ho hd hu

end Ray
end Rows

end Wits.Gaussian.V14.Outer
