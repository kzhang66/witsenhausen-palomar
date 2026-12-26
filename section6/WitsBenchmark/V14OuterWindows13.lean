/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterChain
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterCellLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen

def offsets : Cell → ℕ := ![0, 740, 1480, 2118, 2710, 3269, 3811, 4353, 4912, 5504, 6142, 6882, 7622]

theorem steps : ∀ k : Fin 12, offsets k.castSucc + adjacent k = offsets k.succ := by
  decide +kernel

theorem subsums : ∀ i j : Cell, i < j → offsets i + nominal i j ≤ offsets j ∧
    offsets i + nominal j i ≤ offsets j := by decide +kernel

theorem end_pairs : ∀ i j : Cell, last i j = true →
    (i = 0 ∧ j = 1) ∨ (i = 12 ∧ j = 11) := by decide +kernel

variable {c : Cut → ℝ} {p : Parameters} {B : Cell → Window} {U T : ℝ → ℝ}

theorem all_pairs {b : Cell → Bool} (ho : ∀ i, Ordered (B i))
    (ha : ∀ k : Fin 12, (B k.castSucc).right (B k.succ) (pick (adjacent k)))
    (hl : b 0 = true → (B 0).right (B 1) 7.80)
    (hr : b 12 = true → (B 11).right (B 12) 7.80)
    (i j : Cell) (hne : j ≠ i) :
    (B i).right (B j) ((design b).D i j) ∨ (B j).right (B i) ((design b).D i j) := by
  simp only [Input.D,design]
  split
  · next ht =>
    obtain ⟨he,hb⟩ := Bool.and_eq_true _ _ |>.mp ht
    rw [show pick 780 = 7.80 by norm_num [pick]]
    rcases end_pairs i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (hl hb)
    · exact Or.inr (hr hb)
  · rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inr (chain steps ho ha h (subsums _ _ h).2)
    · exact Or.inl (chain steps ho ha h (subsums _ _ h).1)

def terminal (p : Parameters) (c : Cut → ℝ) (B : Cell → Window) : Prop :=
    ((B 0).right (B 1) 7.80 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) ∧
    ((B 11).right (B 12) 7.80 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100)

theorem adaptive (hp : p.σ = 5) (hc : Cuts c) (hu : Measurable U) (hv : Measurable T)
    (hf : ∀ i, ∀ᵐ x ∂laws p c i, (B i).fits (U x) (T x))
    (hw : ∀ i, (B i).short ((design (fun _ => false)).W i))
    (ha : ∀ k : Fin 12, (B k.castSucc).right (B k.succ) (pick (adjacent k)))
    (hend : terminal p c B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let φ := fun a => fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (along U T a)
    DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      (1/2)*deriv (deriv φ) t ≥ 0.04*(∫ x in Icc (-49.4) 49.4, (T x-U x)^2 ∂p.source) := by
  classical
  let b : Cell → Bool := fun i => if i = 0 then decide ((B 0).right (B 1) 7.80)
    else decide ((B 11).right (B 12) 7.80)
  have hb₀ : b 0 = true ↔ (B 0).right (B 1) 7.80 := by simp [b]
  have hb₁ : b 12 = true ↔ (B 11).right (B 12) 7.80 := by simp [b]
  have hr : shortRatio p c b := by
    intro i j he hi
    rcases end_pairs i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hend.1.resolve_left (fun h => by have := hb₀.mpr h;simp [hi] at this)
    · exact hend.2.resolve_left (fun h => by have := hb₁.mpr h;simp [hi] at this)
  have ho (i : Cell) : Ordered (B i) := by
    have : NeZero (laws p c i) := ⟨positive hp hc i⟩
    obtain ⟨x,hx⟩ := (hf i).exists
    exact ⟨hx.1.1.trans hx.1.2,hx.2.1.trans hx.2.2⟩
  apply fold_along (B:=B) (by norm_num) _ (all_tables hp hc hr) ht
  refine ⟨?_,positive hp hc,hu,hv,hf,hw,?_,width b⟩
  · apply split_closed p c (fun i => by linarith [cell_length hc i])
    · have h := hc 0
      norm_num [coord,bottom,top] at h
      linarith
    · have h := hc (Fin.last 13)
      norm_num [coord,bottom,top,Fin.last] at h ⊢
      linarith
  · exact fun i j hj => ⟨floor b hj,all_pairs ho ha hb₀.mp hb₁.mp i j hj⟩

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
