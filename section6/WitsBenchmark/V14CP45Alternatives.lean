/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45Trace_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 5800000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q u r : ℝ}

/-- No backwards box survives below tier 35, for any incoming length. -/
theorem reject_backwards {i j k : ℕ} (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hij : i < j) : 35 ≤ k := by
  refine le_of_not_gt ?_
  intro htier
  have hx := hh.vCell.2
  have hy := hh.dCell.2
  have h1 : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 by omega)
  have h2 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold floorD node at hy
  unfold floorV at hx
  have h := forward_of_low ht hk ho hc (by linarith only [hx,h1])
  linarith only [h,hy,h2]

/-- An expensive optimizer that is not last must pay at least 0.35.
The exact charge difference compares it with the true right trace. -/
theorem interior_charge (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (hne : u ≠ T (a+q)) :
    let f := R (p.fit T)
    u < T (a+q) ∧ 0.35 ≤ f u ∧
    f u - f (T (a+q)) = 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q)) := by
  have hh := (Saving.pair ht).2.2.2 (a+q)
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hh
  have he := (hc.chosen (T (a+q))).antisymm (hh.1 u)
  unfold Wits.row at he
  exact ⟨lt_of_le_of_ne (hh.2 _ hc.chosen) hne,
    le_of_not_gt (fun hv => hne (low_is_last ht hk ho hc hv).1.symm),by linarith only [he]⟩

/-- Exact trichotomy for an expensive witness. In the middle tier there is
no need to examine other candidate positions to identify the right trace. -/
theorem expensive_cases (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    let D := u-(a+q)
    D^2+1.25 < q^2 ∧
      ((u = T (a+q) ∧ f u < 0.35 ∧ 0 < D ∧ deriv f u < 0) ∨
       (0.35 ≤ f u ∧ D^2+3.25 < q^2 ∧
         (u = T (a+q) ∨ (u < T (a+q) ∧
           f u-f (T (a+q)) = 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q)))))) := by
  dsimp only
  refine ⟨by linarith only [hi.risk,hc.high,hv],?_⟩
  rcases lt_or_ge (R (p.fit T) u) 0.35 with h|h
  · have he := low_is_last ht hk ho hc h
    exact Or.inl ⟨he.1.symm,h,sub_pos.mpr (forward_of_low ht hk ho hc h),he.2.1⟩
  refine Or.inr ⟨h,by linarith only [hi.risk,hc.high,h],?_⟩
  by_cases he : u = T (a+q)
  · exact Or.inl he
  have h' := interior_charge ht hk ho hc he
  exact Or.inr ⟨h'.1,h'.2.2⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
