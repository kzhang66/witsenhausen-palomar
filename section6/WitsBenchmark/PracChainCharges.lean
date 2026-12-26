/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainMiddleD_M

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

def money (d : ℤ) : ℝ := d/10^11

theorem money_add (d e : ℤ) : money (d+e) = money d+money e := by
  simp only [money,Int.cast_add,add_div]

theorem money_nat (d : ℕ) : money d = feeMass d := by
  rw [money,feeMass,Int.cast_natCast]

def partialError (S : Finset ℝ) (D : ℝ → ℝ) (z : ℝ) :=
  ∑ x ∈ S.filter (fun x => x ≤ z), D x

theorem error_first {D : ℝ → ℝ} (ha : a ∈ S) (hp : predC S a=none) :
    partialError S D a = D a := by
  have he : S.filter (fun y => y ≤ a)={a} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨h,k⟩ => le_antisymm k (starts_here.mp hp y h),by rintro rfl;exact ⟨ha,le_rfl⟩⟩
  rw [partialError,he,Finset.sum_singleton]

theorem error_next (hc : Consecutive S a z) (D : ℝ → ℝ) :
    partialError S D z = D z+partialError S D a := by
  have he : S.filter (fun x => x ≤ z)=insert z (S.filter (fun x => x ≤ a)) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hy,h⟩
      by_cases hh : y ≤ a
      · exact .inr ⟨hy,hh⟩
      exact .inl (le_antisymm h (hc.2.2.2 _ hy (not_le.mp hh)))
    rintro (rfl|⟨hy,h⟩)
    · exact ⟨hc.2.1,le_rfl⟩
    exact ⟨hy,h.trans hc.2.2.1.le⟩
  have hn : z ∉ S.filter (fun x => x ≤ a) := fun h => not_le.mpr hc.2.2.1 (Finset.mem_filter.mp h).2
  rw [partialError,partialError,he,Finset.sum_insert hn]

structure Payments (P : Program) (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (V : ℝ → Vertex)
    (D : ℝ → ℝ) : Prop where
  single : ∀ a ∈ S, money (P.price (V a))+inShare h a (V a)+outShare h a (V a) ≤
    siteBill S h t (occupied (V a))
  left : ∀ a ∈ S, predC S a=none → money (P.start (V a)) ≤
    siteBill S h t (untilFirst (V a))+inShare h a (V a)+D a
  next : ∀ a z, Consecutive S a z → money (P.between (V a) (V z)) ≤
    siteBill S h t (betweenSet (V a) (V z))+outShare h a (V a)+inShare h z (V z)+D z
  right : ∀ z ∈ S, succC S z=none → money (P.finish (V z)) ≤
    siteBill S h t (beyondLast (V z))+outShare h z (V z)
  vacant : S=∅ → money P.empty ≤ total Numbers.window scaled (quotes S h) t

end Wits.Gaussian.Local.Chain
