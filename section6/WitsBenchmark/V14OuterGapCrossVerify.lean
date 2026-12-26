/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossNode
public import WitsBenchmark.V14OuterGapCrossC8_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s d v : ℝ} {R D M L U A B j k n c : ℕ} {T : ℝ → ℝ}

theorem leaf (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : s ∈ Icc (tick L) (tick U))
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    (hw : valid R D M A B L U c k n = true) :
    upper s (tick D) d + (M:ℝ)/10000 < Wits.Gaussian.R (post (p.source.map T)) v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,h₁⟩,h₂⟩,hn⟩,hj⟩,hi⟩ := hw
  have he := integer_bound (h₁.trans h₂) hi
  refine (add_le_add (upper_bound hd ht.2 D) le_rfl).trans_lt
    (he.trans_le (sum_cost h ?_))
  intro i h'
  have hh := Nat.mul_le_mul_right k (show i ≤ n-1 by omega)
  exact node hp hs hr hx ht.1 h hd ha hb (by omega) k

theorem full (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : s ∈ Icc (tick L) (tick U))
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    {t : Tree} (hw : verify R D M A B L U t = true) :
    upper s (tick D) d + (M:ℝ)/10000 < Wits.Gaussian.R (post (p.source.map T)) v := by
  induction t generalizing L U A B with
  | leaf c k n => exact leaf hp hs hr hx ht h hd hw
  | splitA m left right ih ik =>
    rw [verify,Bool.and_eq_true] at hw
    rcases le_total d (tick m) with he|he
    · exact ih ht ⟨hd.1,he⟩ hw.1
    · exact ik ht ⟨he,hd.2⟩ hw.2
  | splitL m left right ih ik =>
    rw [verify,Bool.and_eq_true] at hw
    rcases le_total s (tick m) with he|he
    · exact ih ⟨ht.1,he⟩ hd hw.1
    · exact ik ⟨he,ht.2⟩ hd hw.2

end Cross
end Gap

end Wits.Gaussian.V14.Outer
