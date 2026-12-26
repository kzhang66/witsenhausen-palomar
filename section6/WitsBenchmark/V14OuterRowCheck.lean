/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDiscreteRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
namespace Rows
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Input ι} {p : ι → ℝ} {i : ι}

theorem upper {z b : ℕ} {x y : ℝ} (ht : A.safe i = true) (hc : Covers A p i)
    (hz : z ≤ 230) (hb : A.O z i ≤ b) (he : pick z = x) (hy : (b:ℝ)/(units:ℝ) ≤ y) :
    odds p A.D A.W x i ≤ y := by
  rw [←he]
  exact (od_bound ht hc hz).trans
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)).trans hy)

def Input.acceptNarrow (A : Input ι) (i : ι) : Prop :=
  A.O 140 i ≤ 600000000 ∧
  A.O 165 i ≤ 3500000000 ∧
  A.O 170 i ≤ 5000000000 ∧
  A.O 175 i ≤ 7200000000 ∧
  A.O 180 i ≤ 10600000000 ∧
  A.O 185 i ≤ 15600000000 ∧
  A.O 190 i ≤ 22900000000 ∧
  A.O 195 i ≤ 33800000000 ∧
  A.O 200 i ≤ 49800000000 ∧
  A.O 210 i ≤ 108200000000 ∧
  A.O 220 i ≤ 235300000000 ∧
  A.O 230 i ≤ 511600000000

theorem fromNarrow (ht : A.safe i = true) (hc : Covers A p i) (ho : A.acceptNarrow i) :
    Narrow.Columns p A.D A.W i := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := ho
  exact ⟨upper ht hc (by decide) h0 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h1 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h2 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h3 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h4 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h5 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h6 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h7 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h8 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h9 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h10 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h11 (by norm_num [pick]) (by norm_num [units])⟩

def Input.acceptWide (A : Input ι) (i : ι) : Prop :=
  A.O 140 i ≤ 271000000 ∧
  A.O 165 i ≤ 1953000000 ∧
  A.O 170 i ≤ 2901000000 ∧
  A.O 175 i ≤ 4310000000 ∧
  A.O 180 i ≤ 6404000000 ∧
  A.O 185 i ≤ 9515000000 ∧
  A.O 190 i ≤ 14137000000 ∧
  A.O 195 i ≤ 21005000000 ∧
  A.O 200 i ≤ 31210000000 ∧
  A.O 210 i ≤ 68904000000 ∧
  A.O 220 i ≤ 152124000000 ∧
  A.O 230 i ≤ 335859000000

theorem fromWide (ht : A.safe i = true) (hc : Covers A p i) (ho : A.acceptWide i) :
    Wide.Columns p A.D A.W i := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := ho
  exact ⟨upper ht hc (by decide) h0 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h1 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h2 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h3 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h4 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h5 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h6 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h7 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h8 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h9 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h10 (by norm_num [pick]) (by norm_num [units]),
    upper ht hc (by decide) h11 (by norm_num [pick]) (by norm_num [units])⟩

def Input.passed (A : Input ι) (i : ι) : Prop :=
  A.safe i = true ∧ A.H 140 i ≤ 84*units ∧ A.H 165 i ≤ 310*units ∧
  (A.w i = 42 → A.acceptNarrow i) ∧ (A.w i = 52 → A.acceptWide i)

instance (A : Input ι) (i : ι) : Decidable (A.passed i) := by
  unfold Input.passed Input.acceptNarrow Input.acceptWide
  infer_instance

theorem to_table (hc : Covers A p i) (hs : A.passed i) : Table p A.D A.W i := by
  obtain ⟨ht,h₀,h₁,h₂,h₃⟩ := hs
  constructor
  · have he := height_bound ht hc (z:=140) (by decide)
    rw [show pick 140 = 1.4 by norm_num [pick]] at he
    exact he.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀)
      (by positivity)).trans (by norm_num [units]))
  · have he := height_bound ht hc (z:=165) (by decide)
    rw [show pick 165 = 1.65 by norm_num [pick]] at he
    exact he.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁)
      (by positivity)).trans (by norm_num [units]))
  · intro hw
    unfold Input.W pick at hw
    exact fromNarrow ht hc (h₂ (Nat.cast_injective (R:=ℝ) (by push_cast;linarith)))
  · intro hw
    unfold Input.W pick at hw
    exact fromWide ht hc (h₃ (Nat.cast_injective (R:=ℝ) (by push_cast;linarith)))

end Rows

end Wits.Gaussian.V14.Outer
