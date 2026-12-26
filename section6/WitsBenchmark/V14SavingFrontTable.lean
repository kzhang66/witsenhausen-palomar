/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontObservations

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
def testDebit (p : Parameters) (i j : ℝ) :=
  let v := sendTo i j
  0.04*(rightEffort p (rLeft i j) (v-(j+1)/40)+leftEffort p (rRight i j) (v-j/40)) +
    obsTable p ((i+1)/10) ((j+1)/40) v

def tableDelta (p : Parameters) (i j : ℝ) (q : ℕ → ℝ) (gain : ℝ) :=
  lowerTable p (rLeft i j) (rRight i j) q + gain - testDebit p i j

theorem table_upper (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hw : Saving.Front.Window T a (r-a))
    (hi : aCell a i) (hj : j ∈ Icc (60:ℝ) 167) (hr : 40*(r-a) ∈ Icc j (j+1))
    {q : ℕ → ℝ} (hq : ∀ n ≤ 80, q n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)))
    (hl : l ≤ Packet.L p.source (Iic r) T (p.fit T)) :
    tableDelta p i j q l ≤ margin p T r (testSignal a i j) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hi
  obtain ⟨h5,h6⟩ := hj
  obtain ⟨h7,h8⟩ := hr
  have hA : a ∈ Icc (4:ℝ) 11.4 := by constructor <;> linarith
  have hu : a ≤ (i+1)/10 := by linarith
  have hQ : (j+1)/40 ≤ 4.2 := by linarith
  have hq' : r-a ∈ Icc (j/40) ((j+1)/40) := by constructor <;> linarith
  have hv : sendTo i j ∈ Icc (6.19:ℝ) 7.4 ∧ 0 < sendTo i j-(j+1)/40 :=
    offset_le (by constructor <;> linarith) (by constructor <;> linarith)
  have hR : r ∈ Icc (rLeft i j) (rRight i j) := by
    unfold rLeft rRight
    constructor <;> linarith
  have hz := source_table ht hp (by rw [hk];norm_num) hR (by constructor <;> linarith) hq
  have he := trial_upper hp hR hq' (sub_pos.mp hv.2).le
  have ho := obs_upper ht hk hp hu hq'.2 hQ hA (by linarith) hw hv.1
  rw [add_sub_cancel] at ho
  rw [sub_sub_cancel] at he
  exact sub_le_sub (add_le_add hz hl) (add_le_add
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 0.04)) ho)

end Wits.Gaussian.V14.Geo.Opening
