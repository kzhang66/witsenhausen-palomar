/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingAWave
public import WitsBenchmark.V14SavingPureAngles
public import WitsBenchmark.V14CP45Trace_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
open Parameters Local Local.Low TableBound Trace Packet Central Saving Hard.Price.Acc
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option Elab.async false
variable {d k j : ℕ}

structure Band where
  L : ℕ
  K : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ

def tax (b : Band) (j : ℕ) := b.P*j*j-b.B
def shortOK (b : Band) (j : ℕ) : Prop :=
  tax b j*10^9 ≤ 10*(35-b.K)*cosLo j+2*b.L*sinLo j+4000000000000*j*j
def longOK (b : Band) (j : ℕ) : Prop :=
  tax b j+10000000*b.K+1 ≤ 4000*j*(5*b.L+j)
def Paid (b : Band) : Prop :=
  b.K ≤ 35 ∧ 16000000 ≤ b.P*b.Q ∧ b.Q ≤ 4000 ∧
  (∀ j : Fin 194, shortOK b j) ∧ (∀ j : Fin 607, longOK b (194+j.val))

instance (b : Band) : Decidable (Paid b) := by
  unfold Paid shortOK longOK
  infer_instance

def costs (b : Band) (j : ℕ) : ℤ := tax b j
def quad (b : Band) : ℝ := (b.Q:ℝ)/10^5
def coef (b : Band) : ℝ := (b.P:ℝ)/10^5
def slack (b : Band) : ℝ := (b.B:ℝ)/10^9

variable {b : Band}

theorem short (hb : Paid b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (costs b j:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have hv := hb.1
  have ht : shortOK b j := hb.2.2.2.1 ⟨j,hj⟩
  unfold costs
  rw [Int.cast_natCast]
  apply angle_grid hj (true_angles ⟨j,hj⟩) (by omega)
  apply ht.trans
  have hz : 35-b.K ≤ 34-k := by omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))) _

theorem long (hb : Paid b) (hd : b.L ≤ d) (hk : k < b.K) (hj : 194 ≤ j) (hu : j ≤ 800) :
    (costs b j:ℝ)/10^9+((k:ℝ)+1)/100+1/10^9 ≤ price ((d:ℝ)/40) (step j) := by
  have ht : longOK b (194+(j-194)) := hb.2.2.2.2 ⟨j-194,by omega⟩
  rw [Nat.add_sub_of_le hj] at ht
  have he : tax b j + 10000000*(k+1)+1 ≤ 4000*j*(5*d+j) :=
    le_trans (by gcongr;omega) (ht.trans (by gcongr))
  have hf := Nat.cast_le (α:=ℝ) |>.mpr he
  unfold costs price step
  push_cast at hf ⊢
  linarith only [hf]

theorem valid (hb : Paid b) (hd : b.L ≤ d) (hk : k < b.K) (next : Bool) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs b j:ℝ)/10^9 ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j hj
  refine ⟨1000000000,by norm_num,?_⟩
  apply le_trans _ (show savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) 1000000000 j ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D 1000000000 j by
    unfold entryFloor
    split
    · exact le_max_left _ _
    exact le_rfl)
  by_cases hs : j < 194
  · apply le_max_of_le_right
    rw [if_pos hs]
    exact le_max_of_le_right (short hb hd hk hs)
  apply le_max_of_le_left
  have hp := long hb hd hk (by omega : 194 ≤ j) hj.le
  have hh := mul_nonneg (sq_nonneg (step j))
    (short_lower (by norm_num : (0:ℝ) < 1000000000) (step (j+1))).1
  have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 from by have := hb.1;omega)
  unfold price at hp
  unfold harmonicCell
  linarith only [hp,hh,hx]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
