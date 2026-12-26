/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontPrices
public import WitsBenchmark.V14SavingFrontFlight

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

variable {i j α k : ℝ}

theorem real_debit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (he : Exterior (R (p.fit T)) T a b r) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (hg : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k)
    (N : ℝ) (hn : 0 < N) :
    tableDelta p (i+40) j (certLine α k) (press p (i+40) j α k N) ≤ 0 := by
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have h1 : aCell a (i+40) := by
    unfold aCell
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hg.a_index.1,hg.a_index.2,hg.a_mem.1,hg.a_mem.2]
  exact (table_upper ht hk hp hw h1 ⟨by linarith only [hg.q_index.1],by linarith only [hg.q_index.2]⟩
    (Ico_subset_Icc_self hg.q_mem) (future_rows ht hK hg)
    (first_price ht hp hK he hc hw hg hn)).trans (no_margin ht hK hc _)

def costCheck (p : Parameters) (i j t k : ℕ) : Prop :=
  ∃ N > 0, 0.0005002 < tableDelta p ((i:ℝ)+40) j (certLine t k) (press p ((i:ℝ)+40) j t k N)

def CaseId (i j t k : ℕ) : Prop :=
  ∃ n < 11963, let v := Saving.Hard.row n
               Saving.Hard.I v = i ∧ Saving.Hard.J v = j ∧
                 Saving.Hard.D v = t ∧ Saving.Hard.V v = k

def Entire (p : Parameters) : Prop :=
  ∀ i j t k : ℕ, i ≤ 73 → 86 ≤ j → j ≤ 166 → t ≤ 200 → k ≤ 31 →
    Saving.Screen i j t k → Saving.scrutinize i j t k → costCheck p i j t k ∨ CaseId i j t k

theorem direct_test (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : PacketEstimate.Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : PacketEstimate.Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Entire p) : Saving.Direct (R (p.fit T)) T a r := by
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have hw := Saving.Front.window ht hK hj he hr hs
  have hf := cap ht he hr hj.cut.2
  intro i j t k hg h₁ h₂
  have hi : (0:ℤ) ≤ i ∧ i ≤ 73 := by
    exact ⟨by exact_mod_cast hg.a_index.1,by exact_mod_cast hg.a_index.2⟩
  have hj' : (86:ℤ) ≤ j ∧ j ≤ 166 := by
    exact ⟨by exact_mod_cast hg.q_index.1,by exact_mod_cast hg.q_index.2⟩
  have ht' : (0:ℤ) ≤ t ∧ t ≤ 200 := by
    exact ⟨by exact_mod_cast hg.D_index.1,by exact_mod_cast hg.D_index.2⟩
  have hk' : (0:ℤ) ≤ k ∧ k ≤ 31 := by
    exact ⟨by exact_mod_cast hg.V_index.1,by exact_mod_cast hg.V_index.2⟩
  lift i to ℕ using hi.1
  lift j to ℕ using (show 0 ≤ j by omega)
  lift t to ℕ using ht'.1
  lift k to ℕ using hk'.1
  simp only [Int.cast_natCast] at hg h₁ h₂
  rcases hc i j t k (by omega) (by omega) (by omega) (by omega) (by omega) h₁ h₂ with h|h
  · obtain ⟨N,hN,hf'⟩ := h
    have hh := real_debit ht hp hk he hf hw hg N hN
    exact False.elim (by linarith only [hf',hh])
  obtain ⟨n,hn,hi',hj'',ht'',hk''⟩ := h
  refine ⟨n,hn,?_⟩
  unfold Saving.Matches
  dsimp only
  rwa [hi',hj'',ht'',hk'']


end Wits.Gaussian.V14.Geo.Opening
