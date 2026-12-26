/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateBands

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {p : Parameters} {T : ℝ → ℝ} {x l r a b : ℝ} {s i j k f g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

def budget (p : Parameters) (s j : ℕ) (L ξ c : ℝ) :=
  bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c

def charge (p : Parameters) (s i j k : ℕ) :=
  0.04 * leftEffort p (centerLo s+node j) (5*Real.sqrt (minPrice i j k))

theorem charge_mono (hp : p.σ=5) (hk : f ≤ k) :
    charge p s i j f ≤ charge p s i j k := by
  have hv : floorV f ≤ floorV k := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  have hm : minPrice i j f ≤ minPrice i j k :=
    max_le_max le_rfl (add_le_add hv le_rfl)
  unfold charge
  rw [← cone_cost_mean hp _ (minPrice i j k)]
  apply floor_cost hp le_rfl (by positivity)
  rw [mul_pow,Real.sq_sqrt (minPrice_nn i j f)]
  linarith only [hm]

/-- A certificate for all risk indices in [f,g).  The lower endpoint is
    used for the cone and the open upper endpoint for the fee and debit. -/
def Failed (p : Parameters) (s i j f g : ℕ) (m L β ξ c : ℝ) : Prop :=
  ¬ PrefixOK p s j L ξ c ∨
  (∃ τ > 0, floorV g ≤ binaryFloor (capRisk s j) τ i) ∨
  budget p s j L ξ c < charge p s i j f ∨
  (∃ M N : ℝ, ∃ n : ℕ, M ≤ floorProb p s j m ∧ 0 < M ∧
      1.275-baseP i β ≤ edge (80+n) ∧ 0 < N ∧
      (floorV g ≤ gapFloor i j^2*debitRows M β i n ∨
       budget p s j L ξ c < charge p s i j f + gapFloor i j^2*feeRows M β N i n-N*floorV g))

theorem reject (hp : p.σ=5) (ht : Failed p s i j f g m L β ξ c)
    (hk : k ∈ Finset.Ico f g) : ¬ Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  have he : floorV k+0.01 ≤ floorV g := by
    have hh : (k:ℝ)+1 ≤ g := by exact_mod_cast (show k+1 ≤ g by omega)
    unfold floorV
    linarith only [hh]
  have hc : charge p s i j f ≤ y := (charge_mono hp hl).trans hn.cone
  have hb : y+w ≤ budget p s j L ξ c := hn.trial
  rcases ht with h|⟨τ,hτ,ht⟩|h|⟨M,N,n,hM,hm,ha,hN,h⟩
  · exact h hn.cuts
  · exact not_lt.mpr (he.trans ht) (hn.binary τ hτ)
  · linarith only [h,hc,hb,hn.nonneg]
  obtain ⟨hd,hf⟩ := hn.pressure M N n hM hm ha hN
  rcases h with h|h
  · exact not_lt.mpr (he.trans h) hd
  have hg := mul_le_mul_of_nonneg_left he hN.le
  linarith only [h,hc,hb,hf,hg]

def Covered (p : Parameters) (next : Bool) (s i j f g : ℕ) (m L β ξ c : ℝ) : Prop :=
  ∀ k ∈ Finset.Ico f g, ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem solved (hp : p.σ=5) (ht : Failed p s i j f g m L β ξ c) :
    Covered p next s i j f g m L β ξ c := fun _ hk _ _ => reject hp ht hk

theorem join {t : ℕ} (h₁ : Covered p next s i j f t m L β ξ c)
    (h₂ : Covered p next s i j t g m L β ξ c) :
    Covered p next s i j f g m L β ξ c := by
  intro k hk
  obtain ⟨hf,hg⟩ := Finset.mem_Ico.mp hk
  rcases lt_or_ge k t with h|h
  · exact h₁ k (Finset.mem_Ico.mpr ⟨hf,h⟩)
  exact h₂ k (Finset.mem_Ico.mpr ⟨h,hg⟩)

def Blocks (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ j ∈ Finset.Ico (firstJ s) (endJ s), ∀ i ∈ Finset.Ico 101 480,
    lo next s i j < hi next s i j →
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    Covered p next s i j (lo next s i j) (hi next s i j) m L β ξ c

theorem blocks_iff : Blocks p next ↔ Remaining p next := by
  rw [← exact_scan]
  constructor
  · intro h s hs j hj i hi k hk m L β ξ c hr
    have hne := Finset.mem_Ico.mp hk
    exact h s hs j hj i hi (hne.1.trans_lt hne.2) m L β ξ c hr k hk
  intro h s hs j hj i hi _ m L β ξ c hr k hk
  exact h s hs j hj i hi k hk m L β ξ c hr

theorem blocks_to_41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : Saving.JoinOne T (R (p.fit T)) r)
    (hd : ∀ z, JoinTwo T (R (p.fit T)) z)
    (h₀ : Opening.Entire p) (h₁ : Blocks p false) (h₂ : Blocks p true) :
    let f := R (p.fit T)
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧
    IncomingData T f r b ∧
    (∃ n ≤ 8, ∃ v, Chain T f n b v ∧ 41 < v) ∧
    (∀ z ∈ Icc a 41, Center f z →
      (z=a ∧ Next f z b ∧ ExactlyTwo f z b r ∧ (∀ y ∈ Icc z b, Tie f y ↔ y=r)) ∨
      (b ≤ z ∧ ∃! w : ℝ × ℝ, Step T f z w.1 w.2)) :=
  to_41 ht hp hk hj he hr hs hm hn hc hd h₀ (blocks_iff.mp h₁) (blocks_iff.mp h₂)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
