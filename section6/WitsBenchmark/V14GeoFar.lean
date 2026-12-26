/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEvery
public import WitsBenchmark.PracSpan

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
variable {f : ℝ → ℝ} {x u v s : ℝ}

/-- The minimum is taken on the branch at b up through b, allowing a tie at r. -/
def follows (f : ℝ → ℝ) (r b : ℝ) :=
  ∀ x ∈ Icc r b, ∃ u ∈ basin f b, Opt 0.04 f x u

theorem tracked (hb : ∀ x ∈ Ioc r b, OneSide f b x)
    (hu : u ∈ basin f b) (ho : Opt 0.04 f r u) : follows f r b := by
  intro x hx
  rcases hx.1.eq_or_lt with he|he
  · subst x
    exact ⟨u,hu,ho⟩
  have h := hb x ⟨he,hx.2⟩
  obtain ⟨v,hv,_⟩ := h.1
  exact ⟨v,h.2 v hv,hv⟩

/-- Equation (E.25) holds for every tested signal. -/
theorem far (hf : Forced (R h)) (hb : Center (R h) b) (ht : follows (R h) r b)
    (hd : 8.30 ≤ b-a) (hs : 0 ≤ s) (v : ℝ) :
    0.036 * max (8.30-(r-a)-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) v := by
  rcases le_total (r+s) b with h1|h1
  · obtain ⟨u,hu,ho⟩ := ht _ ⟨by linarith,h1⟩
    apply le_trans _ ((coarse_row hf hb hu (r+s)).trans (ho v))
    rw [sub_sq_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith) (by linarith)) 2) (by norm_num)
  rw [max_eq_right (by linarith : 8.30-(r-a)-s ≤ 0)]
  unfold row
  linarith [R_nn h v,sq_nonneg (v-(r+s))]

theorem far_cell (hro : r-a ≤ q) (hf : Forced (R h)) (hb : Center (R h) b)
    (ht : follows (R h) r b) (hd : 8.30 ≤ b-a) (hs : 0 ≤ s) (v : ℝ) :
    0.036 * max (8.30-q-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) v := by
  apply le_trans _ (far hf hb ht hd hs v)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith : 8.30-q-s ≤ 8.30-(r-a)-s) le_rfl) 2) (by norm_num)

theorem center_same (hf : Forced f) (ha : Center f a) (hx : Center f x)
    (hu : x ∈ basin f a) : x=a :=
  (hf.grad a).injOn hu (mem_connectedComponentIn ha.1) (hx.2.trans ha.2.symm)

theorem continuous_switch (h1 : ∀ x ∈ Ico a r, OneSide f a x)
    (h2 : ∀ x ∈ Ioc r b, OneSide f b x)
    (h3 : ExactlyTwo f a b r) (x : ℝ) (hx : x ∈ Icc a b) : Tie f x ↔ x=r := by
  constructor
  · intro ht
    rcases lt_trichotomy x r with he|he|he
    · exact (no_second (h1 x ⟨hx.1,he⟩) ht).elim
    · exact he
    exact (no_second (h2 x ⟨he,hx.2⟩) ht).elim
  rintro rfl
  obtain ⟨u,_,v,_,huv,ho⟩ := h3
  exact ⟨u,v,huv,(ho u).mpr (Or.inl rfl),(ho v).mpr (Or.inr rfl)⟩

theorem position (ha : a ∈ Ioo (4:ℝ) 11.222)
    (h1 : a ∈ Ioc (4:ℝ) 5.20 → 6.134 < b-a)
    (h2 : a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < b-a)
    (h3 : a ∈ Ioc (6.52:ℝ) 8 → 5.60 < b-a)
    (h4 : b-a ∈ Ioo (4.60:ℝ) 8.30) : b ∈ Ioo (10.134:ℝ) 19.70 := by
  refine ⟨?_,by linarith [ha.2,h4.2]⟩
  rcases le_or_gt a 5.20 with h5|h5
  · linarith only [ha.1,h1 ⟨ha.1,h5⟩]
  rcases le_or_gt a 6.52 with h6|h6
  · linarith only [h5,h2 ⟨h5,h6⟩]
  rcases le_or_gt a 8 with h7|h7
  · linarith only [h6,h3 ⟨h6,h7⟩]
  linarith only [h7,h4.1]

end Wits.Gaussian.V14.Geo
