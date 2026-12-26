/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewActionsSample
public import WitsBenchmark.V14BridgeSignedLabels
public import WitsBenchmark.V14NewInlineRefHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Arc.Ledger
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {x a b : ℝ}

theorem side_key (s : Bool) (i : Fin 6) : side (key s i) = s := by
  cases s <;> fin_cases i <;> rfl

theorem mirror_abs (s : Bool) (x : ℝ) : |mirror s x| = |x| := by
  cases s <;> simp [mirror]

theorem no_overlap (hd : narrow d) (s : Bool) (i : Fin 6)
    (hh : |x - cut i| ≤ 0.21) (hr : x < min (cut i) (location d s i) ∨
      max (cut i) (location d s i) < x) :
    mirror s x ∈ mid \ moved (align d) := by
  have ⟨ha,hb⟩ := abs_le.mp hh
  have hp : 0 < x := by linarith only [ha,(cut_range i).1]
  have hm : |mirror s x| = x := (mirror_abs s x).trans (abs_of_pos hp)
  refine ⟨?_,?_⟩
  · change ¬49.4 < |mirror s x|
    linarith only [hm,hb,(cut_range i).2.1]
  intro hn
  obtain ⟨j,hj⟩ := in_band hn
  obtain ⟨hc,⟨he,hf⟩,_⟩ := near j (nearby hd hj).1
  have hl : level j = i := by
    rcases cut_dist (level j) i with h|h|h
    · exact h
    · linarith only [h,hm,hf,ha]
    · linarith only [h,hm,he,hb]
  have hs : side j = s := by
    cases s <;> simp only [mirror,Bool.false_eq_true,if_false,if_true] at hc
    · exact (hc.resolve_left fun h => by linarith only [h.2,hp]).1
    · exact (hc.resolve_right fun h => by linarith only [h.2,hp]).1
  have hu : j = key s i := (key_round j).symm.trans (congrArg₂ key hs hl)
  rw [hu] at hj
  have hv := band_cases hj
  rw [lt_min_iff,max_lt_iff] at hr
  cases s <;>
    simp only [Strips.center,side_key,level_key,location,mirror,Bool.false_eq_true,if_false,if_true] at hr hv <;>
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hv with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem ray_sample (hd : narrow d) (hc : clean T d) (s : Bool) (i : Fin 6)
    (hlen : b-a = span i) (hs : ∀ x ∈ Ioo a b, |x-cut i| ≤ width i + span i ∧
      (x < min (cut i) (location d s i) ∨ max (cut i) (location d s i) < x)) :
    ∃ x ∈ Ioo a b, |choose tail pieces x - outward T s x| < probeError i := by
  have hx (y : ℝ) (hy : y ∈ Ioo a b) : 0 < y ∧
      |mirror s y| ≤ cut i + width i + span i ∧ mirror s y ∈ mid \ moved (align d) := by
    obtain ⟨h₁,h₂⟩ := hs y hy
    have h₃ : |y-cut i| ≤ 0.21 := by
      linarith only [h₁,(cut_range i).2.2,(sample_table i).2.1]
    have hp : 0 < y := by linarith only [(abs_le.mp h₃).1,(cut_range i).1]
    refine ⟨hp,?_,no_overlap hd s i h₃ h₂⟩
    rw [mirror_abs,abs_of_pos hp]
    linarith only [(abs_le.mp h₁).2]
  cases s
  · have hlen' : -a- -b = span i := by linarith only [hlen]
    obtain ⟨y,hy,hu⟩ := sample hc i hlen' (fun y hy => by
      have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
      simpa only [mirror,Bool.false_eq_true,if_false,neg_neg] using (hx (-y) hk).2)
    have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have hn : y < 0 := neg_pos.mp (hx (-y) hk).1
    refine ⟨-y,hk,?_⟩
    rw [I94,Reference.odd,if_neg hn.ne,if_neg (not_lt.mpr hn.le),
      show -choose tail pieces (-y) - T y = -(choose tail pieces (-y) - -T y) by ring,
      abs_neg] at hu
    simpa only [outward,mirror,Bool.false_eq_true,if_false,neg_neg] using hu
  obtain ⟨y,hy,hu⟩ := sample hc i hlen (fun y hy => (hx y hy).2)
  have hp := (hx y hy).1
  rw [I94,Reference.odd,if_neg hp.ne',if_pos hp] at hu
  exact ⟨y,hy,hu⟩

def left (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := min (cut i) (location d s i)
def right (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := max (cut i) (location d s i)

theorem nearby_samples (hd : narrow d) (hc : clean T d) (s : Bool) (i : Fin 6) :
    (∃ x ∈ Ioo (left d s i - span i) (left d s i),
      |choose tail pieces x - outward T s x| < probeError i) ∧
    (∃ y ∈ Ioo (right d s i) (right d s i + span i),
      |choose tail pieces y - outward T s y| < probeError i) := by
  have hw := abs_le.mp (location_close hd s i)
  have hw' := (abs_nonneg _).trans (location_close hd s i)
  constructor
  · refine ray_sample hd hc s i (by ring) ?_
    intro x hx
    refine ⟨?_,Or.inl hx.2⟩
    rw [abs_le]
    rw [mem_Ioo,left,min_def] at hx
    split at hx <;> constructor <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',(sample_table i).1]
  refine ray_sample hd hc s i (by ring) ?_
  intro x hx
  refine ⟨?_,Or.inr hx.1⟩
  rw [abs_le]
  rw [mem_Ioo,right,max_def] at hx
  split at hx <;> constructor <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',(sample_table i).1]

end Wits.Gaussian.V14.Inward.Jumps
