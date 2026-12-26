/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixCutStrips

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Strips
variable {d : Fin 12 → ℝ} {k : Fin 12}

theorem same (hd : narrow d) (hx : x ∈ band d k) :
    |I94 x - I94 (x+d k)| ≤ 0.04 * |x-(x+d k)| := by
  obtain ⟨h₁,h₂,_,he⟩ := nearby hd hx
  obtain ⟨ha,⟨hb,hc⟩,hu⟩ := near k h₁
  obtain ⟨hf,⟨hg,hh⟩,hv⟩ := near k h₂
  refine reference_change hu hv ?_ ?_
  · rcases ha with ⟨hi,hx⟩|⟨hi,hx⟩ <;> rcases hf with ⟨hj,hy⟩|⟨hj,hy⟩
    · exact Or.inr (Or.inl ⟨hx,hy⟩)
    · simp [hi] at hj
    · simp [hi] at hj
    · exact Or.inr (Or.inr ⟨hx,hy⟩)
  intro i
  rcases cut_dist i (level k) with hi|hi|hi
  · rw [hi]
    rcases ha with ⟨h,hx'⟩|⟨h,hx'⟩
    · have hy := hf.resolve_right (fun t => by simp [h] at t)
      rw [abs_of_pos hx',abs_of_pos hy.2]
      simp only [center,h,if_true] at he
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact iff_of_true l r
      · exact iff_of_false (not_lt_of_ge l.le) (not_lt_of_ge r.le)
    · have hy := hf.resolve_left (fun t => by simp [h] at t)
      rw [abs_of_neg hx',abs_of_neg hy.2]
      simp only [center,h,Bool.false_eq_true,if_false] at he
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact iff_of_false (by linarith) (by linarith)
      · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

theorem meas_band (d : Fin 12 → ℝ) (i : Fin 12) : MeasurableSet (band d i) :=
  measurableSet_Ioo

theorem translate (hd : narrow d) (hx : x ∈ band d k) : align d x = x+d k := by
  unfold align
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k),indicator_of_mem hx]
  exact fun j _ hn => indicator_of_notMem (fun hj =>
    hn (separate j k x (nearby hd hj).1 (nearby hd hx).1)) _

theorem in_band (h : x ≠ align d x) : ∃ i, x ∈ band d i := by
  by_contra! hn
  apply h
  unfold align
  rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hn i) _,add_zero]

theorem covers (hd : narrow d) : Cover (align d) (patch d) := by
  refine ⟨measurable_id.add ?_,fun _ _ => meas_band _ _,?_,?_,?_,?_⟩
  · exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (meas_band d i))
  · intro s i
    rw [patch,band,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · intro s i
    rw [patch,band,Real.volume_real_Ioo]
    have h := hd (key s i)
    rw [level_key,abs_le] at h
    have hw := (signs i).1
    rw [max_le_iff,max_def,min_def]
    split <;> constructor <;> linarith [h.1,h.2]
  · intro s i x hx
    change x ∈ band d (key s i) at hx
    have h := hd (key s i)
    rw [level_key,abs_le] at h
    have e : |center (key s i)| = cut i := by
      rw [center,level_key]
      split <;> simp [abs_of_pos (lt_trans (signs i).1 (signs i).2.1)]
    have hh : |center (key s i)-x| ≤ width i := by
      rcases band_cases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [abs_le] <;>
        constructor <;> linarith [h.1,h.2]
    linarith only [hh,e,abs_sub_abs_le_abs_sub (center (key s i)) x]
  · intro x h
    obtain ⟨i,hx⟩ := in_band h
    refine ⟨side i,level i,by rwa [patch,key_round],?_⟩
    rw [translate hd hx,sub_add_cancel_left,abs_neg]
    exact hd i

theorem targets (hd : narrow d) : Translations (align d) zone d := by
  refine ⟨fun _ => measurableSet_Icc,separate,fun i => (hd i).trans (cut_range _).2.2,?_⟩
  filter_upwards with x _ hx
  obtain ⟨k,hk⟩ := in_band hx
  rw [translate hd hk]
  exact ⟨k,rfl,(nearby hd hk).2.1⟩

theorem to_clean (hd : narrow d) (hx : x ∈ mid) :
    align d x ∈ mid \ moved (align d) ∧
    |I94 x-I94 (align d x)| ≤ 0.04 * |x-align d x| := by
  by_cases he : x = align d x
  · rw [←he]
    exact ⟨⟨hx,not_not.mpr he⟩,by simp⟩
  obtain ⟨k,hk⟩ := in_band he
  rw [translate hd hk]
  obtain ⟨_,hy,hneg,_⟩ := nearby hd hk
  refine ⟨⟨(near k hy).2.2,?_⟩,same hd hk⟩
  intro hbad
  obtain ⟨j,hj⟩ := in_band hbad
  exact hneg ((separate j k _ (nearby hd hj).1 hy) ▸ hj)
end Strips

end Wits.Gaussian.V14.ClassicalBounds
