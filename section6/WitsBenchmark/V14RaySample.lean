/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayRows
public import WitsBenchmark.V14RayInterpolate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def reading (p : Row) (k : ℕ) := ((p k:ℝ)+625)/100000000

def Knots (i : Bool) :=
  (∀ k ≤ 40, reading (L i) k ≤ scoreLow i k) ∧
  (∀ m ≤ 9, ∀ k ≤ 200, reading (H i m) k ≤ anchor i (10*m) k)

def tracks (s : Scores) (n : ℕ) (t : ℝ) (p q : Row) :=
  ∀ r ≤ 1, blend t (val p n r) (val q n r) / 2500000000 ≤ sample s n (left (n+r))

theorem reading_eq (p : Row) (n : ℕ) (hr : r ≤ 1) :
    (val p n r:ℝ) / 2500000000 =
    blend (40*(left (n+r)-49.4) - ↑(n/25:ℕ)) (reading p (n/25)) (reading p (n/25+1)) -
      0.00000625 := by
  have h : ((n%25:ℕ):ℝ)+25*↑(n/25:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n 25
  unfold val blend reading left
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : n%25+r ≤ 25)]
  push_cast
  rw [show ((n%25:ℕ):ℝ) = n-25*↑(n/25:ℕ) by linarith only [h]]
  ring

theorem tracks_of {s : Scores}
    (ha : ∀ k ≤ n/25+1, blend t (reading p k) (reading q k) ≤ s k) :
    tracks s n t p q := by
  intro r hr
  have h : ((n%25:ℕ):ℝ)+25*↑(n/25:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n 25
  have he : 40*(left (n+r)-49.4) - ↑(n/25:ℕ) ∈ Icc (0:ℝ) 1 := by
    have hu : ((n%25:ℕ):ℝ) + (r:ℝ) ≤ 25 := by exact_mod_cast (show n%25+r ≤ 25 by omega)
    unfold left
    rw [Nat.cast_add]
    constructor <;> linarith only [hu,h,Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) (n%25)]
  unfold sample
  refine le_trans ?_ (sub_le_sub (blend_mono he (ha (n/25) (by omega)) (ha _ le_rfl)) (le_refl (0.00000625:ℝ)))
  rw [show blend t (val p n r) (val q n r) / 2500000000 =
      blend t ((val p n r:ℝ)/2500000000) ((val q n r:ℝ)/2500000000) by unfold blend; ring,
    reading_eq _ _ hr,reading_eq _ _ hr]
  unfold blend
  exact le_of_eq (by ring)

theorem tracks_low (h : Knots i) (hn : n < 1000) (t : ℝ) :
    tracks (scoreLow i) n t (L i) (L i) := by
  apply tracks_of
  intro k hk
  rw [blend_fix]
  exact h.1 _ (by omega)

theorem group_lt (hj : j.val < 90) : groupStart j = 10*(j.val/10) := by
  unfold groupStart
  rw [Nat.min_eq_left (by omega)]

theorem tracks_early (h : Knots i) (hn : n < 5000) (hj : j.val < 90) :
    tracks (scoreHigh i j) n (mix j) (H i (j.val/10)) (H i (j.val/10+1)) := by
  apply tracks_of
  intro k hk
  have hm := high_lower i j k
  rw [group_lt hj,←Nat.mul_succ] at hm
  exact (blend_mono (mix_ok j).2.2.2.1 (h.2 _ (by omega) _ (by omega))
    (h.2 _ (by omega) _ (by omega))).trans hm

theorem tracks_late (h : Knots i) (hn : n < 5000) (hj : 90 ≤ j.val) :
    tracks (scoreHigh i j) n 0 (H i 9) (H i 9) := by
  apply tracks_of
  intro k hk
  rw [blend_fix]
  exact (h.2 9 le_rfl k (by omega)).trans (after90 hj _ _)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact
