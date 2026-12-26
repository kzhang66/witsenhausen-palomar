/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightTree

@[expose] public section

/-! E.17, light route: the source density on the grid, and exact integer bounds for the mean, the
variance and the excess of a source cell. Everything is one common scale `κ`, which cancels. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {t : Tabs} {A B X c z : ℤ} {a b p q x y : ℝ}

/-- The density of the source on the grid `k/2000`, in the scale of the survival table. -/
structure DT where
  flo : ℤ → ℤ
  fhi : ℤ → ℤ
  tot : ℤ

structure DT.OK (t : Tabs) (d : DT) : Prop where
  ok : ∃ κ : ℝ, 0 < κ ∧ κ ≤ d.tot ∧ ∀ k : ℤ,
    ((t.qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ t.qhi k) ∧
    ((d.flo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ d.fhi k)

/-- A grid position. -/
def gr (k : ℤ) : ℝ := (k:ℝ)/2000

theorem gr_rd (k : ℤ) : gr k = rd (k*1048576) := by unfold gr rd;push_cast;ring
theorem gr_lt (h : A < B) : gr A < gr B := by
  have h' : (A:ℝ) < B := by exact_mod_cast h
  unfold gr
  exact div_lt_div_of_pos_right h' (by norm_num)
theorem gr_sub (A B : ℤ) : gr (A-B) = gr A-gr B := by unfold gr;push_cast;ring

/-! ### A quotient of two enclosed numbers -/
/-- Upper bound of `n/d` for `n ≤ N`, `Dl ≤ d ≤ Dh`. -/
def «over» (N Dl Dh : ℤ) : ℤ := cup N (if 0 ≤ N then Dl else Dh)
def under (N Dl Dh : ℤ) : ℤ := N/(if 0 ≤ N then Dh else Dl)

theorem quot_neg {n c d : ℝ} (hn : n ≤ 0) (h₀ : 0 < c) (h : c ≤ d) : n/c ≤ n/d := by
  rw [div_le_div_iff₀ h₀ (h₀.trans_le h)]
  exact mul_le_mul_of_nonpos_left h hn

theorem over_ok {N Dl Dh : ℤ} {n d : ℝ} (hn : n ≤ N) (h₀ : 0 < Dl) (h₁ : (Dl:ℝ) ≤ d) (h₂ : d ≤ Dh) :
    n/d ≤ («over» N Dl Dh:ℤ) := by
  have p₀ : (0:ℝ) < Dl := by exact_mod_cast h₀
  have p₁ := p₀.trans_le h₁
  have p₂ : (0:ℝ) < Dh := p₁.trans_le h₂
  have p₃ : 0 < Dh := by exact_mod_cast p₂
  refine (div_le_div_of_nonneg_right hn p₁.le).trans ?_
  unfold «over»
  split_ifs with h
  · have h' : (0:ℝ) ≤ N := by exact_mod_cast h
    exact (div_le_div_of_nonneg_left h' p₀ h₁).trans (le_cup h₀)
  have h' : (N:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
  exact (quot_neg h' p₁ h₂).trans (le_cup p₃)

theorem under_ok {N Dl Dh : ℤ} {n d : ℝ} (hn : (N:ℝ) ≤ n) (h₀ : 0 < Dl) (h₁ : (Dl:ℝ) ≤ d) (h₂ : d ≤ Dh) :
    ((under N Dl Dh:ℤ):ℝ) ≤ n/d := by
  have p₀ : (0:ℝ) < Dl := by exact_mod_cast h₀
  have p₁ := p₀.trans_le h₁
  have p₂ : (0:ℝ) < Dh := p₁.trans_le h₂
  have p₃ : 0 < Dh := by exact_mod_cast p₂
  refine le_trans ?_ (div_le_div_of_nonneg_right hn p₁.le)
  unfold under
  split_ifs with h
  · have h' : (0:ℝ) ≤ N := by exact_mod_cast h
    exact (floor_le p₃).trans (div_le_div_of_nonneg_left h' p₁ h₂)
  have h' : (N:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
  exact (floor_le h₀).trans (quot_neg h' p₀ h₁)

/-! ### Mean and variance of a grid cell -/
def mdl (t : Tabs) (A B : ℤ) : ℤ := t.qlo A-t.qhi B
def mdh (t : Tabs) (A B : ℤ) : ℤ := t.qhi A-t.qlo B
def meanUp (t : Tabs) (d : DT) (A B : ℤ) : ℤ := «over» (52428800000*(d.fhi A-d.flo B)) (mdl t A B) (mdh t A B)
def meanDn (t : Tabs) (d : DT) (A B : ℤ) : ℤ := under (52428800000*(d.flo A-d.fhi B)) (mdl t A B) (mdh t A B)

theorem rd_unit (z : ℤ) {y : ℝ} : y ≤ rd z ↔ 2097152000*y ≤ z := by
  unfold rd
  rw [le_div_iff₀ (by norm_num),mul_comm]
theorem unit_rd (z : ℤ) {y : ℝ} : rd z ≤ y ↔ (z:ℝ) ≤ 2097152000*y := by
  unfold rd
  rw [div_le_iff₀ (by norm_num),mul_comm]

theorem cell_mean {d : DT} (hd : DT.OK t d) (hab : A < B) (h : 0 < mdl t A B) :
    rd (meanDn t d A B) ≤ meanX classical (gr A) (gr B) ∧
    meanX classical (gr A) (gr B) ≤ rd (meanUp t d A B) := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk A
  obtain ⟨⟨b₁,b₂⟩,b₃,b₄⟩ := hk B
  have hl := gr_lt hab
  change (t.qlo A:ℝ) ≤ κ*Q₀ (gr A) at a₁
  change κ*Q₀ (gr A) ≤ t.qhi A at a₂
  change (d.flo A:ℝ) ≤ κ*dens classical (gr A) at a₃
  change κ*dens classical (gr A) ≤ d.fhi A at a₄
  change (t.qlo B:ℝ) ≤ κ*Q₀ (gr B) at b₁
  change κ*Q₀ (gr B) ≤ t.qhi B at b₂
  change (d.flo B:ℝ) ≤ κ*dens classical (gr B) at b₃
  change κ*dens classical (gr B) ≤ d.fhi B at b₄
  have d₁ : ((mdl t A B:ℤ):ℝ) ≤ κ*(Q₀ (gr A)-Q₀ (gr B)) := by
    unfold mdl;push_cast;linarith only [a₁,b₂]
  have d₂ : κ*(Q₀ (gr A)-Q₀ (gr B)) ≤ (mdh t A B:ℤ) := by
    unfold mdh;push_cast;linarith only [a₂,b₁]
  have e : 2097152000*meanX classical (gr A) (gr B) =
      (52428800000*(κ*dens classical (gr A)-κ*dens classical (gr B)))/(κ*(Q₀ (gr A)-Q₀ (gr B))) := by
    rw [mean_formula (p:=classical) rfl hl,show 52428800000*(κ*dens classical (gr A)-κ*dens classical (gr B)) =
      κ*(52428800000*(dens classical (gr A)-dens classical (gr B))) by ring,mul_div_mul_left _ _ hκ.ne']
    ring
  constructor
  · rw [unit_rd,e]
    apply under_ok _ h d₁ d₂
    push_cast
    linarith only [a₃,b₄]
  rw [rd_unit,e]
  apply over_ok _ h d₁ d₂
  push_cast
  linarith only [a₄,b₃]

/-- `k` times the density: the sign of `k` selects the side of the table. -/
def liftUp (d : DT) (k : ℤ) : ℤ := k*(if 0 ≤ k then d.fhi k else d.flo k)
def liftDn (d : DT) (k : ℤ) : ℤ := k*(if 0 ≤ k then d.flo k else d.fhi k)
def varUp (t : Tabs) (d : DT) (A B : ℤ) : ℤ :=
  52428800000+«over» (26214400*(liftUp d A-liftDn d B)) (mdl t A B) (mdh t A B)-
    (let m := max 0 (max (meanDn t d A B) (-meanUp t d A B));m*m/2097152000)
def varDn (t : Tabs) (d : DT) (A B : ℤ) : ℤ :=
  52428800000+under (26214400*(liftDn d A-liftUp d B)) (mdl t A B) (mdh t A B)-
    (let m := max (-meanDn t d A B) (meanUp t d A B);cup (m*m) 2097152000)

theorem lift_ok {d : DT} {κ : ℝ} {k : ℤ} (h : (d.flo k:ℝ) ≤ κ*dens classical (gr k) ∧
    κ*dens classical (gr k) ≤ d.fhi k) :
    ((liftDn d k:ℤ):ℝ) ≤ 2000*(κ*(gr k*dens classical (gr k))) ∧
    2000*(κ*(gr k*dens classical (gr k))) ≤ (liftUp d k:ℤ) := by
  have e : 2000*(κ*(gr k*dens classical (gr k))) = k*(κ*dens classical (gr k)) := by unfold gr;ring
  rw [e]
  unfold liftDn liftUp
  split_ifs with hk
  · have h' : (0:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h.1 h',mul_le_mul_of_nonneg_left h.2 h'⟩
  have h' : (k:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
  push_cast
  exact ⟨mul_le_mul_of_nonpos_left h.2 h',mul_le_mul_of_nonpos_left h.1 h'⟩

theorem cell_variance {d : DT} (hd : DT.OK t d) (hab : A < B) (h : 0 < mdl t A B) :
    rd (varDn t d A B) ≤ Outer.Debit.Source.variance classical (gr A) (gr B) ∧
    Outer.Debit.Source.variance classical (gr A) (gr B) ≤ rd (varUp t d A B) := by
  obtain ⟨m₁,m₂⟩ := cell_mean hd hab h
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,ha⟩ := hk A
  obtain ⟨⟨b₁,b₂⟩,hb⟩ := hk B
  obtain ⟨a₃,a₄⟩ := lift_ok ha
  obtain ⟨b₃,b₄⟩ := lift_ok hb
  have hl := gr_lt hab
  change (t.qlo A:ℝ) ≤ κ*Q₀ (gr A) at a₁
  change κ*Q₀ (gr A) ≤ t.qhi A at a₂
  change (t.qlo B:ℝ) ≤ κ*Q₀ (gr B) at b₁
  change κ*Q₀ (gr B) ≤ t.qhi B at b₂
  have d₁ : ((mdl t A B:ℤ):ℝ) ≤ κ*(Q₀ (gr A)-Q₀ (gr B)) := by
    unfold mdl;push_cast;linarith only [a₁,b₂]
  have d₂ : κ*(Q₀ (gr A)-Q₀ (gr B)) ≤ (mdh t A B:ℤ) := by
    unfold mdh;push_cast;linarith only [a₂,b₁]
  set M := meanX classical (gr A) (gr B) with hM
  have e : 2097152000*Outer.Debit.Source.variance classical (gr A) (gr B) =
      52428800000+(26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))/
        (κ*(Q₀ (gr A)-Q₀ (gr B)))-2097152000*M^2 := by
    rw [variance_formula (p:=classical) rfl hl,show 26214400*(2000*(κ*(gr A*dens classical (gr A)))-
      2000*(κ*(gr B*dens classical (gr B)))) = κ*(52428800000*(gr A*dens classical (gr A)-
        gr B*dens classical (gr B))) by ring,mul_div_mul_left _ _ hκ.ne',←hM]
    ring
  rw [unit_rd] at m₁
  rw [rd_unit] at m₂
  constructor
  · rw [unit_rd,e]
    have h₁ := under_ok (N:=26214400*(liftDn d A-liftUp d B))
      (n:=26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))
      (by push_cast;linarith only [a₃,b₄]) h d₁ d₂
    have h₂ : 2097152000*M^2 ≤ ((cup ((max (-meanDn t d A B) (meanUp t d A B))*
        (max (-meanDn t d A B) (meanUp t d A B))) 2097152000:ℤ):ℝ) := by
      refine le_trans ?_ (le_cup (by norm_num))
      rw [le_div_iff₀ (by norm_num)]
      have h₃ : |2097152000*M| ≤ ((max (-meanDn t d A B) (meanUp t d A B):ℤ):ℝ) := by
        rw [abs_le]
        push_cast
        exact ⟨by linarith only [m₁,le_max_left (-(meanDn t d A B:ℝ)) (meanUp t d A B:ℝ)],
          m₂.trans (le_max_right _ _)⟩
      have h₄ := mul_self_le_mul_self (abs_nonneg _) h₃
      rw [abs_mul_abs_self] at h₄
      push_cast at h₄ ⊢
      linarith only [h₄]
    unfold varDn
    push_cast at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  rw [rd_unit,e]
  have h₁ := over_ok (N:=26214400*(liftUp d A-liftDn d B))
    (n:=26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))
    (by push_cast;linarith only [a₄,b₃]) h d₁ d₂
  have h₂ : (((max 0 (max (meanDn t d A B) (-meanUp t d A B)))*
      (max 0 (max (meanDn t d A B) (-meanUp t d A B)))/2097152000:ℤ):ℝ) ≤ 2097152000*M^2 := by
    refine (floor_le (by norm_num)).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have h₃ : ((max 0 (max (meanDn t d A B) (-meanUp t d A B)):ℤ):ℝ) ≤ |2097152000*M| := by
      push_cast
      refine max_le (abs_nonneg _) (max_le (m₁.trans (le_abs_self _)) ?_)
      rw [←abs_neg]
      exact (neg_le_neg m₂).trans (le_abs_self _)
    have h₄ := mul_self_le_mul_self (by push_cast;exact le_max_left _ _) h₃
    rw [abs_mul_abs_self] at h₄
    push_cast at h₄ ⊢
    linarith only [h₄]
  unfold varUp
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-! ### The distance from the cut to the mean of its cell -/
/-- Lower bound of the distance for a cut at or above `c` and a width of at least `z`. -/
def armDn (t : Tabs) (d : DT) (c z : ℤ) : ℤ :=
  let B := kdn c
  let A := B-kdn z
  if 0 < kdn z ∧ 0 < mdl t A B then max 0 (B*1048576-meanUp t d A B) else 0
/-- Upper bound for a cut at or below `c` and a width of at most `z`. -/
def armUp (t : Tabs) (d : DT) (c z : ℤ) : ℤ :=
  let B := kup c
  let A := B-kup z
  if 0 < kup z ∧ 0 < mdl t A B then B*1048576-meanDn t d A B else z

theorem arm_dn {d : DT} (hd : DT.OK t d) (hc : rd c ≤ p) (ha : a < p) (hz : rd z ≤ p-a) :
    0 ≤ rd (armDn t d c z) ∧ rd (armDn t d c z) ≤ p-meanX classical a p := by
  have hi := (mean_inside (p:=classical) rfl ha).2
  have r₀ : rd 0 = 0 := by norm_num [rd]
  unfold armDn
  dsimp only
  split_ifs with h
  · refine ⟨rd_nonneg (le_max_left _ _),?_⟩
    rw [rd_max,r₀]
    refine max_le (sub_nonneg.mpr hi.le) ?_
    have hl : kdn c-kdn z < kdn c := by linarith only [h.1]
    have h₁ := mean_moves (p:=classical) rfl (gr_lt hl) ha ((kdn_le c).trans hc) (by
      rw [gr_sub,sub_sub_cancel]
      exact (kdn_le z).trans hz)
    refine le_trans ?_ h₁
    rw [rd_sub,←gr_rd]
    exact sub_le_sub le_rfl (cell_mean hd hl h.2).2
  rw [r₀]
  exact ⟨le_rfl,sub_nonneg.mpr hi.le⟩

theorem arm_up {d : DT} (hd : DT.OK t d) (hc : p ≤ rd c) (ha : a < p) (hz : p-a ≤ rd z) :
    p-meanX classical a p ≤ rd (armUp t d c z) := by
  have hi := (mean_inside (p:=classical) rfl ha).1
  unfold armUp
  dsimp only
  split_ifs with h
  · have hl : kup c-kup z < kup c := by linarith only [h.1]
    have h₁ := mean_moves (p:=classical) rfl ha (gr_lt hl) (hc.trans (le_kup c)) (by
      rw [gr_sub,sub_sub_cancel]
      exact hz.trans (le_kup z))
    refine h₁.trans ?_
    rw [rd_sub,←gr_rd]
    exact sub_le_sub le_rfl (cell_mean hd hl h.2).1
  linarith only [hi,hz]

/-! ### The excess of the source -/
def tauDn (t : Tabs) (d : DT) (c : ℤ) : ℤ := 52428800000*d.flo (kup c)/t.qhi (kup c)-kup c*1048576
def tauUp (t : Tabs) (d : DT) (c : ℤ) : ℤ := cup (52428800000*d.fhi (kdn c)) (t.qlo (kdn c))-kdn c*1048576

theorem excess_ratio {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    τ x = 25*(κ*dens classical x)/(κ*Q₀ x)-x := by
  change 25*(dens classical x/Geo.tail classical x)-x = _
  have : Q₀ x = Geo.tail classical x := rfl
  rw [this,mul_left_comm,mul_div_mul_left _ _ hκ.ne',mul_div_assoc]

theorem tau_dn {d : DT} (hd : DT.OK t d) (h : 0 < t.qhi (kup c)) (hc : p ≤ rd c) (h₀ : 0 ≤ d.flo (kup c)) :
    rd (tauDn t d c) ≤ τ p := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk (kup c)
  refine le_trans ?_ (excess_mono (p:=classical) rfl (hc.trans (le_kup c)))
  change _ ≤ τ ((kup c:ℝ)/2000)
  rw [excess_ratio hκ]
  have hq : 0 < κ*Q₀ ((kup c:ℝ)/2000) := mul_pos hκ (Geo.tpos _ _)
  have h₁ := rd_floor (n:=52428800000*d.flo (kup c)) h
  have h₂ : ((52428800000*d.flo (kup c):ℤ):ℝ)/((t.qhi (kup c):ℝ)*2097152000) =
      25*(d.flo (kup c):ℝ)/(t.qhi (kup c):ℝ) := by
    push_cast
    rw [show (52428800000:ℝ)*(d.flo (kup c):ℝ)=(25*(d.flo (kup c):ℝ))*2097152000 by ring,
      mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0)]
  rw [h₂] at h₁
  unfold tauDn
  rw [rd_sub,←gr_rd]
  refine sub_le_sub (h₁.trans ?_) le_rfl
  have h₃ : (0:ℝ) ≤ d.flo (kup c) := by exact_mod_cast h₀
  exact div_le_div₀ (by linarith only [h₃,a₃]) (by linarith only [a₃]) hq a₂

theorem tau_up {d : DT} (hd : DT.OK t d) (h : 0 < t.qlo (kdn c)) (hc : rd c ≤ p) :
    τ p ≤ rd (tauUp t d c) := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk (kdn c)
  refine (excess_mono (p:=classical) rfl ((kdn_le c).trans hc)).trans ?_
  change τ ((kdn c:ℝ)/2000) ≤ _
  rw [excess_ratio hκ]
  have hd₀ : 0 ≤ κ*dens classical ((kdn c:ℝ)/2000) := mul_nonneg hκ.le (gaussianPDFReal_nonneg ..)
  have h₁ := rd_cup (n:=52428800000*d.fhi (kdn c)) h
  have h₂ : ((52428800000*d.fhi (kdn c):ℤ):ℝ)/((t.qlo (kdn c):ℝ)*2097152000) =
      25*(d.fhi (kdn c):ℝ)/(t.qlo (kdn c):ℝ) := by
    push_cast
    rw [show (52428800000:ℝ)*(d.fhi (kdn c):ℝ)=(25*(d.fhi (kdn c):ℝ))*2097152000 by ring,
      mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0)]
  rw [h₂] at h₁
  unfold tauUp
  rw [rd_sub,←gr_rd]
  refine sub_le_sub (le_trans ?_ h₁) le_rfl
  have h₃ : (0:ℝ) < t.qlo (kdn c) := by exact_mod_cast h
  exact div_le_div₀ (by linarith only [hd₀,a₄]) (by linarith only [a₄]) h₃ a₁

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
