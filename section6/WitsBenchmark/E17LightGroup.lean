/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightOuter

@[expose] public section

/-! E.17, light route: one group of rows, one stage, and the whole run. A stage reads one integer
book `G`; every group replaces consecutive rows by their intersection with a proved target. -/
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

variable {t : Tabs} {d : DT} {r : RTabs} {o : OT} {G H : ℕ → IB} {Z W : IB} {x : Env} {T : ℝ → ℝ}
  {a p q : ℝ}

/-- All tables of the route. -/
structure Box where
  t : Tabs
  d : DT
  r : RTabs
  o : OT
structure Box.OK (B : Box) : Prop where
  t : B.t.OK
  d : DT.OK B.t B.d
  r : B.r.OK
  o : B.o.OK

/-! ### Contexts of a group -/
def ctxTest (B : Box) (G : ℕ → IB) (Z : IB) (x : Env) : Bool :=
  numTest B.t B.d x && (hullTest B.t B.d G Z x && sideTest B.t B.r B.o x)

theorem ctx_ok {B : Box} (ok : B.OK) (s : Spot (real G) T a p q) (hz : Z.re.holds (stats T a p q))
    (h : ctxTest B G Z x = true) : (x.view B.t B.d).Ok s := by
  simp only [ctxTest,Bool.and_eq_true] at h
  obtain ⟨n₁,n₂⟩ := num_ok ok.t ok.d h.1
  refine ⟨n₁,n₂,fun hp => ?_⟩
  obtain ⟨k₁,k₂⟩ := known_ok ok.t ok.d s hz h.2.1 hp
  exact ⟨k₁,side_ok (d:=B.d) ok.t ok.r ok.o s hp k₂ h.2.2⟩

/-! ### One group -/
/-- Rows `j,…,j+w-1`: their common box, the proved target, the source intervals, the plan. The plan
starts in the first interval; it must cover the rows, or change the interval with `use`. -/
structure Grp where
  j : ℕ
  w : ℕ
  Z : IB
  W : IB
  envs : List Env
  plan : Plan

def Grp.cell (g : Grp) : IS := ⟨26214400*g.j,26214400*(g.j+g.w)⟩

/-- The plan of a group without a first interval: only splits and `use` are allowed before the
first interval is chosen. -/
def Plan.start (t : Tabs) (r : RTabs) (vs : List View) (W : IB) : Plan → IS → IB → Bool
  | .use i P,C,Z => match vs[i]? with
    | some v => C.sub v.k.c && P.check t r vs W v C Z
    | none => false
  | .src s A B,C,Z => A.start t r vs W ⟨C.lo,s⟩ Z && B.start t r vs W ⟨s,C.hi⟩ Z
  | _,_,_ => false

theorem Plan.start_ok (ok : t.OK) (rk : r.OK) (s : Spot (real G) T a p q) {vs : List View}
    (hv : ∀ v ∈ vs, v.Ok s) {P : Plan} : ∀ {C : IS} {Z : IB}, C.re.has p →
      P.start t r vs W C Z = true → Z.re.holds (stats T a p q) → W.re.holds (stats T a p q) := by
  induction P with
  | use i P _ =>
    intro C Z hc h hz
    rw [Plan.start] at h
    split at h
    · next v hi =>
      simp only [Bool.and_eq_true] at h
      exact P.sound ok rk s hv (hv v (List.mem_of_getElem? hi)) (IS.sub_ok h.1 hc) hc h.2 hz
    exact absurd h (by decide)
  | src c A B iha ihb =>
    intro C Z hc h hz
    simp only [Plan.start,Bool.and_eq_true] at h
    rcases le_total p (rd c) with hh|hh
    · exact iha (C:=⟨C.lo,c⟩) ⟨hc.1,hh⟩ h.1 hz
    exact ihb (C:=⟨c,C.hi⟩) ⟨hh,hc.2⟩ h.2 hz
  | done => intro _ _ _ h;exact absurd h (by simp [Plan.start])
  | act _ _ _ => intro _ _ _ h;exact absurd h (by simp [Plan.start])
  | gap _ _ _ _ _ => intro _ _ _ h;exact absurd h (by simp [Plan.start])
  | off _ _ _ _ _ => intro _ _ _ h;exact absurd h (by simp [Plan.start])

def IB.clip (Z W : IB) : IB :=
  ⟨Z.gap.clip W.gap,Z.off.clip W.off,Z.dl.clip W.dl,Z.dr.clip W.dr,Z.left.clip W.left,Z.right.clip W.right⟩
theorem IB.clip_ok {y : Cut} (h : Z.re.holds y) (h' : W.re.holds y) : (Z.clip W).re.holds y :=
  ⟨IS.clip_ok (A:=Z.gap) h.1 h'.1,IS.clip_ok (A:=Z.off) h.2.1 h'.2.1,IS.clip_ok (A:=Z.dl) h.2.2.1 h'.2.2.1,
    IS.clip_ok (A:=Z.dr) h.2.2.2.1 h'.2.2.2.1,IS.clip_ok (A:=Z.left) h.2.2.2.2.1 h'.2.2.2.2.1,
    IS.clip_ok (A:=Z.right) h.2.2.2.2.2 h'.2.2.2.2.2⟩

/-- The certificate of a group against the books `G` (read) and `H` (written). -/
def grpTest (B : Box) (G H : ℕ → IB) (g : Grp) : Bool :=
  scan (fun i => (G i).done g.Z && ((G i).clip g.W).done (H i)) g.w g.j &&
  (g.envs.all (ctxTest B G g.Z) &&
    g.plan.start B.t B.r (g.envs.map (Env.view B.t B.d)) g.W g.cell g.Z)

/-- The meaning of a tested group: its rows of `H` follow from `G`. -/
def RowOk (G H : ℕ → IB) (i : ℕ) : Prop :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 → a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q → Actual (hit (real G)) → (sourceCell i).has p →
      (G i).re.holds (stats T a p q) → (H i).re.holds (stats T a p q)

theorem grp_ok {B : Box} (ok : B.OK) {g : Grp} (h : grpTest B G H g = true) :
    ∀ i, g.j ≤ i → i < g.j+g.w → RowOk G H i := by
  intro i h₁ h₂ T ht a p q hw ha hp hq hn hm hG hc hz
  simp only [grpTest,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨k₁,k₂,k₃⟩ := h
  have k₄ := scan_ok k₁ i h₁ h₂
  simp only [Bool.and_eq_true] at k₄
  have s : Spot (real G) T a p q := ⟨ht,hw,ha,hp,hq,hn,hm,hG⟩
  have hZ := IB.done_ok k₄.1 hz
  have hv : ∀ v ∈ g.envs.map (Env.view B.t B.d), v.Ok s := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ctx_ok ok s hZ (k₂ x hx)
  have hC : g.cell.re.has p := by
    have c₁ : (i:ℝ)/80 ≤ p := hc.1
    have c₂ : p ≤ ((i:ℝ)+1)/80 := hc.2
    have d₁ : (g.j:ℝ) ≤ i := by exact_mod_cast h₁
    have d₂ : (i:ℝ)+1 ≤ g.j+g.w := by exact_mod_cast h₂
    constructor
    · change rd (26214400*g.j) ≤ p
      unfold rd;push_cast
      linarith only [c₁,d₁]
    change p ≤ rd (26214400*(g.j+g.w))
    unfold rd;push_cast
    linarith only [c₂,d₂]
  exact IB.done_ok k₄.2 (IB.clip_ok hz (g.plan.start_ok ok.t ok.r s hv hC k₃ hZ))

/-! ### One stage -/
theorem row_same {i : ℕ} (h : (G i).done (H i) = true) : RowOk G H i :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hz => IB.done_ok h hz

theorem stage_ok (h : ∀ i < 2760, RowOk G H i) (hG : Actual (hit (real G))) : Actual (hit (real H)) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,hi,hc,hz⟩ := hG T ht a p q hw ha hp hq hn hm
  exact ⟨i,hi,hc,h i hi T ht a p q hw ha hp hq hn hm hG hc hz⟩

/-- Rows `i,…,2759` are tested by the groups in increasing order, all other rows are unchanged. -/
def coverTest (G H : ℕ → IB) : List Grp → ℕ → Bool
  | [],i => scan (fun i => (G i).done (H i)) (2760-i) i
  | g::gs,i => decide (i ≤ g.j) && (scan (fun i => (G i).done (H i)) (g.j-i) i && coverTest G H gs (g.j+g.w))

theorem cover_ok {gs : List Grp} : ∀ {i : ℕ}, coverTest G H gs i = true →
    (∀ g ∈ gs, ∀ i, g.j ≤ i → i < g.j+g.w → RowOk G H i) → ∀ k, i ≤ k → k < 2760 → RowOk G H k := by
  induction gs with
  | nil =>
    intro i h _ k h₁ h₂
    exact row_same (scan_ok h k h₁ (by omega))
  | cons g gs ih =>
    intro i h hg k h₁ h₂
    simp only [coverTest,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e₁,e₂,e₃⟩ := h
    rcases lt_or_ge k g.j with h₃|h₃
    · exact row_same (scan_ok e₂ k h₁ (by omega))
    rcases lt_or_ge k (g.j+g.w) with h₄|h₄
    · exact hg g (List.mem_cons_self) k h₃ h₄
    exact ih e₃ (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) k h₄ h₂

/-- One stage: `gs` are the groups in increasing order. The groups can be tested in separate
theorems (`hg`), the covering test reads only the two books. -/
theorem stage_sound {B : Box} (ok : B.OK) {gs : List Grp} (hc : coverTest G H gs 0 = true)
    (hg : ∀ g ∈ gs, grpTest B G H g = true) (h : Actual (hit (real G))) : Actual (hit (real H)) :=
  stage_ok (fun k hk => cover_ok hc (fun g h' => grp_ok ok (hg g h')) k (Nat.zero_le _) hk) h

/-! ### The whole run -/
/-- A chain of books in which every step is a stage. -/
inductive Run (B : Box) : (ℕ → IB) → (ℕ → IB) → Prop
  | refl (G : ℕ → IB) : Run B G G
  | step {G H K : ℕ → IB} (gs : List Grp) (hc : coverTest G H gs 0 = true)
      (hg : ∀ g ∈ gs, grpTest B G H g = true) (h : Run B H K) : Run B G K

theorem Run.trans {B : Box} {G H K : ℕ → IB} (h : Run B G H) (h' : Run B H K) : Run B G K := by
  induction h with
  | refl => exact h'
  | step gs hc hg _ ih => exact .step gs hc hg (ih h')

theorem Run.sound {B : Box} (ok : B.OK) {G H : ℕ → IB} (h : Run B G H) (hG : Actual (hit (real G))) :
    Actual (hit (real H)) := by
  induction h with
  | refl => exact hG
  | step gs hc hg _ ih => exact ih (stage_sound ok hc hg hG)

/-- The integer form of the initial table: `central` below row 516, `broad` above. -/
def centralI : IB := ⟨⟨12253659136,15879634944⟩,⟨-1121976320,1121976320⟩,⟨5284823040,9070182400⟩,
  ⟨5284823040,9070182400⟩,⟨10800332800,17406361600⟩,⟨10800332800,17406361600⟩⟩
def broadI : IB := ⟨⟨8808038400,25375539200⟩,⟨-4613734400,4613734400⟩,⟨4299161600,12603883520⟩,
  ⟨3984588800,13254000640⟩,⟨8808038400,24872222720⟩,⟨8808038400,24872222720⟩⟩
def start (i : ℕ) : IB := if i<516 then centralI else broadI

theorem start_real : real start = initial := by
  funext i
  unfold real start initial
  split_ifs
  · unfold centralI central IB.re IS.re rd;norm_num
  unfold broadI broad IB.re IS.re rd;norm_num

theorem start_hit : Actual (hit (real start)) := by
  rw [start_real]
  exact initial_hit

/-- The final theorem of the route: a run of tested stages from the initial table proves the last
book for every three consecutive jumps of every canonical optimum. -/
theorem run_sound {B : Box} (ok : B.OK) {H : ℕ → IB} (h : Run B start H) : Actual (hit (real H)) :=
  h.sound ok start_hit

/-- The same with a comparison against any real table, for instance the published one. -/
theorem run_table {B : Box} (ok : B.OK) {H : ℕ → IB} {K : Book} (h : Run B start H)
    (e : ∀ i < 2760, (real H i).valid (K i)) : Actual (hit K) := hit_loosen e (run_sound ok h)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
