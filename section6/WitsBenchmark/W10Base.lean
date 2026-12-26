/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Geo
public import WitsBenchmark.E19ProdDefs

@[expose] public section

/-! **The tests of the base cells and of the site masses in the fast form.** `cellF`, `sideF` have the same values as `Table.cellOK`,
`Table.sideOK`. -/
namespace W10
open W19 W19.Cube W19.Table Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option maxHeartbeats 400000

section lists
variable {α β : Type}
/-- A list computed entry by entry in continuation form. -/
noncomputable def mapK {γ : Type} (f : β → (α → γ) → γ) (l : List β) : (List α → γ) → γ :=
  List.rec (motive := fun _ => (List α → γ) → γ) (fun g => g []) (fun x _ ih g => f x fun y => ih fun t => g (y::t)) l
theorem mapK_eq {γ : Type} {f : β → (α → γ) → γ} {h : β → α} (hf : ∀ x g, f x g = g (h x)) (l : List β) (g : List α → γ) :
    mapK f l g = g (l.map h) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    show f x (fun y => mapK f l fun t => g (y::t)) = _
    rw [hf,ih]
    rfl
/-- Largest value of a list computed in continuation form. -/
noncomputable def maxK {γ : Type} (f : β → (ℕ → γ) → γ) (l : List β) : ℕ → (ℕ → γ) → γ :=
  List.rec (motive := fun _ => ℕ → (ℕ → γ) → γ) (fun n g => g n)
    (fun x _ ih n g => f x fun y => sN (Bool.rec (motive := fun _ => ℕ) n y (Nat.ble n y)) fun n => ih n g) l
theorem maxK_eq {γ : Type} {f : β → (ℕ → γ) → γ} {h : β → ℕ} (hf : ∀ x g, f x g = g (h x)) (l : List β) (n : ℕ) (g : ℕ → γ) :
    maxK f l n g = g (maxN h l n) := by
  induction l generalizing n g with
  | nil => rfl
  | cons x l ih =>
    show f x (fun y => sN (Bool.rec (motive := fun _ => ℕ) n y (Nat.ble n y)) fun n => maxK f l n g) = _
    rw [hf,sN_eq,ih]
    have e : (Bool.rec (motive := fun _ => ℕ) n (h x) (Nat.ble n (h x))) = max n (h x) := by
      cases hb : Nat.ble n (h x)
      · have : ¬ n ≤ h x := fun hc => by rw [Nat.ble_eq_true_of_le hc] at hb; exact Bool.noConfusion hb
        show n = max n (h x)
        exact (max_eq_left (by omega)).symm
      · show h x = max n (h x)
        exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm
    rw [e]
    rfl
end lists

variable (S : Shape)
/-! ### One node -/
noncomputable def mixF (G : Geo) (N : Node) : Q :=
  FR.down S 56 (FR.qadd (FR.pad (FR.times N.p G.d0) (FR.mag G.d0)) (FR.pad (FR.times N.q G.d1) (FR.mag G.d1)))
theorem mixF_eq (G : Geo) (N : Node) : mixF S G N = G.mix S N := by
  simp only [mixF,Geo.mix,lin2,FR.down_eq,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq,Nat.one_mul]
noncomputable def posF (G : Geo) (N : Node) (m : Q) : Q :=
  FR.qadd (FR.qadd G.l (FR.down S 56 (FR.pad (FR.times N.q G.gap) (FR.mag G.gap)))) m
theorem posF_eq (G : Geo) (N : Node) (m : Q) : posF S G N m = G.pos S N m := by
  simp only [posF,Geo.pos,FR.down_eq,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq,Nat.one_mul]
noncomputable def weightF (G : Geo) (N : Node) : Q := FR.near S N.w 62 (FR.qsub (FR.qadd G.gap G.d1) G.d0)
theorem weightF_eq (G : Geo) (N : Node) : weightF S G N = G.weight S N := by
  simp only [weightF,Geo.weight,FR.near_eq,FR.qadd_eq,FR.qsub_eq]
variable {S}
/-- Logarithm at the node; `m` the displacement. -/
noncomputable def logK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (N : Node) (m : Q) (g : Q → γ) : γ :=
  (posF S G N m).fc fun p => mulK K p p fun p => (FR.near S twoPct 62 p).fc fun x => tidyK K x g
theorem logK_eq {γ : Type} (hS : S.Fits) (G : Geo) (N : Node) (m : Q) (g : Q → γ) :
    logK (pre S) S G N m g = g (S.tidy (S.logW (G.pos S N m))) := by
  unfold logK Shape.logW
  rw [Q.fc_eq,mulK_eq hS,Q.fc_eq,tidyK_eq,FR.near_eq,posF_eq]
/-- `Geo.nodes`. -/
noncomputable def nodesK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (ns : List Node) : (List (Q × Q × Q) → γ) → γ :=
  mapK (fun N g => (mixF S G N).fc fun m => (weightF S G N).fc fun w => logK K S G N m fun x => sigK K G N m fun s => g (w,x,s)) ns
theorem nodesK_eq {γ : Type} (hS : S.Fits) (G : Geo) (ns : List Node) (g : List (Q × Q × Q) → γ) :
    nodesK (pre S) S G ns g = g (G.nodes S ns) := by
  unfold nodesK Geo.nodes
  refine mapK_eq (fun N g => ?_) ns g
  rw [Q.fc_eq,Q.fc_eq,logK_eq hS,sigK_eq hS]
  simp only [Q.force_eq,mixF_eq,weightF_eq]

/-! ### The cell -/
noncomputable def tauF (ws : List ℕ) : List (Q × Q × Q) → (Q → Q) → Q → Q := fun P _ o =>
  List.rec (motive := fun _ => List (Q × Q × Q) → Q) (fun _ => o)
    (fun w _ ih P => List.rec (motive := fun _ => Q) o (fun n P _ => FR.qadd (FR.times (Int.ofNat w) (FR.straight n.2.1)) (ih P)) P) ws P
theorem tauF_eq (ws : List ℕ) (P : List (Q × Q × Q)) (f : Q → Q) : tauF ws P f zeroQ = tauSum ws P := by
  induction ws generalizing P with
  | nil => rfl
  | cons w ws ih =>
    cases P with
    | nil => rfl
    | cons n P =>
      show FR.qadd (FR.times (Int.ofNat w) (FR.straight n.2.1)) (tauF ws P f zeroQ) = _
      rw [ih,FR.qadd_eq,FR.times_eq,FR.straight_eq]
      rfl
noncomputable def addL {γ : Type} (a : List Q) : List Q → (List Q → γ) → γ :=
  List.rec (motive := fun _ => List Q → (List Q → γ) → γ) (fun _ g => g [])
    (fun x _ ih l g => List.rec (motive := fun _ => γ) (g []) (fun y l _ => (FR.qadd x y).fc fun q => ih l fun t => g (q::t)) l) a
theorem addL_eq {γ : Type} (a l : List Q) (g : List Q → γ) : addL a l g = g (List.zipWith Q.add a l) := by
  induction a generalizing l g with
  | nil => rfl
  | cons x a ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      show (FR.qadd x y).fc (fun q => addL a l fun t => g (q::t)) = _
      rw [Q.fc_eq,ih,FR.qadd_eq]
      rfl
/-- One node of the moments: `n` the node, `p` its signal relative to the centre. -/
noncomputable def oneK {γ : Type} (K : Pre) (S : Shape) (tau : Q) (n : ℕ) (N : Q × Q × Q) (p : Q) (g : List Q → γ) : γ :=
  mulK K p p fun y => (FR.gexp S (FR.qadd (FR.qsub N.2.1 tau) (FR.qneg (FR.scale S 1 1 y)))).fc fun e =>
  mulK K N.1 e fun z => (FR.times (Int.ofNat 4) p).fc fun p => powsK K p n z g
theorem oneK_eq {γ : Type} (hS : S.Fits) (tau : Q) (n : ℕ) (N : Q × Q × Q) (p : Q) (g : List Q → γ) :
    oneK (pre S) S tau n N p g = g (S.pows (p.times 4) n (S.mul N.1 (S.gexp ((N.2.1.sub tau).add (S.sq p))))) := by
  unfold oneK Shape.sq
  rw [mulK_eq hS,Q.fc_eq,mulK_eq hS,Q.fc_eq,powsK_eq hS,FR.gexp_eq,FR.qadd_eq,FR.qsub_eq,FR.qneg_eq,FR.scale_eq,FR.times_eq]
  rfl
/-- The sums over the nodes. -/
noncomputable def sumsK {γ : Type} (K : Pre) (S : Shape) (tau : Q) (n : ℕ) (P : List (Q × Q × Q)) : List Q → List Q → (List Q → γ) → γ :=
  List.rec (motive := fun _ => List Q → List Q → (List Q → γ) → γ) (fun _ a g => g a)
    (fun N _ ih be a g => List.rec (motive := fun _ => γ) (g a) (fun p be _ => oneK K S tau n N p fun l => addL a l fun a => ih be a g) be) P
theorem sumsK_eq {γ : Type} (hS : S.Fits) (tau : Q) (n : ℕ) (P : List (Q × Q × Q)) (be a : List Q) (g : List Q → γ) :
    sumsK (pre S) S tau n P be a g = g (sumLists (List.zipWith (fun (N : Q × Q × Q) (p : Q) =>
      S.pows (p.times 4) n (S.mul N.1 (S.gexp ((N.2.1.sub tau).add (S.sq p))))) P be) a) := by
  induction P generalizing be a with
  | nil => rfl
  | cons N P ih =>
    cases be with
    | nil => rfl
    | cons p be =>
      show oneK (pre S) S tau n N p (fun l => addL a l fun a => sumsK (pre S) S tau n P be a g) = _
      rw [oneK_eq hS,addL_eq,ih,List.zipWith_cons_cons,sumLists,forceL_eq]
/-- `mkCell`. -/
noncomputable def mkCellK {γ : Type} (K : Pre) (S : Shape) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) : γ :=
  let c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2
  (⟨um,c.b,0,c.w,0,0⟩ : Q).fc fun U =>
  (FR.down S 56 (tauF ws P id zeroQ)).fc fun t =>
  (⟨m₀,t.b,0,t.w,0,0⟩ : Q).fc fun tau =>
  mapK (fun n g => (FR.qsub n.2.2 U).fc fun q => tidyK K q g) P fun be =>
  sumsK K S tau (MS+5) P be (List.replicate (MS+5) zeroQ) fun mu => mapK (fun q g => tidyK K q g) mu fun mu =>
  maxK (fun q g => sN (FR.mag q) g) be 0 fun b =>
  g ⟨U,tau,mu,b,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩
theorem mkCellK_eq {γ : Type} (hS : S.Fits) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) :
    mkCellK (pre S) S MS um m₀ ws bz P g = g (mkCell S MS um m₀ ws bz P) := by
  unfold mkCellK mkCell
  simp only [Q.fc_eq,Q.force_eq,forceL_eq,FR.down_eq,tauF_eq]
  generalize (⟨um,(P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2.b,0,(P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2.w,0,0⟩ : Q) = U
  rw [mapK_eq (h:=fun n : Q × Q × Q => S.tidy (n.2.2.sub U)) (fun n g => by rw [tidyK_eq,FR.qsub_eq]),sumsK_eq hS,
    mapK_eq (h:=S.tidy) (fun q g => tidyK_eq S q g),maxK_eq (h:=Q.mag) (fun q g => by rw [sN_eq,FR.mag_eq])]

variable (T : Table)
noncomputable def weightsF (P : List (Q × Q × Q)) (m₀ : ℤ) : List ℕ :=
  forceN (P.map fun n => Nat.mul (FR.toN n.1.a) (FR.expI (FR.sub n.2.1.a m₀)).hi) fun l =>
  seqN (l.foldl (fun s n => s+n) 0) fun s => l.map fun n => n*2^56/s
theorem weightsF_eq (P : List (Q × Q × Q)) (m₀ : ℤ) : weightsF P m₀ = Table.weights P m₀ := by
  simp only [weightsF,Table.weights,FR.toN_eq,FR.expI_eq,FR.sub_eq,FR.nmul]
/-- `Table.siteMax`. -/
noncomputable def siteMaxK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (i : ℕ) (U : Q) (g : ℕ → γ) : γ :=
  sZ (axP T S (T.n+1)) fun X => (T.axis S T.n T.skew).fc fun A => sN (T.reach i) fun r₀ => sN (T.reach (i+1)) fun r₁ =>
  maxK (fun N g => geomK T K X A r₀ r₁ G U N fun B => sN (FR.mag B) g) T.nodes 0 g
theorem siteMaxK_eq {γ : Type} (hS : S.Fits) (G : Geo) (i : ℕ) (U : Q) (g : ℕ → γ) :
    siteMaxK T (pre S) S G i U g = g (T.siteMax S G i U) := by
  unfold siteMaxK Table.siteMax
  rw [sZ_eq,Q.fc_eq,sN_eq,sN_eq]
  exact maxK_eq (fun N g => by rw [geomK_eq T hS,sN_eq,FR.mag_eq]) _ _ g
/-- `Table.cell`. -/
noncomputable def baseK {γ : Type} (K : Pre) (S : Shape) (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) : γ :=
  sZ (Table.midZ P) fun um => sZ (Table.topZ P) fun m₀ => forceN (weightsF P m₀) fun ws =>
  (Table.centre um P).fc fun U => siteMaxK T K S G i U fun bz => mkCellK K S MS um m₀ ws bz P g
theorem baseK_eq {γ : Type} (hS : S.Fits) (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) :
    baseK T (pre S) S MS G i P g = g (T.cell S MS G i P) := by
  have hN : ∀ {δ : Type} (l : List ℕ) (k : List ℕ → δ), forceN l k = k l := by
    intro δ l
    induction l with
    | nil => exact fun k => rfl
    | cons n l ih => exact fun k => by rw [forceN,seqN_eq,ih]
  unfold baseK Table.cell
  rw [sZ_eq,sZ_eq,hN,Q.fc_eq,siteMaxK_eq T hS,mkCellK_eq hS,seqZ_eq,seqZ_eq,hN,Q.force_eq,seqN_eq,weightsF_eq]

/-! ### Geometry of a cell -/
noncomputable def lcombF (c : List ℤ) : List Q → Q :=
  List.rec (motive := fun _ => List Q → Q) (fun _ => zeroQ)
    (fun c _ ih l => List.rec (motive := fun _ => Q) zeroQ (fun P l _ => FR.qadd (FR.pad (FR.times c P) (FR.mag P)) (ih l)) l) c
theorem lcombF_eq (c : List ℤ) (l : List Q) : lcombF c l = lcomb c l := by
  induction c generalizing l with
  | nil => cases l <;> rfl
  | cons c cs ih =>
    cases l with
    | nil => rfl
    | cons P l =>
      show FR.qadd (FR.pad (FR.times c P) (FR.mag P)) (lcombF cs l) = _
      rw [ih,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq]
      rfl
noncomputable def curveF (S : Shape) (Ts : List Q) (c : List ℤ) : Q := FR.down S 60 (lcombF c Ts)
theorem curveF_eq (S : Shape) (Ts : List Q) (c : List ℤ) : curveF S Ts c = S.curve Ts c := by
  rw [curveF,FR.down_eq,lcombF_eq]; rfl
noncomputable def chebsK {γ : Type} (K : Pre) (x : Q) (n : ℕ) : Q → Q → (List Q → γ) → γ :=
  Nat.rec (motive := fun _ => Q → Q → (List Q → γ) → γ) (fun _ _ g => g [])
    (fun _ ih A B g => mulK K x B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK K y fun y => ih B y fun t => g (A::t)) n
theorem chebsK_eq {γ : Type} (hS : S.Fits) (x : Q) (n : ℕ) (A B : Q) (g : List Q → γ) :
    chebsK (pre S) x n A B g = g (S.chebs x n A B) := by
  induction n generalizing A B g with
  | zero => rfl
  | succ n ih =>
    show mulK (pre S) x B (fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK (pre S) y fun y => chebsK (pre S) x n B y fun t => g (A::t)) = _
    rw [mulK_eq hS,Q.fc_eq,tidyK_eq,ih,Shape.chebs,Q.force_eq,FR.qsub_eq,FR.times_eq]
    rfl
/-- The geometry of cell `i`. -/
noncomputable def geoF {γ : Type} (K : Pre) (S : Shape) (i : ℕ) (g : Geo → γ) : γ :=
  (T.arg S).fc fun x => chebsK K x T.deg unitQ x fun Ts =>
  (curveF S Ts (Table.nums (T.cutOf i))).fc fun l => (FR.qsub (curveF S Ts (Table.nums (T.cutOf (i+1)))) l).fc fun gap =>
  (FR.inv S gap).fc fun ginv => (T.vel S i).fc fun d0 => (T.vel S (i+1)).fc fun d1 => (T.shift S i).fc fun sh =>
  mapK (fun c g => (curveF S Ts (Table.nums c)).fc g) (T.cellOf i) fun co => g ⟨l,gap,ginv,d0,d1,sh,co⟩
theorem geoF_eq {γ : Type} (hS : S.Fits) (i : ℕ) (g : Geo → γ) : geoF T (pre S) S i g = g (T.geo S (T.chebs S) i) := by
  unfold geoF Table.geo Table.chebs
  simp only [Q.fc_eq,Q.force_eq,chebsK_eq hS,curveF_eq,FR.qsub_eq,FR.inv_eq]
  rw [mapK_eq (h:=fun c => S.curve (S.chebs (T.arg S) T.deg unitQ (T.arg S)) (Table.nums c)) (fun c g => rfl)]

/-- **The test of base cell `i`.** -/
noncomputable def cellF (P : Panel) (i : ℕ) : Bool :=
  preK P.S fun K => geoF T K P.S i fun G =>
    FR.invOK P.S G.gap &&
    ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (G.knot P.S loNode).same (P.lo.getD i ⟨zeroQ,zeroQ,0⟩) &&
    (G.knot P.S hiNode).same (P.hi.getD i ⟨zeroQ,zeroQ,0⟩) &&
    Nat.ble (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Nat.ble (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Table.boundOK (cellAt P i) &&
    nodesK K P.S G T.nodes fun p =>
      (p.all fun n => Nat.ble n.2.2.mag (46*ONE)) && baseK T K P.S P.MS G i p fun C => C.same (cellAt P i)
theorem cellF_eq {P : Panel} (hS : P.S.Fits) (i : ℕ) : cellF T P i = T.cellOK P i := by
  unfold cellF Table.cellOK
  rw [preK_eq,geoF_eq T hS,forceL_eq,Table.geoK_eq,forceP_eq,nodesK_eq hS,baseK_eq T hS,FR.invOK_eq]
theorem cellF_ok {T : Table} {P : Panel} (hS : P.S.Fits) {i : ℕ} (h : cellF T P i = true) : T.cellOK P i = true := by
  rwa [cellF_eq T hS] at h

/-! ### Masses and slopes -/
/-- `Geo.massTest`. -/
noncomputable def massK (K : Pre) (S : Shape) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) (l : List Node) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun N _ ih k => Bool.and
    ((mixF S G N).fc fun v => logK K S G N v fun x => sZ (ciOf x.a) fun c => (weightF S G N).fc fun w =>
      (FR.gexp S (FR.qsub x ⟨FR.mul c 72057594037927936,Int.ofNat 0,Int.ofNat 0,0,0,0⟩)).fc fun e => mulK K w e fun A => massFit B A c (m k) (d k))
    (ih (Nat.succ k))) l
theorem massK_eq (hS : S.Fits) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) (l : List Node) (k : ℕ) :
    massK (pre S) S G B m d l k = G.massTest S B m d k l := by
  induction l generalizing k with
  | nil => rfl
  | cons N l ih =>
    show Bool.and _ (massK (pre S) S G B m d l (k+1)) = _
    rw [ih,Q.fc_eq,logK_eq hS,sZ_eq,Q.fc_eq,Q.fc_eq,mulK_eq hS,Geo.massTest,Geo.logN]
    simp only [Geo.massAt,Q.force_eq,seqZ_eq,mixF_eq,weightF_eq,FR.gexp_eq,FR.qsub_eq,FR.mul_eq]
    rfl
noncomputable def sideF (P : Panel) (B i : ℕ) (m d : ℕ → ℤ) : Bool :=
  preK P.S fun K => geoF T K P.S i fun G =>
    P.S.invOK G.gap && ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (Nat.beq i 0 || slopeTest (G.slope P.S loNode G.d0)) &&
    (Nat.beq i T.m || slopeTest (G.slope P.S hiNode G.d1)) && massK K P.S G B m d T.nodes 0
theorem sideF_ok {T : Table} {P : Panel} (hS : P.S.Fits) {B i : ℕ} {m d : ℕ → ℤ} (h : sideF T P B i m d = true) : T.sideOK P B i m d = true := by
  unfold sideF at h
  rw [preK_eq,geoF_eq T hS,massK_eq hS] at h
  unfold Table.sideOK
  rw [forceL_eq,Table.geoK_eq]
  exact h
end W10
