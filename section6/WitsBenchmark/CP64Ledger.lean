/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP64Moving
public import Wits.RemoteReflect

@[expose] public section

-- V14NewGramAbstractLayer
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
open Central Parameters
set_option maxHeartbeats 14500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {L d t : ℝ}
    {v c l u z : Fin n → ℝ} {sel : Fin n → Fin m}
    {s : Fin n → Bool} {C : Fin (m+1) → V13.Flow.Cell} {A : Fin (m+1) → Fin n → ℝ}

/-- A side is indicated by true on the right. Each layer is paid
    once from its cut to the corresponding edge of the source. -/
def ray (s : Bool) (z : ℝ) := if s then Ioi z else Iio (-z)
def hit (s : Bool) (k : Fin m) (i : Fin (m+1)) :=
   if s then decide (k.val < i.val) else decide (i.val ≤ k.val)

theorem ray_meas (s : Bool) (z : ℝ) : MeasurableSet (ray s z) := by
  unfold ray
  split
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

theorem mass (p : Parameters) (s : Bool) (z : ℝ) : p.source.real (ray s z) = Outer.Q p z := by
  unfold ray
  split
  · rfl
  have he : p.source.map (fun x => -x) = p.source := Remote.reflect_map _
  have hs := Measure.map_apply (μ:=p.source) (f:=fun x : ℝ => -x) measurable_neg
    (measurableSet_Ioi (a:=z))
  rw [he] at hs
  unfold Outer.Q
  rw [measureReal_def,measureReal_def,hs]
  congr 2
  ext x
  simp only [mem_Iio,mem_preimage,mem_Ioi]
  constructor <;> intro h <;> linarith only [h]

theorem left_right (r : Grid C sel c v) (b : Partition L C (edges C))
    (ht : t ∈ Icc (0:ℝ) 1) {i : Fin (m+1)} {x : ℝ}
    (hx : x ∈ Ioc (edges C t i.castSucc) (edges C t i.succ))
    {j : Fin n} (hz : if s j then z j < c j+t*v j else c j+t*v j < -z j)
    (h : hit (s j) (sel j) i = true) : x ∈ ray (s j) (z j) := by
  have hm := ascending r b ht
  have he : edges C t (sel j).succ.castSucc = c j+t*v j := by
    rw [b.left,V13.Flow.left,V13.Flow.cut,r.base,r.dir]
  cases hs : s j
  · simp only [hit,hs,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at h hz
    have hle : i.succ ≤ (sel j).succ.castSucc := Nat.succ_le_succ h
    exact lt_of_le_of_lt (hx.2.trans (hm hle)) (he.trans_lt hz)
  simp only [hit,hs,↓reduceIte,decide_eq_true_eq] at h hz
  have hle : (sel j).succ.castSucc ≤ i.castSucc := h
  exact ((hz.trans_eq he.symm).trans_le (hm hle)).trans hx.1

def part (s : Bool) (z u : ℝ) := (ray s z).indicator (fun _ => u)
def top (d : ℝ) (s : Fin n → Bool) (z u : Fin n → ℝ) (x : ℝ) :=
  d + ∑ j, part (s j) (z j) (u j) x

theorem nonneg (hd : 0 ≤ d) (hu : ∀ i, 0 ≤ u i) (s : Fin n → Bool) (z : Fin n → ℝ)
    (x : ℝ) : 0 ≤ top d s z u x :=
  add_nonneg hd (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => hu i) _)

theorem top_int (p : Parameters) (d : ℝ) (s : Fin n → Bool) (z u : Fin n → ℝ) :
    Integrable (top d s z u) p.source ∧
    (∫ x, top d s z u x ∂p.source) = d + ∑ j, Outer.Q p (z j)*u j := by
  have h (j : Fin n) : Integrable (part (s j) (z j) (u j)) p.source :=
    (integrable_const _).indicator (ray_meas _ _)
  refine ⟨(integrable_const _).add (integrable_finsetSum _ fun i _ => h i),?_⟩
  unfold top
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => h i),
    integral_finsetSum _ (fun i _ => h i),integral_const,probReal_univ,one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part,integral_indicator (ray_meas _ _),setIntegral_const,smul_eq_mul,mass]

theorem insert (r : Grid C sel c v) (b : Partition L C (edges C))
    (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d) (hu : ∀ j, 0 ≤ u j)
    (hA : ∀ i : Fin (m+1), (∑ j, (A i j/l j)^2) ≤
      d + ∑ j, if hit (s j) (sel j) i then u j else 0)
    (hz : ∀ j, if s j then z j < c j+t*v j else c j+t*v j < -z j)
    (x : ℝ) : rows (normalized (edges C) A l t) x ≤ top d s z u x := by
  by_cases hm : ∃ i : Fin (m+1), x ∈ Ioc (edges C t i.castSucc) (edges C t i.succ)
  · obtain ⟨i,hi⟩ := hm
    refine le_trans (le_trans ?_ (hA i)) (add_le_add le_rfl ?_)
    · refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [normalized,one_cell r b ht hi]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · next h =>
      rw [part,indicator_of_mem (left_right r b ht hi (hz j) h)]
    exact indicator_nonneg (fun _ _ => hu j) _
  apply le_trans _ (nonneg hd hu s z x)
  simp only [rows,normalized,outside _ _ hm,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,le_refl]

theorem bound (p : Parameters) (r : Grid C sel c v) (b : Partition L C (edges C))
    (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d) (hu : ∀ j, 0 ≤ u j)
    (hA : ∀ i : Fin (m+1), (∑ j, (A i j/l j)^2) ≤
      d + ∑ j, if hit (s j) (sel j) i then u j else 0)
    (hz : ∀ j, if s j then z j < c j+t*v j else c j+t*v j < -z j) :
    (∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      (∑ j, (A i j/l j)^2)*dens p x) ≤ d + ∑ j, Outer.Q p (z j)*u j := by
  rw [← columns_integral r b ht,← (top_int p d s z u).2]
  have hi := (top_int p d s z u).1
  refine le_trans (integral_mono (columns _ _ _ _ _ _) hi.integrableOn
    (insert r b ht hd hu hA hz)) ?_
  exact setIntegral_le_integral hi (.of_forall (nonneg hd hu s z))

end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end
end

-- V14NewGramAbstractLedger
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
open Central Parameters MovingPanels Zone
set_option maxHeartbeats 16500000
set_option maxRecDepth 32000
set_option Elab.async false

structure Book (n : ℕ) where
  base : ℤ
  extra : Fin n → ℤ
  radius : Fin n → ℤ
  low : Fin n → ℤ

structure Chart (n m : ℕ) where
  pick : Fin n → Fin m
  right : Fin n → Bool
  speed : Fin n → ℕ
  cut : Fin n → List ℤ
  axis : Axis
  den : ℤ
  leftEnd : ℤ
  rightEnd : ℤ
  panel : Panel

variable {n m : ℕ} {p : Parameters} {C : Fin (m+1) → V13.Flow.Cell}
    {v c : Fin n → ℝ} {t x L : ℝ} {F : Chart n m} {B : Book n}

def sc (P : Panel) (j : ℕ) : ℤ := MovingPanels.get P.cuts j 1
def lambda (P : Panel) (i : Fin n) : ℝ := (sc P i.val : ℝ)/MovingPanels.D
def charge (P : Panel) (i j : ℕ) : ℤ :=
  (1000000*component P i j ^ 2 + (sc P j)^2-1)/(sc P j)^2

def height (B : Book n) (j : Fin n) := (B.extra j:ℝ)/1000000
def level (B : Book n) (j : Fin n) := Rows.coord (B.radius j)
def origin (B : Book n) := (B.base:ℝ)/1000000

def totalH : ℤ := 6266570686577501256039096
def unit : ℤ := 499995*10^24
def pay (B : Book n) (j : Fin n) : ℤ := 39895*(totalH-B.low j)
def cost (P : Panel) : ℤ := (P.last[0]?).getD 0

def priceTest (F : Chart n m) (B : Book n) : Prop :=
  0 ≤ B.base ∧ (∀ i, 0 ≤ B.extra i) ∧
  (B.base * unit + ∑ j, pay B j * B.extra j)*MovingPanels.D ≤
    cost F.panel * 1000000 * unit

def rowTest (F : Chart n m) (B : Book n) : Prop :=
  ∀ i : Fin (m+1),
    (∀ j : Fin n, 0 < sc F.panel j.val ∧
      1000000*component F.panel i.val j.val ^ 2 ≤
        charge F.panel i.val j.val * sc F.panel j.val ^ 2) ∧
    (∑ j : Fin n, charge F.panel i.val j.val) ≤
      B.base + ∑ j, if hit (F.right j) (F.pick j) i then B.extra j else 0

def areaTest (B : Book n) : Prop :=
  ∀ j, B.radius j ≤ 40990 ∧ Rows.areaCheck (B.radius j) (B.low j) (B.low j+6)

def cutTest (F : Chart n m) (B : Book n) : Prop :=
  ∀ j, let z := 10*(B.radius j + (F.speed j:ℤ))+1
       Zone.bracket F.axis F.den F.leftEnd F.rightEnd (if F.right j then z else -410000)
         (if F.right j then 410000 else -z) (F.cut j) = true

instance (F : Chart n m) (B : Book n) : Decidable (priceTest F B) := by
  unfold priceTest
  infer_instance
instance (F : Chart n m) (B : Book n) : Decidable (rowTest F B) := by
  unfold rowTest
  infer_instance
instance (B : Book n) : Decidable (areaTest B) := by
  unfold areaTest
  infer_instance
instance (F : Chart n m) (B : Book n) : Decidable (cutTest F B) := by
  unfold cutTest
  infer_instance

theorem scaled_row {P : Panel} {i : Fin (m+1)} {j : Fin n}
    (hs : 0 < sc P j.val)
    (h : 1000000*component P i.val j.val ^ 2 ≤ charge P i.val j.val * sc P j.val ^ 2) :
    (qentry P i j / lambda P j)^2 ≤ (charge P i.val j.val:ℝ)/1000000 := by
  have hh : (0:ℝ) < sc P j.val := by exact_mod_cast hs
  unfold qentry lambda
  rw [div_div_div_cancel_right₀ D_positive.ne',div_pow,
    div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (1000000:ℝ)]
  exact_mod_cast h

theorem scaled_rows (hr : rowTest F B) (i : Fin (m+1)) :
    (∑ j : Fin n, (qentry F.panel i j / lambda F.panel j)^2) ≤
      origin B + ∑ j, if hit (F.right j) (F.pick j) i then height B j else 0 := by
  refine le_trans (Finset.sum_le_sum (fun j _ => scaled_row ((hr i).1 j).1 ((hr i).1 j).2)) ?_
  have h := div_le_div_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr (hr i).2)
    (by norm_num : (0:ℝ) ≤ 1000000)
  push_cast at h
  rw [add_div,Finset.sum_div,Finset.sum_div] at h
  simpa only [height,origin,ite_div,zero_div] using h

theorem tail (hp : p.σ = 5) (ha : areaTest B) (j : Fin n) :
    Outer.Q p (level B j) ≤ (pay B j : ℝ)/unit := by
  have he := (Rows.area_bound (ha j).2).1
  have hr : (B.radius j:ℝ) ≤ 40990 := by exact_mod_cast (ha j).1
  refine le_trans (Fill.tail hp (by unfold level Rows.coord; linarith only [hr]) he) ?_
  unfold pay totalH unit
  push_cast
  exact le_of_eq (by ring)

theorem bound_price (hp : p.σ = 5) (h : priceTest F B) (ha : areaTest B) :
    origin B + ∑ j, Outer.Q p (level B j)*height B j ≤ raw F.panel := by
  have hu : (0:ℝ) < unit := by norm_num [unit]
  have h' := (Int.cast_le (R:=ℝ)).mpr h.2.2
  push_cast at h'
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (tail hp ha j)
      (div_nonneg (by exact_mod_cast (h.2.1 j)) (by norm_num : (0:ℝ) ≤ 1000000)))) ?_
  change (B.base:ℝ)/1000000 + ∑ j, ((pay B j:ℝ)/unit)*((B.extra j:ℝ)/1000000) ≤
    (cost F.panel:ℝ)/MovingPanels.D
  rw [show (B.base:ℝ)/1000000 = ((B.base:ℝ)*unit)/(1000000*unit) by field_simp; try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
      Finset.sum_congr rfl (show ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ((pay B j:ℝ)/unit)*((B.extra j:ℝ)/1000000) =
        (pay B j:ℝ)*B.extra j/(1000000*unit) from fun j _ => by
          rw [div_mul_div_comm,mul_comm (unit:ℝ)]),
      ←Finset.sum_div,←add_div,div_le_div_iff₀ (by positivity) D_positive]
  simpa only [mul_assoc] using h'

theorem placed (ht : t ∈ Icc (0:ℝ) 1) (hc : cutTest F B)
    (hd : 0 < F.axis.d) (ha : 1 ≤ F.axis.value) (hh : |x| ≤ F.axis.value)
    (hd' : 0 < F.den) (hx : (F.leftEnd:ℝ)/F.den ≤ x) (hy : x ≤ (F.rightEnd:ℝ)/F.den)
    (hv : ∀ i, |v i| ≤ (F.speed i:ℝ)/1000) (j : Fin n) :
    if F.right j then level B j < curve (F.cut j) x + t*v j
    else curve (F.cut j) x + t*v j < -level B j := by
  have he := Zone.bracket_sound hd ha hh hd' hx hy (hc j)
  have htv : |t*v j| ≤ (F.speed j:ℝ)/1000 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2) (hv j)
  unfold level Rows.coord
  split
  · next h =>
    simp only [h,↓reduceIte] at he
    push_cast at he
    linarith only [he.1,(abs_le.mp htv).1]
  next h =>
    simp only [h,↓reduceIte] at he
    push_cast at he
    linarith only [he.2,(abs_le.mp htv).2]

theorem combined (hp : p.σ = 5) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : rowTest F B) (h : priceTest F B) (ha : areaTest B) (hc : cutTest F B)
    (hd : 0 < F.axis.d) (he : 1 ≤ F.axis.value) (hh : |x| ≤ F.axis.value)
    (hd' : 0 < F.den) (hx : (F.leftEnd:ℝ)/F.den ≤ x) (hy : x ≤ (F.rightEnd:ℝ)/F.den)
    (hv : ∀ i, |v i| ≤ (F.speed i:ℝ)/1000)
    (r : Grid C F.pick (fun j => curve (F.cut j) x) v) (b : Partition L C (edges C)) :
    (∑ i, ∫ y in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      (∑ j : Fin n, (qentry F.panel i j / lambda F.panel j)^2)*dens p y) ≤ raw F.panel := by
  exact le_trans (bound (d:=origin B) (u:=height B) (s:=F.right) (z:=level B) p r b ht
    (div_nonneg (by exact_mod_cast h.1) (by norm_num : (0:ℝ) ≤ 1000000))
    (fun j => div_nonneg (by exact_mod_cast h.2.1 j) (by norm_num : (0:ℝ) ≤ 1000000))
    (scaled_rows hr) (placed ht hc hd he hh hd' hx hy hv)) (bound_price hp h ha)

end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end
end

-- V14NewGramAbstractData
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
open Central Parameters Zone MovingPanels
set_option maxHeartbeats 260000000
set_option maxRecDepth 62000
set_option Elab.async false

def longSpeed : Fin 11 → ℕ := ![450,350,160,100,80,65,80,100,160,350,450]

def localChart : Chart 11 12 := ⟨longSel,fun i => decide (6 ≤ i.val),longSpeed,
  fun i => Local13.cuts (Rows.Thirteen.free i),phaseB,2,-1,1,panel_local_0⟩

def wideChart (k : Fin 4) : Chart 11 12 := ⟨longSel,fun i => decide (6 ≤ i.val),longSpeed,
  fun i => Wide13.cuts (Rows.Thirteen.free i),phaseB,8,3*(k.val:ℤ)-6,3*((k.val:ℤ)+1)-6,
  MovingPanels.thirteen k⟩

def shortChart (k : Fin 32) : Chart 8 11 := ⟨shortSel,fun i => decide (4 ≤ i.val),
  Rows.Twelve.velocity,fun i => Arc.cuts (Rows.Twelve.free i),phaseA,Zone.den,
    Zone.start k.val,Zone.start (k.val+1),MovingPanels.twelve k⟩

def localBook : Book 11 :=
  ⟨3252228,
    ![277099819044770659616, 1401312683709908, 214659455754, 582257067, 17882622, 4103469, 20507202, 582908359, 214659754824, 1401312683871224, 277099819044932304554],
    ![39918, 31619, 24006, 16770, 9881, 3227, 9881, 16770, 24006, 31619, 39918],
    ![6266570686577492349608712, 6266570684978222270831191, 6266560803089375969239162, 6261579214959125802834861, 5964947292214799460150220, 3016300980338106716130003, 5964947292214799460150220, 6261579214959125802834861, 6266560803089375969239162, 6266570684978222270831191, 6266570686577492349608712]⟩

def wideBook : Fin 4 → Book 11 := ![
  ⟨3287957,
    ![335890959458015280622, 1614056012831575, 237173890756, 622741243, 18735025, 4207629, 19553366, 545283188, 194382937045, 1217374635388375, 228774028848390629365],
    ![40000, 31695, 24077, 16836, 9944, 3289, 9760, 16643, 23871, 31474, 39763],
    ![6266570686577493459221577, 6266570685128286356168366, 6266561480651892581841388, 6261812128792420077102867, 5973775932239022134376312, 3066441999484487745266391, 5947362826726155418179784, 6261100994073676484120581, 6266559380241824101098887, 6266570684648673031881972, 6266570686577489810943884]⟩,
  ⟨3263919,
    ![295428056035880723396, 1468807107953001, 221903022673, 595420847, 18161754, 4137712, 20184177, 570059602, 207664536776, 1337012884598792, 259930729800538269216],
    ![39921, 31621, 24008, 16772, 9883, 3229, 9822, 16707, 23940, 31548, 39842],
    ![6266570686577492392818196, 6266570684982359082146842, 6266560822815363009564381, 6261586425714460328278823, 5965230965734655085945474, 3017924745289128523274182, 5956477439498951724264739, 6261347058884988050319263, 6266560130435869574269306, 6266570684824380736467291, 6266570686577491183037141]⟩,
  ⟨3240749,
    ![259931697668395014866, 1337016540134136, 207664639815, 569412662, 17608360, 4069692, 20835453, 596075106, 221902947766, 1468803584002602, 295427091031291763403],
    ![39842, 31548, 23940, 16707, 9822, 3169, 9883, 16772, 24008, 31621, 39921],
    ![6266570686577491183037141, 6266570684824380736467291, 6266560130435869574269306, 6261347058884988050319263, 5956477439498951724264739, 2969030045673488959965708, 5965230965734655085945474, 6261586425714460328278823, 6266560822815363009564381, 6266570684982359082146842, 6266570686577492392818196]⟩,
  ⟨3218436,
    ![228781356267593807519, 1217403257657401, 194385864469, 544648707, 17074048, 4003499, 21508054, 623396852, 237170395907, 1614019389585489, 335880586708559692240],
    ![39763, 31474, 23871, 16643, 9760, 3109, 9944, 16836, 24077, 31695, 40000],
    ![6266570686577489810943884, 6266570684648673031881972, 6266559380241824101098887, 6261100994073676484120581, 5947362826726155418179784, 2919762059274320835214556, 5973775932239022134376312, 6261812128792420077102867, 6266561480651892581841388, 6266570685128286356168366, 6266570686577493459221577]⟩]

def shortBook : Fin 32 → Book 8 := ![
  ⟨2772418,
    ![10968987932243, 7639497452, 76561610, 8091831, 8287251, 80873624, 8391546574, 12612054731977],
    ![27444, 20038, 13043, 6347, 6452, 13152, 20153, 27567],
    ![6266570432985988491319546, 6266186302071473493187919, 6209599134260028802580744, 4986320095013960415888691, 5032608896836976316703911, 6213126579301355356220316, 6266222048092819312077807, 6266570466014858265898987]⟩,
  ⟨2780768,
    ![9547450997300, 6959560203, 72518200, 7895535, 8482139, 85474440, 9223883373, 14512622564303],
    ![27322, 19924, 12934, 6241, 6559, 13263, 20271, 27693],
    ![6266570395510880680901582, 6266147461291711071806447, 6205865287323051335995885, 4938322000100441903562570, 5078506433577948673079904, 6216516789138844189541836, 6266255439446722203051772, 6266570495510303660256206]⟩,
  ⟨2789611,
    ![8316639253330, 6344430829, 68724726, 7705899, 8684711, 90385921, 10145664933, 16712727239139],
    ![27200, 19809, 12826, 6136, 6666, 13374, 20389, 27820],
    ![6266570352691035485093305, 6266104536186200400722135, 6201952097779790082252220, 4889507886781282512499201, 5123133475712115468584505, 6219713129495413947283656, 6266285784160328282887001, 6266570521353133155626167]⟩,
  ⟨2798946,
    ![7250153656448, 5787580344, 65163930, 7522615, 8895344, 95631751, 11167153445, 19261528179784],
    ![27078, 19695, 12717, 6030, 6772, 13485, 20507, 27946],
    ![6266570303793300087921157, 6266057943667866887381776, 6197776602315725989744705, 4838936279157902444352919, 5166105743111869020804152, 6222725202041568730920411, 6266313344856531202292622, 6266570543625682249740532]⟩,
  ⟨2808766,
    ![6325354508585, 5283169157, 61819846, 7345400, 9114452, 101237590, 12299856329, 22216556387790],
    ![26956, 19581, 12608, 5925, 6879, 13597, 20625, 28073],
    ![6266570247988205247020568, 6266006973256885824392494, 6193363062929004429611460, 4787550672265935766180288, 5208249910855108372887498, 6225587021721660360296966, 6266338363021477693688349, 6266570563115114423071992]⟩,
  ⟨2819075,
    ![5522811570362, 4825971235, 58677701, 7173967, 9342445, 107231257, 13556684935, 25645189913954],
    ![26834, 19467, 12500, 5819, 6986, 13708, 20743, 28199],
    ![6266570184337912378738260, 6265951242578173938466963, 6188744073169570339317455, 4734362368658541637093923, 5249171399072420670571090, 6228256405458624322720432, 6266361060564379647430138, 6266570579890518876590058]⟩,
  ⟨2829866,
    ![4825836912498, 4411306915, 55723815, 7008065, 9579777, 113642922, 14952134393, 29626399618806],
    ![26712, 19352, 12391, 5714, 7093, 13819, 20861, 28325],
    ![6266570111782734154236110, 6265889780296405622444357, 6183822435403748234220651, 4680366044645331973991918, 5288887488086008129269180, 6230768172774072251027753, 6266381641275006893506271, 6266570594443536246857359]⟩,
  ⟨2841141,
    ![4220087817861, 4034983334, 52945517, 6847441, 9826920, 120505318, 16502487655, 34252810719042],
    ![26590, 19238, 12282, 5608, 7199, 13930, 20979, 28452],
    ![6266570029126070501011744, 6265823206297179308835709, 6178627605015804354031630, 4624525179457188740418680, 5327061398088555569166663, 6233130465814991391680225, 6266400292184457676140500, 6266570607153656089259881]⟩,
  ⟨2852898,
    ![3693228255634, 3693241608, 50331070, 6691853, 10084366, 127853990, 18226046940, 39633142287450],
    ![26468, 19124, 12174, 5503, 7306, 14041, 21096, 28578],
    ![6266569935017585729755231, 6265750528525798960927623, 6173198640751046025983659, 4567886447884331829149222, 5364431642129864401635727, 6235351085101266195913013, 6266417048615530427209003, 6266570618072847593290502]⟩,
  ⟨2865135,
    ![3234640271494, 3382709988, 47869587, 6541079, 10352647, 135727531, 20143396320, 45895102003087],
    ![26346, 19009, 12065, 5397, 7413, 14153, 21214, 28704],
    ![6266569827934434839950038, 6265670502059538630731277, 6167422135848027394164435, 4509365041037603662421849, 5400651455044823744547564, 6237455707280944812276930, 6266432353187199900149406, 6266570627527400635846577]⟩,
  ⟨2877849,
    ![2835178221798, 3100362241, 45550969, 6394907, 10632316, 144167884, 22277699978, 53188814836255],
    ![26224, 18895, 11956, 5292, 7520, 14264, 21332, 28831],
    ![6266569706160327780268887, 6265583955965169202881197, 6161333645695426432048569, 4450060293396473145585149, 5435740180192110028561542, 6239413947140044061396812, 6266446199599400689059341, 6266570635768875514425882]⟩,
  ⟨2891039,
    ![2486959097883, 2843480688, 43365847, 6253132, 10923959, 153220646, 24655041309, 61690884335969],
    ![26102, 18781, 11848, 5186, 7626, 14375, 21450, 28957],
    ![6266569567762199425414579, 6265489622630521069235518, 6154979738969928482365302, 4388838788994483987213430, 5469405113663252863513235, 6241252017822797524449894, 6266458719804966673088305, 6266570642835512760048233]⟩,
  ⟨2904706,
    ![2183183259018, 2609623332, 41305530, 6115554, 11228197, 162935407, 27304808606, 71609221484379],
    ![25980, 18666, 11739, 5081, 7733, 14486, 21568, 29084],
    ![6266569410564230145826756, 6265385913995427149944118, 6148228639355620261626148, 4326853015480884165373204, 5502301419283446241218147, 6242976443579861686700282, 6266470034524399357441682, 6266570648987577483305431]⟩,
  ⟨2918846,
    ![1917981288105, 2396594647, 39361929, 5981995, 11545688, 173366129, 30260133751, 83188783696577],
    ![25858, 18552, 11630, 4975, 7840, 14597, 21686, 29210],
    ![6266569232118936949042150, 6265273932408622474541404, 6141123023687572554953616, 4262920784959804388385296, 5534126808788881419682582, 6244593453801467349221423, 6266480254132592200863684, 6266570654255904224479425]⟩,
  ⟨2933458,
    ![1686283201886, 2202419567, 37527547, 5852275, 11877127, 184571564, 33558391429, 96718383663294],
    ![25736, 18438, 11522, 4870, 7947, 14709, 21804, 29336],
    ![6266569029675028111917499, 6265152065698194567194588, 6133718134635116569651990, 4198248052963319409672905, 5564902048582753442359675, 6246122202154227403022221, 6266489479482103386067651, 6266570658803061183699992]⟩,
  ⟨2948544,
    ![1483706491693, 2025320340, 35795407, 5726222, 12223245, 196615698, 37241767834, 112538796017508],
    ![25614, 18324, 11413, 4764, 8053, 14820, 21922, 29463],
    ![6266568800141684843751988, 6265019510181940981066529, 6125861478314076886068503, 4131603856485974171623900, 5594374863394659562600878, 6247541098728951344854302, 6266497802666922041652048, 6266570662754137201011231]⟩,
  ⟨2964101,
    ![1306460160640, 1863695935, 34159013, 5603680, 12584823, 209568265, 41357909134, 131052423140524],
    ![25492, 18209, 11304, 4659, 8160, 14931, 22040, 29589],
    ![6266568540048901655716910, 6264874085387003015536280, 6117603995302841477323589, 4064247744678144833890535, 5623122428308358947865555, 6248869639814078429929636, 6266505307730480151661015, 6266570666131161687585699]⟩,
  ⟨2980127,
    ![1151262552276, 1716103620, 32612336, 5484494, 12962684, 223505292, 45960661119, 152734789358381],
    ![25370, 18095, 11196, 4553, 8267, 15042, 22158, 29715],
    ![6266568245503482587773439, 6264717388161897702771552, 6109010889776056262615719, 3994900144690154975360336, 5650883357233546519593000, 6250112966370193646398485, 6266512071321474420053855, 6266570669040350608954911]⟩,
  ⟨2996623,
    ![1015270960203, 1581242601, 31149755, 5368517, 13357707, 238509696, 51110912767, 178148241534641],
    ![25248, 17981, 11087, 4448, 8374, 15153, 22275, 29842],
    ![6266567912140253078002760, 6264547213545209517547172, 6099906415659494690895556, 3924874126803493449297354, 5677679238405096125076551, 6251275970886436530795509, 6266518114313995737369537, 6266570671563335845880317]⟩,
  ⟨3013586,
    ![896021190213, 1457939386, 29766037, 5255612, 13770814, 254671983, 56877558979, 207958330402451],
    ![25127, 17866, 10978, 4343, 8480, 15265, 22393, 29968],
    ![6266567538350786627201624, 6264360810444487799597249, 6090351045091521091721801, 3853527663775805075920807, 5703294465439490900473934, 6252372771900691875555141, 6266523603217732646101593, 6266570673715624664566250]⟩,
  ⟨3031019,
    ![791375630100, 1345134750, 28456305, 5145643, 14202987, 272090958, 63338600929, 242953345018685],
    ![25005, 17752, 10870, 4237, 8587, 15376, 22511, 30095],
    ![6266567112519583200476643, 6264160273755887554435882, 6080421357087245513041899, 3780169620606375320938577, 5728233965342046217011010, 6253388238334886888069320, 6266528541603433591401562, 6266570675579803181379062]⟩,
  ⟨3048918,
    ![699478668266, 1241872043, 27216023, 5038482, 14655270, 290874559, 70582404464, 284067626060522],
    ![24883, 17638, 10761, 4132, 8694, 15487, 22629, 30221],
    ![6266566631426207642599716, 6263942829433383283374556, 6069915636521767470337119, 3706192634967663326473478, 5752273552360048249074451, 6254336695559625480165910, 6266532982212335437305789, 6266570677168047397714115]⟩,
  ⟨3067287,
    ![618718390458, 1147286810, 26040951, 4934006, 15128769, 311140747, 78709138889, 332409506567972],
    ![24761, 17524, 10652, 4026, 8801, 15598, 22747, 30347],
    ![6266566088222502951712883, 6263707174491246248996742, 6058905283361320161848607, 3630197599867753562485795, 5775435089722734596149679, 6255222128952283901852151, 6266536972995858900034856, 6266570678531913455898916]⟩,
  ⟨3086122,
    ![547693600829, 1060597450, 24927137, 4832102, 15624659, 333018514, 87832422609, 389294730509840],
    ![24639, 17409, 10544, 3921, 8907, 15709, 22865, 30474],
    ![6266565475254900969979977, 6263449586370174638799849, 6047479790867166343017203, 3553629576905190155858392, 5797535866757201675388575, 6256048319106871696087041, 6266540557523571725322788, 6266570679710946612716457]⟩,
  ⟨3105423,
    ![485185413846, 981096887, 23870895, 4732657, 16144185, 356648963, 98081207768, 456286396649560],
    ![24517, 17295, 10435, 3815, 9014, 15820, 22983, 30600],
    ![6266564783975255210669833, 6263173046547298175928046, 6035408583945669492101652, 3475042828136213094451141, 5819014525581900853404272, 6256818850087682282031140, 6266543775359087849812964, 6266570680713535334110009]⟩,
  ⟨3125195,
    ![430132799823, 908145104, 22868787, 4635561, 16688676, 382186542, 109601940804, 535242929582852],
    ![24395, 17181, 10326, 3710, 9121, 15932, 23101, 30727],
    ![6266564004842487599833311, 6262873815317166883113207, 6022775515929007372750290, 3395934017463590296142957, 5839680350827839279618866, 6257543360758511226972679, 6266546662406165714368774, 6266570681579143369153012]⟩,
  ⟨3145433,
    ![381611515211, 841162481, 21917593, 4540716, 17259539, 409800380, 122561039675, 628375626701731],
    ![24273, 17066, 10218, 3604, 9228, 16043, 23219, 30853],
    ![6266563127214183717456810, 6262547247113510506789478, 6009684657558079922912112, 3314811756996743019588559, 5859554999656716534237468, 6258212151861120911623202, 6266549251227132938542367, 6266570682314269764125340]⟩,
  ⟨3166141,
    ![338815914183, 779623788, 21014313, 4448022, 17858275, 439675770, 137147733821, 738317565648614],
    ![24151, 16952, 10109, 3499, 9334, 16154, 23337, 30979],
    ![6266562139227198719509692, 6262197202334809453912586, 5995873521175340950046063, 3233223266775918564490509, 5878484956172502600894671, 6258834963273018060000040, 6266551571335634620017426, 6266570682943534187887888]⟩,
  ⟨3187317,
    ![301043239681, 723052832, 20156139, 4357384, 18486476, 472015833, 153577322837, 868206519325636],
    ![24029, 16838, 10000, 3393, 9441, 16265, 23455, 31106],
    ![6266561027666258645382764, 6261819026651936540626796, 5981440066613041014657118, 3149632677729384276861745, 5896848619427881028328377, 6259414670357212427544614, 6266553649465578524068480, 6266570683485783481306062]⟩,
  ⟨3208964,
    ![267680063092, 671017640, 19340445, 4268714, 19145838, 507043310, 172094921116, 1021784707078254],
    ![23907, 16723, 9892, 3288, 9548, 16376, 23572, 31232],
    ![6266559777819459011972599, 6261406949741214531494774, 5966504724064624765782915, 3065636493499262690176009, 5914485072388371031568200, 6259953990479952809338273, 6266555494904701923225167, 6266570683945411760270567]⟩,
  ⟨3231083,
    ![238190569835, 623126137, 18564773, 4181924, 19838169, 545002615, 192979763124, 1203518477581623],
    ![23785, 16609, 9783, 3182, 9655, 16488, 23690, 31358],
    ![6266558373319474211480254, 6260965942374785739966035, 5950769895950007578979285, 2979655720059339330276769, 5931415358073888121273180, 6260459843701238923267680, 6266557160948412398208552, 6266570684338100434375460]⟩,
  ⟨3247657,
    ![212105288828, 578751860, 17803653, 4093652, 20603167, 586436483, 216557316119, 1418660636653553],
    ![23663, 16495, 9674, 3077, 9761, 16599, 23808, 31485],
    ![6266556795969197009872812, 6260490238599981305061171, 5934349424795758815349880, 2893334645571706389962721, 5947511597706478187527539, 6260925636963973920236873, 6266558650745858932514797, 6266570684675839692170467]⟩]

def Cert (F : Chart n m) (B : Book n) := rowTest F B ∧ priceTest F B ∧ cutTest F B ∧ areaTest B
instance (F : Chart n m) (B : Book n) : Decidable (Cert F B) := by
  unfold Cert
  infer_instance

theorem testA : areaTest localBook := by decide +kernel
theorem testC : cutTest localChart localBook := by decide +kernel
theorem testR : rowTest localChart localBook := by decide +kernel
theorem testP : priceTest localChart localBook := by decide +kernel
theorem local_checked : Cert localChart localBook := ⟨testR,testP,testC,testA⟩
theorem wide_checked : ∀ k, Cert (wideChart k) (wideBook k) := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end
end

-- V14NewGramAbstractRun0
section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
set_option maxHeartbeats 320000000
set_option maxRecDepth 62000
set_option Elab.async false
theorem checked0 : Cert (shortChart 0) (shortBook 0) := by decide +kernel
theorem checked1 : Cert (shortChart 1) (shortBook 1) := by decide +kernel
theorem checked2 : Cert (shortChart 2) (shortBook 2) := by decide +kernel
theorem checked3 : Cert (shortChart 3) (shortBook 3) := by decide +kernel
theorem checked4 : Cert (shortChart 4) (shortBook 4) := by decide +kernel
theorem checked5 : Cert (shortChart 5) (shortBook 5) := by decide +kernel
theorem checked6 : Cert (shortChart 6) (shortBook 6) := by decide +kernel
theorem checked7 : Cert (shortChart 7) (shortBook 7) := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end

-- V14NewGramAbstractRun8
section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
set_option maxHeartbeats 320000000
set_option maxRecDepth 62000
set_option Elab.async false
theorem checked8 : Cert (shortChart 8) (shortBook 8) := by decide +kernel
theorem checked9 : Cert (shortChart 9) (shortBook 9) := by decide +kernel
theorem checked10 : Cert (shortChart 10) (shortBook 10) := by decide +kernel
theorem checked11 : Cert (shortChart 11) (shortBook 11) := by decide +kernel
theorem checked12 : Cert (shortChart 12) (shortBook 12) := by decide +kernel
theorem checked13 : Cert (shortChart 13) (shortBook 13) := by decide +kernel
theorem checked14 : Cert (shortChart 14) (shortBook 14) := by decide +kernel
theorem checked15 : Cert (shortChart 15) (shortBook 15) := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end

-- V14NewGramAbstractRun16
section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
set_option maxHeartbeats 320000000
set_option maxRecDepth 62000
set_option Elab.async false
theorem checked16 : Cert (shortChart 16) (shortBook 16) := by decide +kernel
theorem checked17 : Cert (shortChart 17) (shortBook 17) := by decide +kernel
theorem checked18 : Cert (shortChart 18) (shortBook 18) := by decide +kernel
theorem checked19 : Cert (shortChart 19) (shortBook 19) := by decide +kernel
theorem checked20 : Cert (shortChart 20) (shortBook 20) := by decide +kernel
theorem checked21 : Cert (shortChart 21) (shortBook 21) := by decide +kernel
theorem checked22 : Cert (shortChart 22) (shortBook 22) := by decide +kernel
theorem checked23 : Cert (shortChart 23) (shortBook 23) := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end

-- V14NewGramAbstractRun24
section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
set_option maxHeartbeats 320000000
set_option maxRecDepth 62000
set_option Elab.async false
theorem checked24 : Cert (shortChart 24) (shortBook 24) := by decide +kernel
theorem checked25 : Cert (shortChart 25) (shortBook 25) := by decide +kernel
theorem checked26 : Cert (shortChart 26) (shortBook 26) := by decide +kernel
theorem checked27 : Cert (shortChart 27) (shortBook 27) := by decide +kernel
theorem checked28 : Cert (shortChart 28) (shortBook 28) := by decide +kernel
theorem checked29 : Cert (shortChart 29) (shortBook 29) := by decide +kernel
theorem checked30 : Cert (shortChart 30) (shortBook 30) := by decide +kernel
theorem checked31 : Cert (shortChart 31) (shortBook 31) := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end

-- V14NewGramAbstractShort
section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Layer
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option Elab.async false
theorem short_checked (k : Fin 32) : Cert (shortChart k) (shortBook k) := by
  fin_cases k
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
end Wits.Gaussian.V14.Outer.Debit.Moving.Layer

end

-- V14NewGramAbstractTwelve
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters Zone MovingPanels Trial Layer
set_option maxHeartbeats 17500000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {v : Fin 8 → ℝ}

theorem Short.cap (hv : Short v) (i : Fin 8) : |v i| ≤ 0.415 := by
  have h : ∀ j, Rows.Twelve.velocity j ≤ 415 := by decide +kernel
  have h' : (Rows.Twelve.velocity i:ℝ) ≤ 415 := by exact_mod_cast h i
  exact (hv i).trans (by linarith only [h'])

theorem short_range (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ)
    (hr : θ ≤ 3.355*(k.val+1)/32) : 0 ≤ θ ∧ θ ≤ 3.355 := by
  have hk : (k.val:ℝ) ≤ 31 := by exact_mod_cast (show k.val ≤ 31 by omega)
  have hn : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  exact ⟨by linarith only [hl,hn],by linarith only [hr,hk]⟩

theorem short_allowance (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Allowance p (MovingPanels.twelve k) (arcLambda k) (shortTrial k θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have ht : |Arc.argument θ| ≤ phaseA.value :=
    phase_ellipse ha (hb.trans (by norm_num))
  have hx : (Zone.start k.val:ℝ)/Zone.den ≤ Arc.argument θ := by
    unfold Zone.start Zone.den Arc.argument
    push_cast
    norm_num
    linarith only [hl]
  have hy : Arc.argument θ ≤ (Zone.start (k.val+1):ℝ)/Zone.den := by
    unfold Zone.start Zone.den Arc.argument
    push_cast
    norm_num
    linarith only [hr]
  have h := short_grid ha hb k hv.cap
  have h' := short_ends θ
  have b := partition (L:=44) h h'.1 h'.2
  obtain ⟨hr',hp',hc,hb'⟩ := short_checked k
  intro t ht'
  exact combined (F:=shortChart k) (B:=shortBook k) hp ht' hr' hp' hb' hc
    (by change 0 < phaseA.d; decide)
    (by change 1 ≤ phaseA.value; norm_num [phaseA,Axis.value]) ht
    (by change (0:ℤ) < Zone.den; decide) hx hy hv h b

theorem short_controls (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Controls p (shortCuts θ) v (shortTrial k θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have h := short_ends θ
  have e := arc_scales hp k hl hr
  exact controls (L:=44) hp (by norm_num) (Entry.twelve k) (short_grid ha hb k hv.cap) h.1 h.2
    (fun j => (e j).2.1) (fun j => (e j).2.2.2) (fun i => twelve_shift k i v)
    (short_allowance hp hv k hl hr)

theorem short_price (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (f : Forms p (MovingPanels.twelve k) (arcLambda k) v (shortTrial k θ v)) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have h := short_ends θ
  exact settle (all_twelve hp k hl hr) hv.cap (short_grid ha hb k hv.cap) h.1 h.2
    (fun i => twelve_shift k i v) (short_allowance hp hv k hl hr) f

theorem short_exists (hp : p.σ = 5) (hv : Short v) (hl : 0 ≤ θ) (hr : θ ≤ phase+0.060) :
    ∃ k : Fin 32, 3.355*k.val/32 ≤ θ ∧ θ ≤ 3.355*(k.val+1)/32 ∧
      Controls p (shortCuts θ) v (shortTrial k θ v) ∧
      (Forms p (MovingPanels.twelve k) (arcLambda k) v (shortTrial k θ v) →
        Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35) := by
  obtain ⟨k,ha,hb,_⟩ := cover_twelve hp hl hr
  exact ⟨k,ha,hb,short_controls hp hv k ha hb,short_price hp hv k ha hb⟩

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractLong
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters Zone MovingPanels Trial Layer
set_option maxHeartbeats 17500000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {v : Fin 11 → ℝ}

def Long (v : Fin 11 → ℝ) := ∀ i, |v i| ≤ (longSpeed i:ℝ)/1000

theorem Long.cap (hv : Long v) (i : Fin 11) : |v i| ≤ 0.45 := by
  have h : ∀ i, longSpeed i ≤ 450 := by decide +kernel
  have h' : (longSpeed i:ℝ) ≤ 450 := by exact_mod_cast h i
  exact (hv i).trans (by linarith only [h'])

theorem local_allowance (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (hv : Long v) :
    Allowance p panel_local_0 Common.lam (localTrial θ v) := by
  have ht : |Local13.argument θ| ≤ phaseB.value := by
    apply (small_argument (hθ.trans (by norm_num))).trans
    norm_num [phaseB,Axis.value]
  have hx : ((-1:ℤ):ℝ)/((2:ℤ):ℝ) ≤ Local13.argument θ := by
    change _ ≤ (θ-phase)/0.004
    norm_num
    linarith only [(abs_le.mp hθ).1]
  have hy : Local13.argument θ ≤ ((1:ℤ):ℝ)/((2:ℤ):ℝ) := by
    change (θ-phase)/0.004 ≤ _
    norm_num
    linarith only [(abs_le.mp hθ).2]
  have h := local_grid hθ hv.cap
  have h' := actual_ends (Local13.argument θ)
  have b := partition (L:=49.4) h h'.1 h'.2
  obtain ⟨hr,hp',hc,ha⟩ := local_checked
  intro t ht'
  exact combined (F:=localChart) (B:=localBook) hp ht' hr hp' ha hc (by decide)
    (by change 1 ≤ phaseB.value; norm_num [phaseB,Axis.value]) ht (by decide) hx hy hv h b

theorem wide_allowance (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (hv : Long v)
    (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) :
    Allowance p (MovingPanels.thirteen k) (wideLambda k) (wideTrial θ v) := by
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
  have hx : ((3*(k.val:ℤ)-6:ℤ):ℝ)/((8:ℤ):ℝ) ≤ Wide13.argument θ := by
    change _ ≤ (θ-phase)/0.16
    push_cast
    norm_num
    linarith only [hl]
  have hy : Wide13.argument θ ≤ ((3*((k.val:ℤ)+1)-6:ℤ):ℝ)/((8:ℤ):ℝ) := by
    change (θ-phase)/0.16 ≤ _
    push_cast
    norm_num
    linarith only [hr]
  have h := wide_grid hθ hv.cap
  have h' := wide_ends θ
  have b := partition (L:=49.4) h h'.1 h'.2
  obtain ⟨hr',hp',hc,ha⟩ := wide_checked k
  intro t ht'
  exact combined (F:=wideChart k) (B:=wideBook k) hp ht' hr' hp' ha hc
    (by change 0 < phaseB.d; decide)
    (by change 1 ≤ phaseB.value; norm_num [phaseB,Axis.value]) ht
    (by change (0:ℤ) < 8; decide) hx hy hv h b

/-- No integral bound or curvature assumption is needed for this lift. -/
theorem local_controls (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (hv : Long v) :
    Controls p (localCuts θ) v (localTrial θ v) := by
  have h := actual_ends (Local13.argument θ)
  exact controls (L:=49.4) hp (by norm_num) Entry.strong (local_grid hθ hv.cap) h.1 h.2
    Common.lam_pos (fun j => (Common.Full.full hp hθ j).2)
    (fun i => local_shift i v) (local_allowance hp hθ hv)

theorem wide_controls (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (hv : Long v) :
    Controls p (wideCuts θ) v (wideTrial θ v) := by
  obtain ⟨k,hl,hr,_⟩ := cover_wide hp hθ
  have h := wide_ends θ
  have e := wide_scales hp k hl hr
  exact controls (L:=49.4) hp (by norm_num) (Entry.wide k) (wide_grid hθ hv.cap) h.1 h.2
    (fun j => (e j).2.1) (fun j => (e j).2.2.2) (fun i => wide_shift k i v)
    (wide_allowance hp hθ hv k hl hr)

theorem local_price (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (hv : Long v)
    (f : Forms p panel_local_0 Common.lam v (localTrial θ v)) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  have h := actual_ends (Local13.argument θ)
  have r := local_grid hθ hv.cap
  have a := local_allowance hp hθ hv
  exact ⟨settle (all_local hp hθ).1 hv.cap r h.1 h.2 (fun i => local_shift i v) a f,
    settle (all_local hp hθ).2 hv.cap r h.1 h.2 (fun i => local_shift i v) a f⟩

theorem wide_price (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (hv : Long v)
    (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1))
    (f : Forms p (MovingPanels.thirteen k) (wideLambda k) v (wideTrial θ v)) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have h := wide_ends θ
  exact settle (all_wide hp k hl hr) hv.cap (wide_grid hθ hv.cap) h.1 h.2
    (fun i => wide_shift k i v) (wide_allowance hp hθ hv k hl hr) f

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end
