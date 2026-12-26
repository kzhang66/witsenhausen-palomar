/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP52OuterRefit
public import WitsBenchmark.V14PhasePackBoard

@[expose] public section

set_option exponentiation.threshold 2000

-- CP52WideData
/-! Eight integer candidates. These bounds do not identify them with the
force at the corresponding phase. That identification needs a row proof. -/
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open V14.Inward.Reach.Joint Wide PanelEight
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 3200
set_option Elab.async false

def key (i : Fin 8) : Fin 29 := idx ⟨i.val,by omega⟩

def observation (i : Fin 8) := pinned+0.00026*rW (key i)

def candidateBody : Fin 8 → ℤ := ![
  6724333944349661045702009001136003200727990317078897340574826002676667065912039289643144567776970565186905158682628677707083241299326350503194457666171343083008533916987932199438408061254075988496650546914796450371130093250635081024575427334266376411805190760655816209905161602578893727180552598917278373399974747905599441283187525858616303081300031937043369572659804532769,
  6720423660566716835381453169491704195742931918281765254816454846698827427211084409838354957487478040783861542084104850451576262947935499349578163242009763982006441511104791181563994105228824309831983065801792874777959335379941907835448556778177204948660319853110914894630644128846770271863667310490222401866769850508843832071911528767895127794580274334623282609806258504026,
  6710590788087798651232651074576079191234359784953423849164656423757182661614858380988288840724201932190969823643700917912372700806751171495656593805037138917060502620286101049884341202488555647015655944900845197651951378920514695133600278631871113630366445998958035469661082143298492881607610822546650702363868941838027268370627477194959384211009379424891995952183670868052,
  6692957443536542650214534904099471378477034953433383102753803583023597203128215419399252161046026739198759852764313952924105211347080890598662573719540560273683926939335495059558883210492514156672155290103212534267873829969078539912491444721706836522993625673258886930414597251815811702713062410188674509779488092015547600174459813175475120272333248604132542507770958241133,
  6608556855633819739054530727074264598356792809918537657152662465590459987296821684699604700798707352218499623099677257581365951008733848342572862750034960248558806300077160512223167473717180991634105410105305061486672795835120061672415840250453306627837513772030925953926645824211259670863236874112759812687971291850645230188052669415633888492747316111641338940813475694594,
  6573427710783415799624334038444929421065385545253599459099985678457857690202126674846109305429097132082766585129123937673511799996008539740891192913868650925864605712342444127531377408721508025839307253419080528213410599861158921998945087109943503553948108852967080996077200391993011809528426572790641243874972654249502577181145791605458452113673015863254012842257801855135,
  6546147195674128701760381941149595098708727212841042969166440066327286647926957837017477714749355671979025788194265496610944737677331354152090193149062428432628552829392807764687235137170875819758327497464885183223443579675173685511706554044740701727303946281217188718296027609795028049726393834746714903193586184077016173170651279260853446951631366988290773977497169881181,
  6532423574980501880875658570290578616957855245676289528651850850034167655000079111543478027171312847798078764312260868579871569769407634242465019152305040210228014261149323352474931703843786765675032945899885242083749628076319294016797062521513289043967624064791677511514152713232954176621604102924011243806477274942963432201206870625513811898597738938404344829836343870531]

def candidateSeam : Fin 8 → ℤ := ![
  1171653047737383575149082427522078159173191276288003542616722624963174439668869177407554844688435954464032858357796488001103393427611441185635274040318219959565165150084478542937152882777712059739038937476054102248940270344376098151109628140679596328463295053530553113541223387508425037424830909738174300807644699050461262328397710603569528814374248471050105141865522674560780287,
  1062301659480916892860155728146725792249734931512575068636705760972133891792481656865227587824723439111945763415727621347844247497208856933637437247652728395586429144808454416724590279581853085934359846861966114713853726687457538793952678968882530015036171260390456404498732543969497425745534607361364426336068232156565468309248168427809238905694688250240307016663291609167551337,
  833722866515378960674417801493678430402838475413812471919700709669106034280651752893331002807177821035447877138669113858613187179039265579582483845929159197029655637153035948368497363109895661899411796699820625049945306795896848715366688420715025307127971099828521503582656463995437539608019819442630551076446229615521738678347460374654714180517001451556395329774010032255900732,
  511571009018171746552014058888423948079918482584723451416658472715448150670168148607546759555591951964347041559958052300397954148050315987115312997070746629461059444996925373676210038386991296736818840399957959998341834713453434803680628125814689130111130214754741678150049082289023496116200976009114311261287904936887409808705670722541964379599759565510345831941072638506266134,
  -511597927103147184443612124325806169422766546474858815896961360556352980169747274314914496919062997494681193952970156488886751714499614796857851460833933207668958403499456752552219348204857767928792158546792399269702146288874087903139796841473001716308520883535488496870337938364050355651297260139682570137238034478887043495584507799114514782694910506751504358264562342416260938,
  -833750271332276531010606402268424724867196787330026911382132196717286518035366850186305812532303357828149514583156400628364369571788736910360770240648508109002896523356844894861040592878216566802519981226898027322382647924181199469317940164178814501053530605656164020093353150971227905709442009544781370094084731792005207366532918599574000482037366352678590580785607343666676738,
  -1062329551125787852542618528061339903042997253812329975727652325919919280838352398301723259883208518604290793369200198022123108266846464634489809050704783603803953778946559328339949075286229372223781896462824287053301261524845994937757869029991992185894738330936275934794567153969370761439494249531424063049868628071927057813219796133883311831458243127013845176794701482809219039,
  -1171681213830628005422262305362324125536334724200515412224769184888324653902739070117770792747278880223245015484960403340669639374177789284158074375652872104990924147783436717861150147274217916591119900165767567684261634911988416870909216808642752771684805557570609875470541851018576195542577337147237319950551507036608986847642827776760034432320121924005529385684371699475381471]

def candidateForce : Fin 8 → ℤ := ![
  152407991748444331229788118842613457162951017699468727257726864464747000804594061886575698537157301321539920811611167007,
  138183784841340940929350508649012527180838472199888621950670938962102090089583430830019133904080287551272233218753813689,
  108450718396017084789348888086315133983071556037370694517774885442822337010641289540945833382601854429441099087079173045,
  66545856249030546658515255121864361529489113735330681779471825917979316962693671146267031105135687330518467816554600050,
  -66545897230922465765624094049432998788174827405009548694891054427034562503746789386164817882111953969834439374155941295,
  -108450827242642348471249418236654054305799656379800626854150886762193664639234413487563858404431765356873754210348788104,
  -138183961552665198112064089591806775135760076396102312307447960011306615000438526228899605355802822848887777466191367711,
  -152408206712451855027855316797938768993949905671160909615594851774827992837478777464696233642434267588324732751484988476]

theorem arithmetic_candidates : ∀ i,
    (2*candidateBody i+candidateSeam i)/(d430:ℤ)^2 = candidateForce i ∧
    |candidateForce i*10^36-valuesW (key i)*(d430:ℤ)| < (d430:ℤ) := by
  decide +kernel

theorem candidate_rounding (i : Fin 8) :
    |val430 (candidateForce i)-yW (key i)| < 1e-36 := by
  have h : |(candidateForce i:ℝ)*10^36-(valuesW (key i):ℝ)*(d430:ℝ)| < (d430:ℝ) := by
    exact_mod_cast (arithmetic_candidates i).2
  rw [val430,yW,div_sub_div _ _ d430_pos.ne' (by positivity),abs_div,
    abs_of_pos (mul_pos d430_pos (by positivity)),div_lt_iff₀ (mul_pos d430_pos (by positivity))]
  rw [mul_comm (d430:ℝ) (valuesW (key i):ℝ)]
  exact h.trans_eq (by norm_num;ring)

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52OuterTotals
/-! The full refit bound on the wide real disk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48} {z : ℂ}

theorem wide_seam_speed (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    HasDerivAt (fun t => seam t k) (cutSpeed θ k) θ ∧ |cutSpeed θ k| < 1.34 := by
  have hh := (phaseOp_diff (g:=phaseT) (indexCut k.succ.castSucc) (ph_first θ)).real_of_complex
  refine ⟨?_,(Complex.abs_re_le_norm _).trans_lt
    (switch_control (disk_real ht) _).1⟩
  simpa only [indexCut,original_extension,Complex.ofReal_re,seam,phaseCut,cutSpeed] using hh

theorem wide_end_value (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (short : Bool) :
    |costEnd short θ i x| ≤ 10^4 := by
  have hx := (wide_near_node ht i he).1
  have hu : |realSignal θ i x| ≤ 45 :=
    wide_cell_signal ht hx
  cases short
  · exact (real_row_range (wide_fitted_range ht) hu (wide_cell_radius ht hx).le false).trans (by norm_num)
  · exact (short_range (measurable_grid θ) (wide_grid_fit_range ht) hu (wide_cell_radius ht hx).le false).le

theorem wide_delta_error (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    sourcePdf (seam θ k)*|costJump false θ k-costJump true θ k| ≤ 576/10^42 := by
  have ha := wide_cut_row_error ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hb := wide_cut_row_error ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [costJump,costJump,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sourcePdf_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add ha hb).trans (by norm_num)

theorem wide_delta_bound (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) (short : Bool) :
    |costJump short θ k| ≤ 20000 := by
  rw [costJump]
  exact (abs_sub _ _).trans ((add_le_add
    (wide_end_value ht k.castSucc (x:=seam θ k) (Or.inr rfl) short)
    (wide_end_value ht k.succ (x:=seam θ k) (Or.inl rfl) short)).trans (by norm_num))

theorem wide_cost_term_bound (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) (sq : Bool) :
    |costTerm sq false θ k-costTerm sq true θ k| ≤
      (if sq then 40000 else 1.34)*(576/10^42) := by
  rw [costTerm,costTerm,←mul_sub,abs_mul,abs_of_pos (sourcePdf_pos _)]
  cases sq
  · simp only [Bool.false_eq_true,if_false,←mul_sub,abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul (wide_seam_speed ht k).2.le (wide_delta_error ht k)
      (mul_nonneg (sourcePdf_pos _).le (abs_nonneg _)) (by norm_num)
  · simp only [if_true,sq_sub_sq,abs_mul]
    have hh := (abs_add_le _ _).trans ((add_le_add
      (wide_delta_bound ht k false) (wide_delta_bound ht k true)).trans
      (by norm_num : (20000:ℝ)+20000≤40000))
    rw [mul_left_comm]
    exact mul_le_mul hh (wide_delta_error ht k)
      (mul_nonneg (sourcePdf_pos _).le (abs_nonneg _)) (by norm_num)

theorem wide_both_receivers (ht : |θ-pinned| ≤ 0.004) (sq : Bool) :
    (∑ i, |discreteW (sourceTest sq (fitted0 θ) θ i)-
       referenceW (sourceTest sq (fitted0 θ) θ i)|) < 3/10^39 ∧
    (∑ i, |discreteW (sourceTest sq (gridFit θ) θ i)-
       referenceW (sourceTest sq (gridFit θ) θ i)|) < 3/10^39 :=
  ⟨wide_quadrature_rows ht (measurable_fit θ) (wide_fitted_range ht) sq,
    wide_quadrature_rows ht (measurable_grid θ) (wide_grid_fit_range ht) sq⟩

theorem wide_full_factor (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    fullG θ i j = rowG (fitted0 θ) θ i (ruleNode j) := by
  rw [fullG,nodeSignal,nodePoint,wide_from_cell ht]
  rfl

theorem wide_body_identity (ht : |θ-pinned| ≤ 0.004) (sq : Bool) :
    totalBody sq false θ = ∑ i, discreteW (sourceTest sq (fitted0 θ) θ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bodyTerm,evalG,Bool.false_eq_true,if_false,wide_full_factor ht,nodeWeight,
    sourceTest,sourceW,phaseLength,spanW,sourcePdf,nodePoint,nodeEll,mul_assoc]

theorem wide_body_quad (ht : |θ-pinned| ≤ 0.004) (sq : Bool) :
    |totalBody sq false θ-exactBody sq θ| < 3/10^39 := by
  rw [wide_body_identity ht,exactBody,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (wide_both_receivers ht sq).1
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (sourceTest sq (fitted0 θ) θ i)-referenceW (sourceTest sq (fitted0 θ) θ i))

theorem wide_body_jump (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) (sq : Bool) :
    |bodyTerm sq false θ i j-bodyTerm sq true θ i j| ≤
      (if sq then 20000 else 8)*(73/10^42) := by
  have hu := (wide_grid_amplitude ht i j).le
  have hx : |nodePoint θ i j| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have ha : |fullG θ i j| ≤ 9700 := real_row_range (wide_fitted_range ht) hu hx true
  have hb : |meshG θ i j| < 10^4 :=
    short_range (measurable_grid θ) (wide_grid_fit_range ht) hu hx true
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| < 4 := (Complex.abs_re_le_norm _).trans_lt
    (ell_limit ht hz i)
  rw [bodyTerm,bodyTerm,←mul_sub,abs_mul,abs_of_pos (wide_small_weight ht i j).1]
  have he := wide_grid_error ht i j
  cases sq
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,←sub_mul,←mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul (show 2*|nodeEll θ i j| ≤ 8 by linarith) he
      (mul_nonneg (wide_small_weight ht i j).1.le (abs_nonneg _)) (by norm_num) using 1
    ring
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,sq_sub_sq,abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith : |fullG θ i j|+|meshG θ i j| ≤ 20000))
      he (mul_nonneg (wide_small_weight ht i j).1.le (abs_nonneg _)) (by norm_num)

theorem wide_total_body_error (ht : |θ-pinned| ≤ 0.004) (sq : Bool) :
    |exactBody sq θ-totalBody sq true θ| ≤
    3/10^39 + (13*48)*((if sq then 20000 else 8)*(73/10^42)) := by
  refine (abs_sub_le _ (totalBody sq false θ) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm];exact (wide_body_quad ht sq).le
  rw [totalBody,totalBody,←Finset.sum_sub_distrib,mul_assoc]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => (∑ j, bodyTerm sq false θ i j)-(∑ j, bodyTerm sq true θ i j))) ?_
  rw [show (13:ℝ)=↑(Finset.univ : Finset (Fin 13)).card by simp,←nsmul_eq_mul,
    ←Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_sub_distrib,show (48:ℝ)=↑(Finset.univ : Finset (Fin 48)).card by simp,
    ←nsmul_eq_mul,←Finset.sum_const]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => bodyTerm sq false θ i j-bodyTerm sq true θ i j)) ?_
  exact Finset.sum_le_sum fun j _ => wide_body_jump ht i j sq

theorem wide_sum_switch_errors (ht : |θ-pinned| ≤ 0.004) (sq : Bool) :
    |totalCostTerm sq false θ-totalCostTerm sq true θ| ≤
      12*((if sq then 40000 else 1.34)*(576/10^42)) := by
  have hn : ((seamSet sq).card:ℝ) ≤ 12 := by
    have ha : (seamSet sq).card ≤ 12 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (seamSet sq)
    exact_mod_cast ha
  have hp : 0 ≤ (if sq then (40000:ℝ) else 1.34)*(576/10^42) := by split <;> norm_num
  rw [totalCostTerm,totalCostTerm,←Finset.sum_sub_distrib]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (seamSet sq) (fun k => costTerm sq false θ k-costTerm sq true θ k)) ?_
  refine le_trans (Finset.sum_le_sum fun k _ => wide_cost_term_bound ht k sq) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hp

theorem wide_residual_errors (ht : |θ-pinned| ≤ 0.004) :
    |exactBody true θ-totalBody true true θ| < 1/10^33 ∧
    |totalCostTerm true false θ-totalCostTerm true true θ| < 1/10^33 ∧
    |force0 θ-sampledForce θ| < 1/10^31 := by
  refine ⟨(wide_total_body_error ht true).trans_lt (by norm_num),
    (wide_sum_switch_errors ht true).trans_lt (by norm_num),?_⟩
  rw [force0,sampledForce,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (wide_total_body_error ht false)
    (wide_sum_switch_errors ht false)).trans_lt (by norm_num))

theorem wide_displayed_boundary (ht : |θ-pinned| ≤ 0.004) :
    |totalCostTerm true false θ-totalCostTerm true true θ| ≤
       12*(4*10^4)*2*200^2*120*(6/10^47) := by
  exact (wide_sum_switch_errors ht true).trans (by norm_num)

theorem wide_full_refit_statement (ht : |θ-pinned| ≤ 0.004) :
    ((∀ y, gridDensity θ y*|gridFit θ y-nominalReceiver θ y| < 6/10^47) ∧
      (∀ i : Fin 13, ∀ x, (x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) →
       ∀ y, |y| ≤ 60 → sourcePdf x*gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y)) ∧
    |exactBody true θ-totalBody true true θ| < 1/10^33 ∧
    |totalCostTerm true false θ-totalCostTerm true true θ| < 1/10^33 ∧
    |force0 θ-sampledForce θ| < 1/10^31 :=
  ⟨⟨wide_physical_refit ht,fun i _ he _ hy => wide_boundary_ratio ht i he hy⟩,wide_residual_errors ht⟩

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52OuterPosterior
/-! Force estimation and analytic quadrature on the outer panel. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48}

theorem wide_node_scale (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    ruleCoeff j*(phaseLength θ i/2) ∈ Icc (0:ℝ) 10 := by
  refine ⟨(by norm_num : (0:ℝ) ≤ 0.00658).trans (wide_grid_weight ht i j).le,?_⟩
  have hw := (le_abs_self (ruleCoeff j)).trans
    ((Finset.single_le_sum (f:=fun l => |ruleCoeff l|) (fun l _ => abs_nonneg _)
    (Finset.mem_univ j)).trans weights_norm)
  exact (mul_le_mul hw (show phaseLength θ i/2 ≤ 9.04/2 by linarith [(length_full ht i).2])
    (by linarith [(length_full ht i).1]) (by norm_num)).trans (by norm_num)

theorem wide_node_weight_error (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    |val430 (weight430 θ i j)-nodeWeight θ i j| ≤ 10261*eps430 := by
  have hx : |nodePoint θ i j| < 50 := wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)
  rw [weight430_eq,nodeWeight]
  refine (abs_sub_le _ (ruleCoeff j*(phaseLength θ i/2)*
      val430 (source430 (nodePoint θ i j))) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (wide_node_scale ht i j).1]
  have hh := mul_le_mul (wide_node_scale ht i j).2 (phase_source hx.le) (abs_nonneg _) (by norm_num)
  linarith only [hh]

theorem wide_node_positive (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j :=
  mul_pos (lt_trans (by norm_num) (wide_grid_weight ht i j)) (sourcePdf_pos _)

theorem wide_phase_cell_sum (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ∑ j, nodeWeight θ i j ≤ 2.01*(9.04/2*0.08) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right weights_norm (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  rw [nodeWeight,mul_assoc,abs_of_nonneg hj]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by linarith only [(length_full ht i).2]) (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)) hj

theorem wide_phase_total (ht : |θ-pinned| ≤ 0.004) :
    ∑ i, ∑ j, nodeWeight θ i j ≤ 9.5 := by
  refine (Finset.sum_le_sum fun i _ => wide_phase_cell_sum ht i).trans ?_
  norm_num

theorem wide_node_bounded (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1 := by
  refine (mul_le_mul (wide_node_scale ht i j).2 (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)).trans ?_
  norm_num

theorem wide_node_shift (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    |nodeSignal θ i j-nodeSignal pinned i j| ≤ 0.00556 := by
  have hh := (phase_changes (disk_real ht) (nodes_checked j).2.le i).2.2
  rw [profile_extension,profile_extension,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [nodeSignal,nodeSignal,nodePoint,nodePoint,wide_from_cell ht,wide_from_cell (by norm_num : |pinned-pinned| ≤ 0.004)]
  linarith only [hh,disk_real ht]

theorem wide_central_signal (ht : |θ-pinned| ≤ 0.004)
    (hy : |y| ≤ 44) : ∃ i j, |y-nodeSignal θ i j| < 5.1 := by
  obtain ⟨i,j,_,hv⟩ := central_grid phase_origin hy
  refine ⟨i,j,(abs_sub_le y (nodeSignal pinned i j) _).trans_lt ?_⟩
  rw [abs_sub_comm (nodeSignal pinned i j)]
  linarith only [hv,wide_node_shift ht i j]

theorem wide_terminal_band (ht : |θ-pinned| ≤ 0.004) (j : Fin 48) :
    nodeSignal θ 0 j < -44.5 ∧ 44.5 < nodeSignal θ 12 j := by
  have hh (i : Fin 13) : |nodeSignal θ i j-phaseCenter pinned i| < 0.21 := by
    have h1 : |nodeSignal pinned i j-phaseCenter pinned i| < 0.195 :=
      (original_geometry phase_origin (wide_phase_point (by norm_num : |pinned-pinned| ≤ 0.004) i
        (nodes_checked j).2.le)).2.2.2.1
    exact (abs_sub_le _ (nodeSignal pinned i j) _).trans_lt (by linarith only [wide_node_shift ht i j,h1])
  exact ⟨by linarith only [(abs_lt.mp (hh 0)).2,(amplitude_start 0).2.1],
    by linarith only [(abs_lt.mp (hh 12)).1,(amplitude_start 0).2.2]⟩

theorem wide_mesh_witness (ht : |θ-pinned| ≤ 0.004) (hy : |y| ≤ 60) :
    ∃ i j, |y-nodeSignal θ i j| ≤ 15.5 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,hh⟩ := wide_central_signal ht hc
    exact ⟨i,j,hh.le.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h := wide_terminal_band ht 0
  rcases lt_abs.mp hc with ha|ha
  · obtain ⟨_,hv⟩ := abs_lt.mp (wide_grid_amplitude ht 12 0)
    refine ⟨12,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hu,h.2,hv,ha]
  obtain ⟨hv,_⟩ := abs_lt.mp (wide_grid_amplitude ht 0 0)
  refine ⟨0,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,h.1,hv,ha]

theorem wide_signal_contribution (ht : |θ-pinned| ≤ 0.004)
    {j : Fin 48} (y B : ℝ) (hb : (y-nodeSignal θ i j)^2/2 ≤ B) :
    Real.exp (-(59+B)) < singleDensity θ y i j := by
  let x := nodePoint θ i j
  have hx : |x| < 50 := wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)
  let d := -(x^2/50)-((y-nodeSignal θ i j)^2/2)
  have hg : -(59+B) ≤ -9+d := by
    unfold d
    nlinarith only [hb,(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  have he : Real.exp (-9) < 0.00658*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^9 ≤ Real.exp 9 := by simpa using exp_lower_nat 9
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have he' : Real.exp (-9) < ruleCoeff j*(phaseLength θ i/2)*(unitFactor/5)*unitFactor :=
    he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wide_grid_weight ht i j).le
      (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  refine (Real.exp_le_exp.mpr hg).trans_lt ?_
  rw [Real.exp_add]
  refine (mul_lt_mul_of_pos_right he' (Real.exp_pos _)).trans_eq ?_
  rw [singleDensity,nodeWeight,sourcePdf,sourceShape,gauss]
  unfold d x
  rw [sub_eq_add_neg (-(nodePoint θ i j ^ 2 / 50)),Real.exp_add]
  ring

theorem wide_phase_density (ht : |θ-pinned| ≤ 0.004) (hy : |y| ≤ 60) :
    Real.exp (-182) < gridDensity θ y := by
  obtain ⟨i,j,h⟩ := wide_mesh_witness ht hy
  refine lt_of_lt_of_le ?_ (wide_retain_one ht y i j)
  rw [show (-182:ℝ) = -(59+123) by norm_num]
  exact wide_signal_contribution ht y 123 (by nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2])

theorem wide_column430_error (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j-singleDensity θ (grid135 k) i j| ≤ 2/10^115 := by
  rw [singleDensity,mul_comm (nodeWeight θ i j)]
  refine (product_gap (kernel430_unit _ _) ⟨(wide_node_positive ht i j).le,wide_node_bounded ht i j⟩
    (val430 (weight430 θ i j)) (gauss (grid135 k-nodeSignal θ i j))).trans ?_
  exact (add_le_add (wide_node_weight_error ht i j)
    (likelihood_budget hk (wide_grid_amplitude ht i j).le)).trans (by linarith only [eps430_tiny])

theorem wide_column430_range (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) : |column430 θ k i j| ≤ 2 := by
  have he : gauss (grid135 k-nodeSignal θ i j) ≤ 1 := by
    refine (mul_le_of_le_one_right norm_pos.le (Real.exp_le_one_iff.mpr ?_)).trans
      (by linarith only [normal_hull.2])
    nlinarith
  have hl := (mul_le_of_le_one_right (wide_node_positive ht i j).le he).trans (wide_node_bounded ht i j)
  have hu : singleDensity θ (grid135 k) i j ≤ 1 := hl
  obtain ⟨hl',hu'⟩ := abs_le.mp (wide_column430_error ht hk i j)
  exact abs_le.mpr ⟨by linarith only [hl',wide_single_pos ht (grid135 k) i j],
    by linarith only [hu,hu']⟩

theorem wide_mass430_error (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMass θ k-gridDensity θ (grid135 k)| ≤ 624*(2/10^115) := by
  unfold approxMass gridDensity
  simp only [←Finset.sum_sub_distrib]
  exact norm624 (wide_column430_error ht hk)

theorem wide_computed_positive (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    7/10^80 < approxMass θ k ∧ (d430:ℤ)^2 < mass430 θ k*10^80 := by
  have hp : 7/10^80 < approxMass θ k := by
    linarith only [exp182,wide_phase_density ht hk,(abs_le.mp (wide_mass430_error ht hk)).1]
  refine ⟨hp,?_⟩
  rw [scaled_mass,lt_div_iff₀ (pow_pos d430_pos _)] at hp
  have he : (d430:ℝ)^2 < (mass430 θ k:ℝ)*10^80 := by linarith only [hp,sq_nonneg (d430:ℝ)]
  exact_mod_cast he

theorem wide_phase_orthogonal (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    ∑ i, ∑ j, singleDensity θ y i j*(nodeSignal θ i j-gridFit θ y) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  change (∑ i, ∑ j, singleDensity θ y i j * nodeSignal θ i j) - gridDensity θ y * gridFit θ y = 0
  rw [gridFit,mul_div_cancel₀ _ (wide_grid_pos ht y).ne',sub_self]

theorem wide_centered_mean (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j*(val430 (sf430 (nodeSignal θ i j))-gridFit θ (grid135 k))-
      singleDensity θ (grid135 k) i j*(nodeSignal θ i j-gridFit θ (grid135 k))| ≤ 181/10^115 := by
  have he : |nodeSignal θ i j-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add (wide_grid_amplitude ht i j).le (wide_grid_fit_range ht _)).trans (by norm_num))
  refine (abs_sub_le _ (column430 θ k i j*(nodeSignal θ i j-gridFit θ (grid135 k))) _).trans ?_
  rw [←mul_sub,sub_sub_sub_cancel_right,←sub_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (wide_column430_range ht hk i j) (phase_width _) (abs_nonneg _)
    (by norm_num)) (mul_le_mul (wide_column430_error ht hk i j) he (abs_nonneg _)
    (by norm_num))).trans ?_
  linarith only [eps430_tiny]

theorem wide_mean430_error (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMean θ k/approxMass θ k-gridFit θ (grid135 k)| ≤ 2/10^31 := by
  have hm := (wide_computed_positive ht hk).1
  have hp : 0 < approxMass θ k := lt_trans (by norm_num) hm
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := norm624 (wide_centered_mean ht hk)
  simp only [Finset.sum_sub_distrib] at hh
  rw [wide_phase_orthogonal ht _,sub_zero] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  exact hh.trans (by linarith only [hm])

theorem wide_posterior430 (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| < 1/10^30 := by
  have hp := (wide_computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  refine (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans_lt ?_
  exact (add_le_add (phase_width _) (wide_mean430_error ht hk)).trans_lt
    (by linarith only [eps430_tiny])

theorem wide_tightened_fit (ht : |θ-pinned| ≤ 0.004) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| ≤ 2/10^31+eps430 := by
  have hp := (wide_computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  exact (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans
    ((add_le_add (phase_width _) (wide_mean430_error ht hk)).trans (le_of_eq (add_comm _ _)))

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52OuterStrip
/-! Force estimation and analytic quadrature on the outer panel. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D : ℝ} {q : Bool}

theorem wide_actual_nominal (ht : |θ-pinned| ≤ 0.00026) :
    StripData (moveM θ 0) (moveU θ 0) where
  positive := by
    rintro ⟨i,j⟩
    rw [(move_nominal θ i j).1]
    exact wide_node_positive (ht.trans (show (0.00026:ℝ) ≤ 0.004 by norm_num)) i j
  total := by
    let v := fun k : Fin 14 => phaseCut θ k-phaseCut pinned k
    have hv (k) : |v k| ≤ 0.002 := by
      let F := fun s : ℂ => phaseOp (indexCut k) (phaseT s)
      have hd (s : ℂ) : HasDerivAt F (phaseOp (indexCut k) (phaseD s)) s :=
        phaseOp_diff _ (ph_first s)
      have hh := disk_displacement (F:=F) (K:=1.34) (fun s => (hd s).differentiableAt)
        (fun s hs => by rw [(hd s).deriv];exact (switch_control hs k).1.le)
        (disk_real (show |θ-pinned| ≤ 0.004 from ht.trans (by norm_num)))
      unfold F at hh
      rw [indexCut,original_extension,original_extension,←Complex.ofReal_sub,←Complex.ofReal_sub,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
      unfold v
      exact (hh.trans (mul_le_mul_of_nonneg_left ht (by norm_num))).trans (by norm_num)
    have he : displaced θ 0 = displaced pinned v := by
      ext k
      simp [displaced,v]
    have hm : moveM θ 0 = moveM pinned v := by
      ext p
      rw [moveM,moveM,he]
    rw [hm]
    exact moved_mass phase_origin hv
  limits := by
    rintro ⟨i,j⟩
    rw [(move_nominal θ i j).2]
    exact (wide_grid_amplitude (ht.trans (show (0.00026:ℝ) ≤ 0.004 by norm_num)) i j).le
  witness := by
    intro y hy
    have hp : |θ-pinned| ≤ 0.004 := ht.trans (by norm_num)
    obtain ⟨i,j,he⟩ := wide_central_signal hp hy
    refine ⟨(i,j),?_⟩
    rw [(move_nominal θ i j).1,(move_nominal θ i j).2,show (-80:ℝ) = -(59+21) by norm_num]
    exact wide_signal_contribution hp y 21 (by nlinarith only [(abs_lt.mp he).1,(abs_lt.mp he).2])

theorem wide_grid135_tail (ht : |θ-pinned| ≤ 0.004) (hu : |u| ≤ 45)
    (h : Band F A B D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    ‖periodicSum F 135 0 -
      (((∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135:ℝ):ℂ)‖ < 1/10^42 := by
  rw [←finite_real135 _ hf]
  refine omitted135 h (fun k hk => ?_)
  rw [hf,part_cast]
  exact row_decay (outside135 hk) hu (wide_grid_fit_range ht _) q

theorem wide_grid135_integral (ht : |θ-pinned| ≤ 0.004) (hu : |u| ≤ 45)
    (h : Band F (1/0.084) (10^5) D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 3.1/10^26 := by
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.084)
    (by norm_num)).trans_lt mesh_135
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := wide_grid135_tail ht hu h hf
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem wide_observed135_of_strip (ht : |θ-pinned| ≤ 0.004) (hs : StripRows θ) :
    Observed135 θ := by
  intro q x u _ hu
  obtain ⟨F,D,h,hf⟩ := hs q u hu
  refine (abs_sub_le _ (row0 q (gridFit θ) x u) _).trans ?_
  have hr := real_trunc (measurable_grid θ) (wide_grid_fit_range ht) hu q x
  refine (add_le_add le_rfl hr.le).trans ?_
  rw [mesh135,real_row,add_sub_add_left_eq_sub]
  exact (add_le_add (wide_grid135_integral ht hu h hf).le le_rfl).trans (by norm_num)

theorem wide_nominal_strip (ht : |θ-pinned| ≤ 0.00026) : StripRows θ := by
  intro q u hu
  refine ⟨_,_,strip_band (wide_actual_nominal ht) hu q,?_⟩
  intro y
  rw [stripRow,receiver_real_line,part_cast,integrandC]

theorem wide_phase_grid_exact (ht : |θ-pinned| ≤ 0.00026) : Observed135 θ :=
  wide_observed135_of_strip (ht.trans (show (0.00026:ℝ) ≤ 0.004 by norm_num)) (wide_nominal_strip ht)

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52Outer430
/-! Force estimation and analytic quadrature on the outer panel. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48}

theorem wide_mesh_atom_error (ht : |θ-pinned| ≤ 0.004) (q : Bool)
    (hu : |u| ≤ 45) {k : ℤ} (hk : k ∈ retained135) :
    |meshAtom q θ u k-rowPart q (gridFit θ) u (grid135 k)| ≤ 3.1/10^27 := by
  have hy := mesh135_range hk
  have he : |u-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add hu (wide_grid_fit_range ht _)).trans (by norm_num))
  have hz : |grid135 k-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
      2/10^31+2*eps430 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (wide_tightened_fit ht hy)).trans
      (by linarith))
  have hd : |grid135 k-val430 (sf430 u)-(grid135 k-u)| ≤ eps430 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact phase_width _
  have hh := rowAtom_gap q he hz hg hd
  rw [meshAtom,row_part_real]
  refine (abs_sub_le _
    (rowAtom q (u-gridFit θ (grid135 k)) (grid135 k-u)*val430 (mesh430 (sf430 u) k)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (kernel430_unit _ _).1]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (kernel430_unit _ _).2).trans hh)
    (mul_le_mul (rowAtom_bound q he hz) (likelihood_budget hy hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)

theorem wide_noise_budget (ht : |θ-pinned| ≤ 0.004) (q : Bool) (hu : |u| ≤ 45) :
    |val430 (noise430 q θ u)-
      (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135| ≤
      eps430+16201*(3.1/10^27)/135 := by
  rw [noise_exact]
  refine (abs_sub_le _ ((∑ k ∈ retained135, meshAtom q θ u k)/135) _).trans
    (add_le_add (phase_width _) ?_)
  rw [←sub_div,←Finset.sum_sub_distrib]
  exact mesh135_sum fun _ hk => wide_mesh_atom_error ht q hu hk

theorem wide_row_budget (ht : |θ-pinned| ≤ 0.004) (q : Bool)
    (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (row430 q θ x u)-mesh135 q θ x u| < 3.73/10^25 := by
  rw [row430,phase_add,mesh135,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (effort_budget q hx hu)
    (wide_noise_budget ht q hu)).trans_lt (by linarith only [eps430_tiny]))

theorem wide_g430_error (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)| < 3.73/10^25 :=
  wide_row_budget ht _ (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
    (wide_grid_amplitude ht i j).le

theorem wide_at_seam430 (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |x| ≤ 50 ∧ |realSignal θ i x| ≤ 45 :=
  ⟨(wide_cell_radius ht (wide_near_node ht i he).1).le,
    wide_cell_signal ht (wide_near_node ht i he).1⟩

theorem wide_jump430_error (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    |val430 (jump430 θ k)-meshJump θ k| < 7.46/10^25 := by
  have hl := wide_at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := wide_at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [jump430,phase_sub,meshJump,sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (wide_row_budget ht false hl.1 hl.2)
    (wide_row_budget ht false hr.1 hr.2)).trans_le (by norm_num))

theorem wide_g430_short (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-meshG θ i j| ≤ 5/10^25 := by
  have hx : |nodePoint θ i j| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  exact (abs_sub_le _ (mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)) _).trans
    ((add_le_add (wide_g430_error ht i j).le (ho true _ _ hx (wide_grid_amplitude ht i j).le)).trans
      (by norm_num))

theorem wide_jump430_short (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ) (k : Fin 12) :
    |val430 (jump430 θ k)-costJump true θ k| < 1/10^24 := by
  have hl := wide_at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := wide_at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  refine (abs_sub_le _ (meshJump θ k) _).trans_lt ((add_le_add (wide_jump430_error ht k).le le_rfl).trans_lt ?_)
  rw [costJump,meshJump,costEnd,costEnd,if_pos rfl,if_pos rfl,sub_sub_sub_comm]
  have h := (abs_sub _ _).trans (add_le_add (ho false _ _ hl.1 hl.2) (ho false _ _ hr.1 hr.2))
  linarith only [h]

theorem wide_body430_bound (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |reducedBody θ i j-bodyTerm false true θ i j| ≤
      2*10^10*eps430+nodeWeight θ i j*(8/10^24) := by
  have hx : |nodePoint θ i j| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hb : |meshG θ i j| ≤ 20000 :=
    (short_range (measurable_grid θ) (wide_grid_fit_range ht) (wide_grid_amplitude ht i j).le hx true).le.trans
    (by norm_num)
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| ≤ 4 := (Complex.abs_re_le_norm _).trans
    (ell_limit ht hz i).le
  have hh := weighted_product (wide_node_positive ht i j).le (wide_node_bounded ht i j) hl hb
    ((wide_g430_short ht ho i j).trans (by norm_num)) (wide_node_weight_error ht i j)
  rw [reducedBody,show bodyTerm false true θ i j =
      2*(meshG θ i j*nodeWeight θ i j*nodeEll θ i j) by simp [bodyTerm,evalG];ring,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh]

theorem wide_seam430_bound (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ) (k : Fin 12) :
    |reducedSeam θ k-costTerm false true θ k| ≤ 5/10^24 := by
  have hx := (wide_at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)).1
  have hl := (wide_seam_speed ht k).2.le.trans (by norm_num : (1.34:ℝ) ≤ 4)
  have hw := (phase_source hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1026:ℝ) ≤ 10261) eps430_pos.le)
  have hu := (source_upper (seam θ k)).trans (by norm_num : (0.08:ℝ) ≤ 1)
  have hh := weighted_product (sourcePdf_pos _).le hu hl (wide_delta_bound ht k true)
    (wide_jump430_short ht ho k).le hw
  rw [reducedSeam,show costTerm false true θ k =
      costJump true θ k*sourcePdf (seam θ k)*cutSpeed θ k by simp [costTerm];ring]
  linarith only [hh,hu,eps430_tiny]

theorem wide_body430_total (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ) :
    |(∑ i, ∑ j, reducedBody θ i j)-totalBody false true θ| ≤ 8/10^23 := by
  rw [totalBody,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 13) :
      |(∑ j, reducedBody θ i j)-∑ j, bodyTerm false true θ i j| ≤
      ∑ j, (2*10^10*eps430+nodeWeight θ i j*(8/10^24)) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => wide_body430_bound ht ho i j)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [wide_phase_total ht,eps430_tiny]

theorem wide_force430_refined (ht : |θ-pinned| ≤ 0.004) (ho : Observed135 θ) :
    |val430 (force430 θ)-force0 θ| < 141/10^24 := by
  have h1 : |(∑ k, reducedSeam θ k)-totalCostTerm false true θ| ≤ 12*(5/10^24) := by
    simp only [totalCostTerm,seamSet,Bool.false_eq_true,if_false,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      wide_seam430_bound ht ho k).trans (by norm_num))
  have h2 : |reducedForce θ-sampledForce θ| ≤ 8/10^23+12*(5/10^24) := by
    rw [reducedForce,sampledForce,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (wide_body430_total ht ho) h1)
  rw [force_exact]
  refine (abs_sub_le _ (reducedForce θ) _).trans_lt ((add_le_add (phase_width _) ((abs_sub_le _
    (sampledForce θ) _).trans (add_le_add h2 le_rfl))).trans_lt ?_)
  rw [abs_sub_comm (sampledForce θ)]
  linarith only [(wide_full_refit_statement ht).2.2.2,eps430_tiny]


end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52OuterEstimate
/-! A whole-panel error theorem for the 430-bit calculation used in the
original phase checks. The analysis requires no force or price hypotheses. -/
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open V14.Inward.Reach.Joint Wide PanelEight
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem outer_force_error {θ : ℝ} (ht : |θ-pinned| ≤ 0.00026) :
    |truncForce θ-val430 (force430 θ)| < 1.42e-22 := by
  have hh := wide_force430_refined (ht.trans (by norm_num)) (wide_phase_grid_exact ht)
  have ha := wide_truncation ht
  rw [abs_sub_comm]
  exact (abs_sub_le _ (force0 θ) _).trans_lt
    ((add_lt_add_of_lt_of_le hh ha).trans_le (by norm_num))

theorem wide_rounding_of_integer {z : ℤ} {j : Fin 29}
    (h : |z*10^36-valuesW j*(d430:ℤ)| ≤ (d430:ℤ)) :
    |val430 z-yW j| ≤ 1e-36 := by
  have h₁ : |(z:ℝ)*10^36-(valuesW j:ℝ)*(d430:ℝ)| ≤ (d430:ℝ) := by
    exact_mod_cast h
  rw [val430,yW,div_sub_div _ _ d430_pos.ne' (by positivity),abs_div,
    abs_of_pos (mul_pos d430_pos (by positivity)),div_le_iff₀ (mul_pos d430_pos (by positivity))]
  rw [mul_comm (d430:ℝ) (valuesW j:ℝ)]
  exact h₁.trans_eq (by norm_num;ring)

theorem outer_eight_error (i : Fin 8) :
    |truncForce (observation i)-val430 (force430 (observation i))| < 1.42e-22 :=
  outer_force_error (panel_radius (key i))

theorem check_of_scaled_errors (h : ∀ i : Fin 8,
    |force430 (observation i)-candidateForce i| * 10^21 ≤ 27999998*(d430:ℤ)) :
    Check8 := by
  intro j hj
  let i : Fin 8 := ⟨j.val,hj⟩
  have hv : |(force430 (observation i):ℝ)-(candidateForce i:ℝ)| * 10^21 ≤ 27999998*(d430:ℝ) := by
    exact_mod_cast h i
  have he : |val430 (force430 (observation i))-val430 (candidateForce i)| ≤ 2.7999998e-14 := by
    rw [val430,val430,←sub_div,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
    norm_num at hv ⊢
    linarith only [hv]
  change |truncForce (observation i)-yW (key i)| ≤ _
  refine (abs_sub_le _ (val430 (force430 (observation i))) _).trans ?_
  refine (add_le_add (outer_eight_error i).le (abs_sub_le _ (val430 (candidateForce i)) _)).trans ?_
  exact (add_le_add le_rfl (add_le_add he (candidate_rounding i).le)).trans (by norm_num)

theorem check_of_force_values (h : ∀ i, force430 (observation i) = candidateForce i) :
    Check8 := by
  apply check_of_scaled_errors
  intro i
  rw [h,sub_self,abs_zero,zero_mul]
  positivity

theorem check_of_two_sums
    (hb : ∀ i, (∑ a, ∑ b, body430 (observation i) a b) = candidateBody i)
    (he : ∀ i, (∑ k, seam430 (observation i) k) = candidateSeam i) : Check8 := by
  apply check_of_force_values
  intro i
  rw [force430,hb,he]
  exact (arithmetic_candidates i).1

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52WideCoordinates
/-! Integer geometry for each of the eight outer sample phases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V14.Phase V14.Inward.Reach.Joint Wide
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def outer_ax7 (n : Fin 8) : ℤ := 13*meshW (key n)
def outer_den7 : ℤ := 200000000
def outer_scale7 : ℤ := outer_den7^4*arcScale
theorem outer_den7_pos : 0 < outer_den7 := by decide +kernel
theorem outer_scale7_pos : 0 < outer_scale7 := by decide +kernel

theorem outer_index7 (n : Fin 8) : phaseVar (observation n) = (outer_ax7 n:ℝ)/outer_den7 := by
  simp only [phaseVar,observation,rW,outer_den7,outer_ax7]
  push_cast
  ring

theorem outer_within7 (n : Fin 8) : |observation n-pinned| ≤ 0.004 :=
  (panel_radius (key n)).trans (by norm_num)

def outer_blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * outer_den7^(4-k)).sum
def outer_value7 (n : Fin 8) (i : Fin 157) := outer_blend i (ct (outer_ax7 n) outer_den7)
def outer_speed7 (n : Fin 8) (i : Fin 157) := outer_blend i (cd (outer_ax7 n) outer_den7) * 250

theorem outer_blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    outer_blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * outer_den7^(4-k) :=
  range_sum _ _

theorem outer_value_cast (n : Fin 8) (i : Fin 157) :
    arcSeries (arcColumns i) (phaseVar (observation n)) = (outer_value7 n i:ℝ)/outer_scale7 := by
  rw [arcSeries,take5 i,outer_value7,outer_blend_eq,outer_index7,outer_scale7]
  push_cast
  have hs : 0 < (outer_den7:ℝ) := by exact_mod_cast outer_den7_pos
  rw [div_mul_eq_div_div,eq_div_iff (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    div_mul_cancel₀ _ (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    eq_div_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [ct_eq _ _ outer_den7_pos]
  rw [show (outer_den7:ℝ)^4 = (outer_den7:ℝ)^k*outer_den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

theorem outer_speed_cast (n : Fin 8) (i : Fin 157) :
    phaseOp (atIndex (arcColumns i)) (phaseD (observation n)) =
        ((outer_speed7 n i:ℝ)/outer_scale7:ℝ) := by
  have he : sArg (observation n) = (((outer_ax7 n:ℝ)/outer_den7:ℝ):ℂ) := by
    rw [← outer_index7,sArg,phaseVar]
    push_cast
    rfl
  rw [phaseOp,take5 i,outer_speed7,outer_blend_eq,outer_scale7]
  push_cast
  have hd : (outer_den7:ℂ) ≠ 0 := by norm_num [outer_den7]
  have ha : (arcScale:ℂ) ≠ 0 := by norm_num [arcScale]
  rw [div_mul_eq_div_div,div_left_inj' ha,eq_div_iff (pow_ne_zero _ hd),Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hc := cd_eq (outer_ax7 n) outer_den7 outer_den7_pos k
  rw [Complex.ofReal_intCast outer_den7] at hc
  rw [phaseD,he,hc]
  rw [show (outer_den7:ℂ)^4 = (outer_den7:ℂ)^k*outer_den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

def outer_cellD (d : ℤ) := d^10*outer_scale7
def outer_signal7 (n : Fin 8) (i : Fin 13) (x d : ℤ) :=
  sum11 i (outer_value7 n) (ct x d) d
def outer_moving7 (n : Fin 8) (i : Fin 13) (x d : ℤ) :=
  sum11 i (outer_speed7 n) (ct x d) d
def outer_slope7 (n : Fin 8) (i : Fin 13) (x d : ℤ) :=
  sum11 i (outer_value7 n) (cd x d) d

theorem outer_double_cast (i : Fin 13) {w : Fin 157 → ℤ} {v : ℕ → ℤ}
    {g h : ℕ → ℂ} {d : ℤ} (hd : 0 < d)
    (hw : ∀ b, phaseOp (atIndex (arcColumns b)) g = (w b:ℂ)/outer_scale7)
    (hv : ∀ k, (v k:ℂ) = h k * (d:ℂ)^k) :
    doubleOp i g h = (sum11 i w v d:ℂ)/outer_cellD d := by
  have hs : (outer_scale7:ℂ) ≠ 0 := by exact_mod_cast outer_scale7_pos.ne'
  have ha : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [doubleOp,sum11,List.sum_ofFn,outer_cellD]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,indexU,coeffRow,hw,hv]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ha) hs),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (d:ℂ)^10 = (d:ℂ)^k.val*d^(10-k.val) by
    rw [← pow_add,show k.val+(10-k.val) = 10 by omega]]
  field_simp

theorem outer_phase_value7 (n : Fin 8) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (observation n)) = (outer_value7 n b:ℂ)/outer_scale7 := by
  rw [original_extension,outer_value_cast]
  push_cast
  rfl

theorem outer_phase_speed7 (n : Fin 8) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseD (observation n)) = (outer_speed7 n b:ℂ)/outer_scale7 := by
  rw [outer_speed_cast]
  push_cast
  rfl

theorem outer_series_cast (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (observation n) i (x/(d:ℝ)) = (outer_signal7 n i x d:ℝ)/outer_cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,outer_double_cast i hd (outer_phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl

theorem outer_moving_cast (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argD (observation n) i (x/(d:ℝ)) = (outer_moving7 n i x d:ℝ)/outer_cellD d := by
  rw [argD,velocityDisk,outer_double_cast i hd (outer_phase_speed7 n) (real_ct x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (outer_cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

theorem outer_slope_cast (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argZ (observation n) i (x/(d:ℝ)) = (outer_slope7 n i x d:ℝ)/outer_cellD d := by
  rw [argZ,slopeDisk,outer_double_cast i hd (outer_phase_value7 n) (real_cd x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (outer_cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

def outer_end7 (n : Fin 8) (b : Fin 14) := outer_value7 n (initial b)
def outer_rate7 (n : Fin 8) (b : Fin 14) := outer_speed7 n (initial b)
def outer_span7 (n : Fin 8) (i : Fin 13) := outer_end7 n i.succ - outer_end7 n i.castSucc
def outer_ellNum (n : Fin 8) (i : Fin 13) (x d : ℤ) :=
  outer_moving7 n i x d * d * outer_span7 n i - coord7 i (outer_rate7 n) x d * outer_slope7 n i x d
def outer_ellDen (n : Fin 8) (i : Fin 13) (d : ℤ) :=
  outer_cellD d * d * outer_span7 n i

theorem outer_end_eq (n : Fin 8) (b : Fin 14) :
    phaseCut (observation n) b = (outer_end7 n b:ℝ)/outer_scale7 := outer_value_cast n _

theorem outer_rate_eq (n : Fin 8) (b : Fin 14) :
    argB (observation n) b = (outer_rate7 n b:ℝ)/outer_scale7 := by
  rw [argB,indexCut,outer_speed_cast,Complex.ofReal_re]
  rfl

theorem outer_span_eq (n : Fin 8) (i : Fin 13) :
    phaseLength (observation n) i = (outer_span7 n i:ℝ)/outer_scale7 := by
  rw [phaseLength,outer_end_eq,outer_end_eq,← sub_div,outer_span7,Int.cast_sub]

theorem outer_span7_pos (n : Fin 8) (i : Fin 13) : 0 < outer_span7 n i := by
  have hh := wide_len (outer_within7 n) i
  rw [outer_span_eq] at hh
  have hp : (0:ℝ) < outer_scale7 := by exact_mod_cast outer_scale7_pos
  have := (lt_div_iff₀ hp).mp hh
  rw [zero_mul] at this
  exact_mod_cast this

theorem outer_point_eq (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (observation n)) i (x/(d:ℝ)) =
    (coord7 i (outer_end7 n) x d:ℝ)/(2*outer_scale7*d) := by
  have hs : (0:ℝ) < outer_scale7 := by exact_mod_cast outer_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,outer_end_eq,coord7]
  push_cast
  field_simp

theorem outer_rate_point (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argV (observation n) i (x/(d:ℝ)) =
    (coord7 i (outer_rate7 n) x d:ℝ)/(2*outer_scale7*d) := by
  have hs : (0:ℝ) < outer_scale7 := by exact_mod_cast outer_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hx := (argL_diff (observation n) i).unique
    ((argB_diff (observation n) i.succ).sub (argB_diff (observation n) i.castSucc))
  simp only [argV_affine,hx,outer_rate_eq,coord7]
  push_cast
  field_simp

theorem outer_ell_cast (n : Fin 8) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argE (observation n) i (x/(d:ℝ)) = (outer_ellNum n i x d:ℝ)/outer_ellDen n i d := by
  have hs : (0:ℝ) < outer_scale7 := by exact_mod_cast outer_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hl : (0:ℝ) < outer_span7 n i := by exact_mod_cast outer_span7_pos n i
  have hc : (0:ℝ) < outer_cellD d := by
    rw [outer_cellD,Int.cast_mul,Int.cast_pow]
    positivity
  rw [ell_formula,outer_moving_cast _ _ _ _ hd,outer_rate_point _ _ _ _ hd,outer_slope_cast _ _ _ _ hd,
    outer_span_eq,outer_ellNum,outer_ellDen]
  push_cast
  field_simp

def outer_nodeD7 : ℤ := 2*outer_scale7*meshScale
def outer_nodeX7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  coord7 i (outer_end7 n) (rootW j) meshScale
def outer_source7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  rawSource (outer_nodeX7 n i j) outer_nodeD7
def outer_mass7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  outer_source7 n i j * outer_span7 n i * weightW j / outer_nodeD7
def outer_nodeL7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  outer_ellNum n i (rootW j) meshScale * (d430:ℤ) / outer_ellDen n i meshScale
def outer_nodeS7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  outer_signal7 n i (rootW j) meshScale * (d430:ℤ) / outer_cellD meshScale
def outer_nodeA7 (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  outer_nodeX7 n i j * (d430:ℤ) / outer_nodeD7

theorem outer_nodeD_pos : 0 < outer_nodeD7 := by decide +kernel
theorem outer_site7_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    nodePoint (observation n) i j = (outer_nodeX7 n i j:ℝ)/outer_nodeD7 := by
  rw [nodePoint,ruleNode,outer_point_eq _ _ _ _ mesh_pos,outer_nodeX7,outer_nodeD7]
  push_cast
  rfl

theorem outer_nodeA_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (observation n) i j) = outer_nodeA7 n i j := by
  rw [outer_site7_eq,V14.Phase.scaled _ _ outer_nodeD_pos,outer_nodeA7]

theorem outer_nodeS_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (observation n) i j) = outer_nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (outer_within7 n),ruleNode,
    outer_series_cast _ _ _ _ mesh_pos,V14.Phase.scaled _ _ (by decide +kernel : 0 < outer_cellD meshScale),outer_nodeS7]

theorem outer_nodeL_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeEll (observation n) i j) = outer_nodeL7 n i j := by
  have hd : 0 < outer_ellDen n i meshScale :=
    mul_pos (by decide +kernel) (outer_span7_pos _ _)
  change sf430 (argE (observation n) i (ruleNode j)) = _
  rw [ruleNode,outer_ell_cast _ _ _ _ mesh_pos,V14.Phase.scaled _ _ hd,outer_nodeL7]

theorem outer_mass7_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    weight430 (observation n) i j = outer_mass7 n i j := by
  rw [weight430,outer_mass7,outer_source7,outer_site7_eq,raw_source _ _ outer_nodeD_pos,
    ← Reference.Rule.floor_divided outer_nodeD_pos]
  congr 1
  have ha : 0 < (outer_scale7:ℝ) := by exact_mod_cast outer_scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [outer_span_eq,ruleCoeff,show (outer_nodeD7:ℝ) = 2*(outer_scale7:ℝ)*meshScale by simp [outer_nodeD7]]
  push_cast
  ring_nf

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52WideProgram
/-! Integer geometry for each of the eight outer sample phases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V14.Phase V14.Inward.Reach.Joint Wide
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def outer_entry7 (n : Fin 8) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (outer_nodeS7 n i j) k * outer_mass7 n i j

def outer_density7 (n : Fin 8) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (outer_entry7 n k i)).sum).sum

def outer_moment7 (n : Fin 8) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => outer_entry7 n k i j * outer_nodeS7 n i j).sum).sum

def outer_fit7 (n : Fin 8) (k : ℤ) := outer_moment7 n k / outer_density7 n k

theorem outer_entry7_eq (n : Fin 8) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (observation n) k i j = outer_entry7 n k i j := by
  rw [entry430,outer_entry7,outer_nodeS_eq,outer_mass7_eq,mesh7_eq]

theorem outer_density7_eq (n : Fin 8) (k : ℤ) : mass430 (observation n) k = outer_density7 n k := by
  simp only [mass430,outer_density7,List.sum_ofFn,outer_entry7_eq]

theorem outer_moment7_eq (n : Fin 8) (k : ℤ) : mean430 (observation n) k = outer_moment7 n k := by
  simp only [mean430,outer_moment7,List.sum_ofFn,outer_entry7_eq,outer_nodeS_eq]

theorem outer_fit7_eq (n : Fin 8) : fit430 (observation n) = outer_fit7 n := by
  funext k
  rw [fit430,outer_fit7,outer_density7_eq,outer_moment7_eq]

def outer_g7 (n : Fin 8) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (outer_nodeA7 n i j) (outer_nodeS7 n i j)

def outer_edgeX7 (n : Fin 8) (k : Fin 12) :=
  outer_end7 n k.succ.castSucc * (d430:ℤ) / outer_scale7

def outer_edgeU7 (n : Fin 8) (i : Fin 13) (v : ℤ) :=
  outer_signal7 n i v 1 * (d430:ℤ) / outer_cellD 1

def outer_d7 (n : Fin 8) (h : ℤ → ℤ) (k : Fin 12) :=
  row7 false h (outer_edgeX7 n k) (outer_edgeU7 n k.castSucc 1) -
  row7 false h (outer_edgeX7 n k) (outer_edgeU7 n k.succ (-1))

theorem outer_edgeU_eq (n : Fin 8) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (observation n) i (pointW (phaseCut (observation n)) i v)) = outer_edgeU7 n i v := by
  have h := outer_series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (outer_within7 n),h,V14.Phase.scaled _ _ (by decide +kernel : 0 < outer_cellD 1),outer_edgeU7]

theorem outer_edge_limits (n : Fin 8) (k : Fin 12) :
    sf430 (realSignal (observation n) k.castSucc (seam (observation n) k)) = outer_edgeU7 n k.castSucc 1 ∧
    sf430 (realSignal (observation n) k.succ (seam (observation n) k)) = outer_edgeU7 n k.succ (-1) := by
  have hl := outer_edgeU_eq n k.castSucc 1
  have hr := outer_edgeU_eq n k.succ (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2] at hr
  exact ⟨hl,hr⟩

theorem outer_g7_eq (n : Fin 8) (i : Fin 13) (j : Fin 48) :
    g430 (observation n) i j = outer_g7 n (outer_fit7 n) i j := by
  rw [g430,outer_g7,row7_eq,outer_fit7_eq,outer_nodeA_eq,outer_nodeS_eq]

theorem outer_d7_eq (n : Fin 8) (k : Fin 12) :
    jump430 (observation n) k = outer_d7 n (outer_fit7 n) k := by
  have hx : sf430 (seam (observation n) k) = outer_edgeX7 n k := by
    rw [seam,outer_end_eq,V14.Phase.scaled _ _ outer_scale7_pos,outer_edgeX7]
  rw [jump430,outer_d7,row7_eq,row7_eq,outer_fit7_eq,hx,(outer_edge_limits n k).1,(outer_edge_limits n k).2]

def outer_body (n : Fin 8) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  outer_g7 n h i j * outer_mass7 n i j * outer_nodeL7 n i j

def outer_jump (n : Fin 8) (h : ℤ → ℤ) (k : Fin 12) :=
  outer_d7 n h k * rawSource (outer_end7 n k.succ.castSucc) outer_scale7 *
    (outer_rate7 n k.succ.castSucc * (d430:ℤ) / outer_scale7)

def outer_evaluate (n : Fin 8) (h : ℤ → ℤ) :=
  (2*(List.ofFn fun i => (List.ofFn (outer_body n h i)).sum).sum+
    (List.ofFn (outer_jump n h)).sum)/(d430:ℤ)^2

theorem outer_jump_exact (n : Fin 8) (k : Fin 12) :
    seam430 (observation n) k = outer_jump n (outer_fit7 n) k := by
  have he : cutSpeed (observation n) k = (outer_rate7 n k.succ.castSucc:ℝ)/outer_scale7 := outer_rate_eq n _
  rw [seam430,outer_d7_eq,seam,outer_end_eq,raw_source _ _ outer_scale7_pos,he,V14.Phase.scaled _ _ outer_scale7_pos]
  rfl

theorem outer_evaluate_exact (n : Fin 8) : force430 (observation n) = outer_evaluate n (outer_fit7 n) := by
  simp only [force430,outer_evaluate,List.sum_ofFn,body430,outer_body,outer_jump_exact,outer_g7_eq,outer_mass7_eq,outer_nodeL_eq]

end Wits.Gaussian.V13.FixedPath.WideSample

end

-- CP52WideBoard
/-! Integer geometry for each of the eight outer sample phases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V14.Phase V14.Inward.Reach.Joint Wide
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

structure Targets where
  force : Fin 13 → Fin 48 → ℤ
  outer_jump : Fin 12 → ℤ
  left : Fin 12 → ℤ

def outer_aggregateBody (n : Fin 8) (v : Targets) :=
  (List.ofFn fun i => (List.ofFn fun j => v.force i j * outer_mass7 n i j * outer_nodeL7 n i j).sum).sum

def outer_aggregateSeam (n : Fin 8) (v : Targets) :=
  (List.ofFn fun k => v.outer_jump k * rawSource (outer_end7 n k.succ.castSucc) outer_scale7 *
    (outer_rate7 n k.succ.castSucc * (d430:ℤ) / outer_scale7)).sum

def outer_Fits7 (n : Fin 8) (h : ℤ → ℤ) :=
  ∀ k ∈ retained135,
    0 < outer_density7 n k ∧
    h k * outer_density7 n k ≤ outer_moment7 n k ∧
    outer_moment7 n k < h k * outer_density7 n k + outer_density7 n k

theorem outer_fits7_eq {n : Fin 8} {h : ℤ → ℤ} (hh : outer_Fits7 n h)
    {k : ℤ} (hk : k ∈ retained135) : outer_fit7 n k = h k := by
  rw [outer_fit7,Int.ediv_eq_iff_of_pos (hh k hk).1]
  exact (hh k hk).2

theorem outer_row_fit7 {n : Fin 8} {h : ℤ → ℤ} (hh : outer_Fits7 n h)
    (q : Bool) (x u : ℤ) : row7 q (outer_fit7 n) x u = row7 q h x u := by
  have hc : double7 (rowCoeff7 q (outer_fit7 n) u) retained135 u =
      double7 (rowCoeff7 q h u) retained135 u := by
    rw [double7_eq,double7_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [rowCoeff7,outer_fits7_eq hh hk]
  rw [row7,row7,hc]

structure Matches7 (n : Fin 8) (v : Targets) (h : ℤ → ℤ) : Prop where
  receiver : outer_Fits7 n h
  gradients : ∀ i j, outer_g7 n h i j = v.force i j
  differences : ∀ k, outer_d7 n h k = v.outer_jump k

theorem outer_forces_of_targets {n : Fin 8} {v : Targets} {h : ℤ → ℤ}
    (hm : Matches7 n v h) :
    force430 (observation n) = (2*outer_aggregateBody n v+outer_aggregateSeam n v)/(d430:ℤ)^2 := by
  have hg (i j) : outer_g7 n (outer_fit7 n) i j = v.force i j := by
    rw [←hm.gradients,outer_g7,outer_g7,outer_row_fit7 hm.receiver]
  have hd (k) : outer_d7 n (outer_fit7 n) k = v.outer_jump k := by
    rw [←hm.differences,outer_d7,outer_d7,outer_row_fit7 hm.receiver,outer_row_fit7 hm.receiver]
  rw [outer_evaluate_exact]
  simp only [outer_evaluate,outer_aggregateBody,outer_aggregateSeam,outer_body,outer_jump,List.sum_ofFn,hg,hd]

def outer_core7 (n : Fin 8) (v : Targets) (i : Fin 13) (j : Fin 48) : Fields7 :=
  ⟨outer_nodeA7 n i j,outer_nodeS7 n i j,outer_mass7 n i j,true,v.force i j⟩

def outer_boardPanel7 (n : Fin 8) (v : Targets) (i : Fin 13) := List.ofFn (outer_core7 n v i)
def outer_boardCore7 (n : Fin 8) (v : Targets) := (List.ofFn (outer_boardPanel7 n v)).flatten

def outer_seamL7 (n : Fin 8) (v : Targets) (k : Fin 12) : Fields7 :=
  ⟨outer_edgeX7 n k,outer_edgeU7 n k.castSucc 1,0,false,v.left k⟩

def outer_seamR7 (n : Fin 8) (v : Targets) (k : Fin 12) : Fields7 :=
  ⟨outer_edgeX7 n k,outer_edgeU7 n k.succ (-1),0,false,v.left k - v.outer_jump k⟩

def outer_boardEnds7 (n : Fin 8) (v : Targets) :=
  (List.ofFn fun k => [outer_seamL7 n v k,outer_seamR7 n v k]).flatten

def outer_board7 (n : Fin 8) (v : Targets) :=
  outer_boardCore7 n v ++ outer_boardEnds7 n v

def outer_rightInputs7 (n : Fin 8) (v : Targets) (rows : List RayRow) :=
  rows.map fields7 = outer_board7 n v ∧ rows.all seedCheck7 = true ∧ rows.length ≤ 648

theorem outer_core7_mem (n : Fin 8) (v : Targets) (i : Fin 13) (j : Fin 48) :
    outer_core7 n v i j ∈ outer_board7 n v := by
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨outer_boardPanel7 n v i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)

theorem outer_ends7_mem (n : Fin 8) (v : Targets) (k : Fin 12) :
    outer_seamL7 n v k ∈ outer_board7 n v ∧ outer_seamR7 n v k ∈ outer_board7 n v := by
  constructor <;> apply List.mem_append_right (outer_boardCore7 n v) <;>
    refine List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩ <;> simp

theorem outer_board7_map (n : Fin 8) (v : Targets) (f : Fields7 → ℤ)
    (hz : ∀ p, p.m = 0 → f p = 0) :
    ((outer_board7 n v).map f).sum =
      (List.ofFn fun i => (List.ofFn fun j => f (outer_core7 n v i j)).sum).sum := by
  simp only [outer_board7,outer_boardCore7,outer_boardEnds7,List.map_append,List.sum_append,
    List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn]
  have hl (k : Fin 12) : f (outer_seamL7 n v k) = 0 := hz _ rfl
  have hr (k : Fin 12) : f (outer_seamR7 n v k) = 0 := hz _ rfl
  simp [Function.comp_def,outer_boardPanel7,hl,hr]

end Wits.Gaussian.V13.FixedPath.WideSample

end

