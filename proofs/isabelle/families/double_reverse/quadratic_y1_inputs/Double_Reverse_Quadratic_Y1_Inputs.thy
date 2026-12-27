theory Double_Reverse_Quadratic_Y1_Inputs
  imports Double_Reverse_Quadratic_Y1_Upper.Double_Reverse_Quadratic_Y1_Upper
    Double_Reverse_Height_Rows.Double_Reverse_Height_Rows
begin

definition y1_u00 :: int where "y1_u00 = -45039338669688838997557560993749669207012974630193529572890606139754746621641212445309684557107361597152902609059154387571387535951024513386661442822472986297817844096561451151274583882563039548900198303092082220214680899636234442283506030642147904905139397725369479272179124933097572622143703149765404058707422079352059234398046295"
definition y1_u01 :: int where "y1_u01 = 593368748695234434007192026405077854574872462171315520469384645005775771065959391054001352004012107680349796235289463166551251491449650183269016391499653371824451816421416609247047802949010310600424266469929619514301955920446965319226451940596416306045558361375295760706330514687540222448713008805120507591376033944976036783866076347"
definition y1_u02 :: int where "y1_u02 = -63188754976754651901052750437566588278159165818283275883129382558029125099646942116185538622388323098691639781859500050581520479453154276773155525212012499975842616868391283202276211332229588540976526624707797770249455904442742439115220257209723128492917440058720351951792624382627908577367497549174896516999270458432479225753880330"
definition y1_u10 :: int where "y1_u10 = -894232333838682970070062864144193446765462222271009535042617749984414918030651277337010058382987869646639593044306857559827870218083962332364229594796231905561665916734485841191466734186102916540949212626961744161603935249942395368289422949665500947348834334338490506415983486703560521408241378542062806390720163290270440201400083037"
definition y1_u11 :: int where "y1_u11 = -101663313921504451524518496191921691739880122062334850761747672052687107800327568069575423215755413768222036666771715784370751339749891568780058022618331940116929305981007950000324922319283481451941488489678494564473630069095236789529076719281583666880153439979384634839731432988724745701213596088459105747949318617919452029505399227"
definition y1_u12 :: int where "y1_u12 = 21223567477800391359697494318159017823445423536878753799218160737690045678266221005321355368941969457329919527029531605159471673118162893513726802063891807799542221050819556021060834926442529489924702865581181899839931219275485569443731449910353875904364628348943531671538878239830344973110885502237675303773441393375728352674244869"
definition y1_u20 :: int where "y1_u20 = 831647920045684166811191908757845632952821929194174876702769972138052538315288982180400212436365376845325849572082299857203363797135637500525209115445229404113900602546847997584812352398340091170859883815494671837948926058911436182631306930081829460435444636151846633827157213368318665775931112644810776981270545108214417302976680465"
definition y1_u21 :: int where "y1_u21 = -846562611939396456365734316299943668962134192947074399088487921989638794198042998318892129475721247577021464641594244603956896525706754062409686684476248959996075649497522442139511413941372064751629928205253136539366755657553997724200944014054963805562166523412231778070353886664443150248643220160221910242432529395213015470761764130"
definition y1_u22 :: int where "y1_u22 = 81305615430997720589627553731157178852490090150500626317648801401355091236381424255874729358259799505483268792327610584448995549193991334823887162312206160241493491268902254862585528202317039494057087350608760932904159709872573985500146840386190537333143613538697752679161156557073437628912968999637820481678956694240777389183753576"
definition y1_F :: int where "y1_F = 10^997"

text \<open>Compute the scale through the existing checked decimal-power owner.\<close>
local_setup \<open>fn lthy =>
 let val th = Height_Decimal.power (Local_Theory.target_of lthy) 997
 in snd (Local_Theory.note ((@{binding y1_nat_pow997}, []), [th]) lthy) end\<close>
lemmas y1_int_pow997 =
  arg_cong[OF y1_nat_pow997, of int, unfolded of_nat_power of_nat_numeral]
lemmas y1_F_literal = trans[OF y1_F_def y1_int_pow997]

definition y1_S :: int where "y1_S = y1_lower div 1000"
definition y1_K :: int where "y1_K = (y1_lower*y1_lower) div (1000*10^1000)"
text \<open>Derive literal inputs once from the checked endpoint and its checked
square. Quotient and remainder are proposals only: their decomposition,
bounds and the split product are proved before publication.\<close>

lemma y1_quotient_from_remainder:
  fixes a d q r :: int
  assumes decomposition: "a = q*d+r" and nonnegative: "0 \<le> r"
    and below: "r < d" and positive: "0 < d"
  shows "a div d = q"
proof -
  have zero: "r div d = 0" by (rule div_pos_pos_trivial[OF nonnegative below])
  have nonzero: "d \<noteq> 0" using positive by simp
  have "(q*d+r) div d = q" using nonzero zero by (simp add: add.commute)
  then show ?thesis using decomposition by simp
qed

lemma y1_scaled_product_from_base:
  fixes q d v e w :: int
  assumes "q*d=v" "e=1000*d" "w=1000*v"
  shows "q*e=w"
  using assms by (simp add: algebra_simps)

local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val table = Height_Split_Product.empty ()
  fun timed label f =
   let val started = Time.now ()
       val value = f ()
       val _ = writeln ("Y1 quotient " ^ label ^ ": " ^ Time.toString (Time.- (Time.now (), started)))
   in value end
  fun numeral th =
   th |> Thm.prop_of |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> #2 |> HOLogic.dest_number |> #2
  fun integer n = HOLogic.mk_number @{typ int} n
  fun bind name n = (((name,0),@{typ int}),Thm.cterm_of ctxt (integer n))
  fun small_product a b =
    let val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (HOLogic.mk_binop @{const_name times} (integer a, integer b), integer (a*b)))
    in Goal.prove ctxt [] [] goal (fn {context,...} => simp_tac context 1) end
  fun quotient label dividend divisor supplied =
   let
    val _ = if dividend < 0 orelse divisor <= 0 then error "Invalid Y1 quotient bounds" else ()
    val (q,r) = IntInf.divMod (dividend, divisor)
    val product = (case supplied of
      SOME checked => checked
    | NONE => timed (label ^ " small product")
        (fn () => small_product q divisor))
    val rule = Thm.instantiate (TVars.empty, Vars.make
      (map (fn (name,n) => bind name n) [("a",dividend),("d",divisor),("q",q),("r",r)]))
      @{thm y1_quotient_from_remainder}
    fun discharge th = Thm.implies_elim th
      (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
        (fn {context,...} =>
          let val product_only = Simplifier.add_simp product (put_simpset HOL_basic_ss context)
          in simp_tac product_only 1 THEN TRY (simp_tac context 1) end))
    val proof = timed (label ^ " remainder certificate") (fn () => funpow 4 discharge rule)
   in (q,proof) end
  fun publish target q rules =
   let
    val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (target,integer q))
   in Goal.prove ctxt [] [] goal (fn {context,...} =>
     simp_tac (fold Simplifier.add_simp rules (put_simpset HOL_basic_ss context)) 1) end
  val lower_literal = @{thm y1_lower_literal}
  val (s_value,s_quotient) = quotient "S" (numeral lower_literal) 1000 NONE
  val s_literal = timed "S publication" (fn () => publish @{term y1_S} s_value
    [@{thm y1_S_def},lower_literal,s_quotient])
  val decimal = numeral @{thm height_int_pow1000}
  val denominator = 1000*decimal
  val denominator_product = timed "K denominator" (fn () => small_product 1000 decimal)
  val dividend = numeral @{thm y1_lower_square}
  val (k_proposal,_) = IntInf.divMod (dividend,denominator)
  val base_product = timed "K shared scale product"
    (fn () => Height_Determinant.product ctxt table k_proposal decimal)
  val scaled_rule = Thm.instantiate (TVars.empty, Vars.make
    (map (fn (name,n) => bind name n)
      [("q",k_proposal),("d",decimal),("v",k_proposal*decimal),
       ("e",denominator),("w",1000*(k_proposal*decimal))]))
    @{thm y1_scaled_product_from_base}
  val scaled_partial = Thm.implies_elim scaled_rule base_product
  fun discharge_scale th = Thm.implies_elim th
    (denominator_product RS @{thm sym})
  val scaled_product = timed "K scaled product" (fn () =>
    Thm.implies_elim (discharge_scale scaled_partial)
      (small_product 1000 (k_proposal * decimal) RS @{thm sym}))
  val (k_value,k_quotient) = quotient "K" dividend denominator (SOME scaled_product)
  val k_literal = timed "K publication" (fn () => publish @{term y1_K} k_value
    [@{thm y1_K_def},@{thm y1_lower_square},@{thm height_int_pow1000},denominator_product,k_quotient])
  val product_target = HOLogic.mk_Trueprop (HOLogic.mk_eq
    (HOLogic.mk_binop @{const_name times} (@{term y1_K}, @{term "(10::int)^1000"}),
      integer (k_value*decimal)))
  val shared_product = Goal.prove ctxt [] [] product_target (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp [k_literal,@{thm height_int_pow1000},base_product]
      (put_simpset HOL_basic_ss context)) 1)
  val facts = [lower_literal,s_literal,k_literal,base_product,scaled_product,shared_product]
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted Y1 quotient"
  val (_,next) = Local_Theory.note ((@{binding y1_S_literal}, []), [s_literal]) lthy
  val (_,next') = Local_Theory.note ((@{binding y1_K_literal}, []), [k_literal]) next
 in snd (Local_Theory.note ((@{binding y1_K_times_scale}, []), [shared_product]) next') end\<close>

definition y1_w0 :: int where "y1_w0 = y1_u00*y1_F+y1_u01*y1_S+y1_u02*y1_K"
definition y1_w1 :: int where "y1_w1 = y1_u10*y1_F+y1_u11*y1_S+y1_u12*y1_K"
definition y1_g00 :: int where "y1_g00 = y1_u00*y1_u00+y1_u01*y1_u01+y1_u02*y1_u02+y1_w0*y1_w0"
definition y1_g01 :: int where "y1_g01 = y1_u00*y1_u10+y1_u01*y1_u11+y1_u02*y1_u12+y1_w0*y1_w1"
definition y1_g11 :: int where "y1_g11 = y1_u10*y1_u10+y1_u11*y1_u11+y1_u12*y1_u12+y1_w1*y1_w1"
definition y1_det :: int where "y1_det = det_three y1_u00 y1_u01 y1_u02 y1_u10 y1_u11 y1_u12 y1_u20 y1_u21 y1_u22"


ML \<open>
  val checked = @{thms y1_u00_def y1_u01_def y1_u02_def y1_u10_def y1_u11_def y1_u12_def y1_u20_def y1_u21_def y1_u22_def y1_F_def y1_nat_pow997 y1_int_pow997 y1_F_literal y1_S_def y1_K_def y1_quotient_from_remainder y1_scaled_product_from_base y1_K_times_scale y1_lower_literal y1_S_literal y1_K_literal y1_w0_def y1_w1_def y1_g00_def y1_g01_def y1_g11_def y1_det_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
