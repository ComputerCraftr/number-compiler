theory Double_Reverse_Height_Inputs
  imports Double_Reverse_Height_Extension.Double_Reverse_Height_Matrices
    Double_Reverse_Height_Extension.Double_Reverse_Height_Split_Product
    Double_Reverse_Height_Extension.Double_Reverse_Height_Mask_Core
begin

definition bracket_T :: nat where "bracket_T = 1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534327641572735013846230912297024924836055850737212644121497099935831413222665927505592755799950501152782060571470109559971605970274534596862014728517418640889198609552329230484308714321450839762603627995251407989687253396546331808829640620615258352395054745750287759961729835575220337531857011354374603408498847160386899970699004815030544027790316454247823068492936918621580578463111596668713013015618568987237235288509264861249497715421833420428568606014682472077143585487415565706967765372022648544701585880162075847492265722600208558446652145839889394437092659180031138824646815708263010059485870400318648034219489727829064104507263688131373985525611732204024509122770022694112757362728049573810896750401836986836845072579936472906076299694138047565482372899718032680247442062926912485905218100445984215059112024944134172853147810580360337107730918286931471017111168391658172688941975871658215212822951848847208"

definition witness0_F :: int where "witness0_F = 10^1000"
definition witness0_S :: int where witness0_S_source:
  "witness0_S = int (bracket_T div 100)"

text \<open>The quotient proposal is checked by multiply-back and a small
remainder; no large division is performed by the kernel simplifier.\<close>
lemma height_shared_scale_quotient:
  fixes q r :: nat
  assumes "bracket_T = q*100+r" "r < 100"
  shows "int (bracket_T div 100) = int q"
  unfolding assms(1) using assms(2) by simp

local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val t = #2 (HOLogic.dest_number (#2 (HOLogic.dest_eq
    (HOLogic.dest_Trueprop (Thm.concl_of @{thm bracket_T_def})))))
  val (q,r) = IntInf.divMod (t,100)
  val product = Height_Split_Product.prove ctxt (Height_Split_Product.empty ()) q 100
  fun bind (name,n) = ((name,0),Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} n))
  val rule = Drule.infer_instantiate ctxt (map bind [("q",q),("r",r)])
    @{thm height_shared_scale_quotient}
  fun solve th = Thm.implies_elim th
    (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
      (fn {context,...} => simp_tac
        (fold Simplifier.add_simp [@{thm bracket_T_def},product] context) 1))
  val quotient = solve (solve rule)
  val derived = @{thm trans} OF [@{thm witness0_S_source},quotient]
  val fact = Simplifier.full_simplify
    (fold Simplifier.add_simp @{thms of_nat_numeral of_nat_0 of_nat_1}
      (put_simpset HOL_basic_ss ctxt)) derived
  val _ = HOLogic.dest_number (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))))
  val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
    then () else error "Untrusted shared height scale numerator"
 in snd (Local_Theory.note ((@{binding witness0_S_def}, []), [fact]) lthy) end\<close>

definition witness0_Z :: nat where witness0_Z_scaled: "witness0_Z = (2^0 * bracket_T) div 1000"
definition witness0_K :: int where
  "witness0_K = int (height_mask_digits 999 (witness0_Z mod 10^999))"
definition witness0_w0 :: int where "witness0_w0 = witness0_u00*witness0_F+witness0_u01*witness0_S+witness0_u02*witness0_K"
definition witness0_w1 :: int where "witness0_w1 = witness0_u10*witness0_F+witness0_u11*witness0_S+witness0_u12*witness0_K"
definition witness0_g00 :: int where "witness0_g00 = witness0_u00*witness0_u00+witness0_u01*witness0_u01+witness0_u02*witness0_u02+witness0_w0*witness0_w0"
definition witness0_g11 :: int where "witness0_g11 = witness0_u10*witness0_u10+witness0_u11*witness0_u11+witness0_u12*witness0_u12+witness0_w1*witness0_w1"
definition witness0_g01 :: int where "witness0_g01 = witness0_u00*witness0_u10+witness0_u01*witness0_u11+witness0_u02*witness0_u12+witness0_w0*witness0_w1"
definition witness0_delta2 :: int where "witness0_delta2 = witness0_g00*witness0_g11-witness0_g01^2"
definition witness1_F :: int where witness1_F_alias: "witness1_F = witness0_F"
lemmas witness1_F_def = trans[OF witness1_F_alias witness0_F_def]
definition witness1_S :: int where witness1_S_alias: "witness1_S = witness0_S"
lemmas witness1_S_def = trans[OF witness1_S_alias witness0_S_def]
definition witness1_Z :: nat where witness1_Z_scaled: "witness1_Z = (2^1 * bracket_T) div 1000"
definition witness1_K :: int where
  "witness1_K = int (height_mask_digits 999 (witness1_Z mod 10^999))"
definition witness1_w0 :: int where "witness1_w0 = witness1_u00*witness1_F+witness1_u01*witness1_S+witness1_u02*witness1_K"
definition witness1_w1 :: int where "witness1_w1 = witness1_u10*witness1_F+witness1_u11*witness1_S+witness1_u12*witness1_K"
definition witness1_g00 :: int where "witness1_g00 = witness1_u00*witness1_u00+witness1_u01*witness1_u01+witness1_u02*witness1_u02+witness1_w0*witness1_w0"
definition witness1_g11 :: int where "witness1_g11 = witness1_u10*witness1_u10+witness1_u11*witness1_u11+witness1_u12*witness1_u12+witness1_w1*witness1_w1"
definition witness1_g01 :: int where "witness1_g01 = witness1_u00*witness1_u10+witness1_u01*witness1_u11+witness1_u02*witness1_u12+witness1_w0*witness1_w1"
definition witness1_delta2 :: int where "witness1_delta2 = witness1_g00*witness1_g11-witness1_g01^2"
definition witness2_F :: int where witness2_F_alias: "witness2_F = witness0_F"
lemmas witness2_F_def = trans[OF witness2_F_alias witness0_F_def]
definition witness2_S :: int where witness2_S_alias: "witness2_S = witness0_S"
lemmas witness2_S_def = trans[OF witness2_S_alias witness0_S_def]
definition witness2_Z :: nat where witness2_Z_scaled: "witness2_Z = (2^2 * bracket_T) div 1000"
definition witness2_K :: int where
  "witness2_K = int (height_mask_digits 999 (witness2_Z mod 10^999))"
definition witness2_w0 :: int where "witness2_w0 = witness2_u00*witness2_F+witness2_u01*witness2_S+witness2_u02*witness2_K"
definition witness2_w1 :: int where "witness2_w1 = witness2_u10*witness2_F+witness2_u11*witness2_S+witness2_u12*witness2_K"
definition witness2_g00 :: int where "witness2_g00 = witness2_u00*witness2_u00+witness2_u01*witness2_u01+witness2_u02*witness2_u02+witness2_w0*witness2_w0"
definition witness2_g11 :: int where "witness2_g11 = witness2_u10*witness2_u10+witness2_u11*witness2_u11+witness2_u12*witness2_u12+witness2_w1*witness2_w1"
definition witness2_g01 :: int where "witness2_g01 = witness2_u00*witness2_u10+witness2_u01*witness2_u11+witness2_u02*witness2_u12+witness2_w0*witness2_w1"
definition witness2_delta2 :: int where "witness2_delta2 = witness2_g00*witness2_g11-witness2_g01^2"
definition witness3_F :: int where witness3_F_alias: "witness3_F = witness0_F"
lemmas witness3_F_def = trans[OF witness3_F_alias witness0_F_def]
definition witness3_S :: int where witness3_S_alias: "witness3_S = witness0_S"
lemmas witness3_S_def = trans[OF witness3_S_alias witness0_S_def]
definition witness3_Z :: nat where witness3_Z_scaled: "witness3_Z = (2^3 * bracket_T) div 1000"
definition witness3_K :: int where
  "witness3_K = int (height_mask_digits 999 (witness3_Z mod 10^999))"
definition witness3_w0 :: int where "witness3_w0 = witness3_u00*witness3_F+witness3_u01*witness3_S+witness3_u02*witness3_K"
definition witness3_w1 :: int where "witness3_w1 = witness3_u10*witness3_F+witness3_u11*witness3_S+witness3_u12*witness3_K"
definition witness3_g00 :: int where "witness3_g00 = witness3_u00*witness3_u00+witness3_u01*witness3_u01+witness3_u02*witness3_u02+witness3_w0*witness3_w0"
definition witness3_g11 :: int where "witness3_g11 = witness3_u10*witness3_u10+witness3_u11*witness3_u11+witness3_u12*witness3_u12+witness3_w1*witness3_w1"
definition witness3_g01 :: int where "witness3_g01 = witness3_u00*witness3_u10+witness3_u01*witness3_u11+witness3_u02*witness3_u12+witness3_w0*witness3_w1"
definition witness3_delta2 :: int where "witness3_delta2 = witness3_g00*witness3_g11-witness3_g01^2"

lemma decimal_step:
  fixes a b :: nat
  assumes "10^n=a" "a*a=b" "n+n=k"
  shows "10^k=b" by (simp only: assms(3)[symmetric] power_add assms(1,2))

lemma decimal_succ:
  fixes a b :: nat
  assumes "10^n=a" "a*10=b" "Suc n=k"
  shows "10^k=b" by (simp only: assms(3)[symmetric] power_Suc assms(1,2) mult.commute[of 10 a])

ML \<open>
structure Height_Decimal =
struct
fun power ctxt n =
 let
   val table = Height_Split_Product.empty ()
   fun num v = HOLogic.mk_number @{typ nat} v
   fun bind (name,v) = (((name,0),@{typ nat}),Thm.cterm_of ctxt (num v))
   fun derive 0 = (1,@{lemma "(10::nat)^0=1" by simp})
     | derive k =
       let
         val even = k mod 2 = 0
         val i = if even then k div 2 else k - 1
         val (a,th) = derive i
         val b = if even then a*a else a*10
         val rule = Thm.instantiate (TVars.empty,Vars.make (map bind [("a",a),("b",b),("n",i),("k",k)]))
           (if even then @{thm decimal_step} else @{thm decimal_succ})
         val left = Thm.implies_elim rule th
         fun solve t = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of t 1)) (fn {context,...} => simp_tac context 1)
         val times = if even then Height_Split_Product.prove ctxt table a a else solve left
         val result = Thm.implies_elim left times
       in (b,Thm.implies_elim result (solve result)) end
 in #2 (derive n) end
end
\<close>

lemma height_scaled_floor:
  fixes z t q r :: nat
  assumes "z = (2^i * t) div 1000" "2^i * t = r + q * 1000" "r < 1000"
  shows "z = q"
  unfolding assms(1,2) using assms(3) by simp

local_setup \<open>fn lthy =>
 let
   val ctxt = Local_Theory.target_of lthy
   val t = #2 (HOLogic.dest_number (#2 (HOLogic.dest_eq
     (HOLogic.dest_Trueprop (Thm.concl_of @{thm bracket_T_def})))))
   fun derive (i, scaled, name) thy =
     let
       val (q,r) = IntInf.divMod (IntInf.pow (2,i) * t, 1000)
       fun bind (key,n) = ((key,0), Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} n))
       val rule = Drule.infer_instantiate ctxt (map bind [("q",q),("r",r)])
         @{thm height_scaled_floor}
       fun solve th = Thm.implies_elim th
         (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
           (fn {context,...} => simp_tac (context |> Simplifier.add_simps @{thms bracket_T_def}) 1))
       val result = solve (solve (rule OF [scaled]))
     in snd (Local_Theory.note ((name, []), [result]) thy) end
 in fold derive
   [(0,@{thm witness0_Z_scaled},@{binding witness0_Z_def}),
    (1,@{thm witness1_Z_scaled},@{binding witness1_Z_def}),
    (2,@{thm witness2_Z_scaled},@{binding witness2_Z_def}),
    (3,@{thm witness3_Z_scaled},@{binding witness3_Z_def})] lthy end\<close>

local_setup \<open>fn lthy =>
 let val th = Height_Decimal.power (Local_Theory.target_of lthy) 999
 in snd (Local_Theory.note ((@{binding height_pow999}, []), [th]) lthy) end\<close>

lemma height_power_step: "(10::nat)^1000 = 10^999 * 10"
proof -
  have exponent: "(1000::nat) = Suc 999" by simp
  show ?thesis unfolding exponent by (rule power_Suc2)
qed

local_setup \<open>fn lthy =>
 let
   val ctxt = Local_Theory.target_of lthy
   val rhs = Conv.arg_conv (Conv.arg_conv (Simplifier.rewrite ctxt))
   val th = Conv.fconv_rule rhs @{thm height_power_step[unfolded height_pow999]}
 in snd (Local_Theory.note ((@{binding height_nat_pow1000}, []), [th]) lthy) end\<close>

lemmas height_int_pow1000 =
  arg_cong[OF height_nat_pow1000, of int, unfolded of_nat_power of_nat_numeral]

ML \<open>
  val _ = map (fn th => HOLogic.dest_number
    (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th)))))
    @{thms witness0_Z_def witness1_Z_def witness2_Z_def witness3_Z_def height_pow999 height_nat_pow1000 height_int_pow1000};
  val checked = @{thms decimal_step decimal_succ height_int_pow1000 height_shared_scale_quotient witness0_F_def witness0_S_source witness0_S_def witness0_K_def witness0_Z_def witness0_w0_def witness0_w1_def witness0_g00_def witness0_g11_def witness0_g01_def witness0_delta2_def witness1_F_def witness1_S_def witness1_K_def witness1_Z_def witness1_w0_def witness1_w1_def witness1_g00_def witness1_g11_def witness1_g01_def witness1_delta2_def witness2_F_def witness2_S_def witness2_K_def witness2_Z_def witness2_w0_def witness2_w1_def witness2_g00_def witness2_g11_def witness2_g01_def witness2_delta2_def witness3_F_def witness3_S_def witness3_K_def witness3_Z_def witness3_w0_def witness3_w1_def witness3_g00_def witness3_g11_def witness3_g01_def witness3_delta2_def bracket_T_def height_scaled_floor height_pow999 height_nat_pow1000};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
