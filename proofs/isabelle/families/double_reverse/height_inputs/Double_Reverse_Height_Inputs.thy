theory Double_Reverse_Height_Inputs
  imports Double_Reverse_Height_Extension.Double_Reverse_Height_Matrices
    Double_Reverse_Height_Extension.Double_Reverse_Height_Split_Product
begin

fun height_mask_digits :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "height_mask_digits 0 v = 0"
| "height_mask_digits (Suc n) v = (if 5 \<le> v mod 10 then 1 else 0) + 10 * height_mask_digits n (v div 10)"

definition bracket_T :: nat where "bracket_T = 1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534327641572735013846230912297024924836055850737212644121497099935831413222665927505592755799950501152782060571470109559971605970274534596862014728517418640889198609552329230484308714321450839762603627995251407989687253396546331808829640620615258352395054745750287759961729835575220337531857011354374603408498847160386899970699004815030544027790316454247823068492936918621580578463111596668713013015618568987237235288509264861249497715421833420428568606014682472077143585487415565706967765372022648544701585880162075847492265722600208558446652145839889394437092659180031138824646815708263010059485870400318648034219489727829064104507263688131373985525611732204024509122770022694112757362728049573810896750401836986836845072579936472906076299694138047565482372899718032680247442062926912485905218100445984215059112024944134172853147810580360337107730918286931471017111168391658172688941975871658215212822951848847208"

definition witness0_F :: int where "witness0_F = 10^1000"
definition witness0_S :: int where "witness0_S = 14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415727350138462309122970249248360558507372126441214970999358314132226659275055927557999505011527820605714701095599716059702745345968620147285174186408891986095523292304843087143214508397626036279952514079896872533965463318088296406206152583523950547457502877599617298355752203375318570113543746034084988471603868999706990048150305440277903164542478230684929369186215805784631115966687130130156185689872372352885092648612494977154218334204285686060146824720771435854874155657069677653720226485447015858801620758474922657226002085584466521458398893944370926591800311388246468157082630100594858704003186480342194897278290641045072636881313739855256117322040245091227700226941127573627280495738108967504018369868368450725799364729060762996941380475654823728997180326802474420629269124859052181004459842150591120249441341728531478105803603371077309182869314710171111683916581726889419758716582152128229518488472"
definition witness0_K :: int where "witness0_K = 110010011001100111100001111011111110111011101010011111101110100011010001001110011100001100110101000101000100011000100101011110101000100000011011101100000000111101101110111111110100010110010110010001111110101110010100111110000101101001100111011101110001000010001100000010101110100101111010001111111010011101000101101100100101011010011010101110011111110101101111000001100111000010010100001011101010011111110111000101000100001110001010001100011010101101100110111010000111111100000001101111111001001011101010110001011101000100000001111101000110010011000111011001111101111111010000101100100111110010011101010011100100001111001110001101111010001010111010000001100101101101010000011011110000001101000001011101101010000101010111000010111101100100000000101000110000110000111010101001110100111110000101111101101010111101010101011011110001001111010010111101000110001000010101100011101001000001110001011000000100000010110001100110010001001100101011100010001000011010111010111100111110111001000100110101101"
definition witness0_Z :: nat where witness0_Z_scaled: "witness0_Z = (2^0 * bracket_T) div 1000"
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
definition witness1_K :: int where "witness1_K = 101001000101010011100011001001011011001000110110111001010011011110010111100000011100111011111010001010001110010100110001101110000100010001011000110011110110101001000111000011100111100000001110000000100001001100000100101011010100001011000101010111011001000111010111101001100100111101001011110100101111010101110010110101111010000000101100110001010100111101100011110010000111010100000101101001101111110000110111100011001100010011011110100101011101001111110101000010011101000010001001001000001001110010010111001101100011111000100111100111001000001010100010011010110100000000101100100001011011000010110000010110110100001000001001110000010111111111110011001010010011101010100001101000001110100100101011011001111011111001001000101011010101110010000010001001001001100001011001100101011011001100110100100110110110110001011110101100010111011011011000110101111001011010010110001110100110100001000110111000001000001111011001101011100010100110001010101110110100000000001110001001011110110100001000001101100111110"
definition witness1_Z :: nat where witness1_Z_scaled: "witness1_Z = (2^1 * bracket_T) div 1000"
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
definition witness2_K :: int where "witness2_K = 111110001010010011001110111101110000011111100101110010101101110110101100101001011000110001000111010100011010100101011011111000000000101110111011111011100001110110110100000010000011100000100001000011110001001111000110011001011001011100011110110111110001001001100101000111011100011010000100110001100111101000111011001001001110010010000001110001110000010001101101000000110010001001001001011000100111011100101111110111001010000011000010011101110010010110101110011000000110001011110110010010010011101101100010001011000111110110111000110100010000011101111001110000101110010101110010011010110011101000100101000011111010110000100000111101110011111111101010101100000111011111010100010000001100010100010110001111111100001011001001010110101011100000001101101011001010010010111010001010100011011000111000101001101001010010001101110100001011111110010010101010111110000100111111010101101100100110000110101110001001011111101110000110000000000001000100110001101110011000110111100110111111100011100110110010101011011"
definition witness2_Z :: nat where witness2_Z_scaled: "witness2_Z = (2^2 * bracket_T) div 1000"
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
definition witness3_K :: int where "witness3_K = 101011110110010000101110111110101111011000001110111000001100101111101111111000100000010100000110110000111101011011011011111001101111100010110111111011110001110001000000100001011100001000011010110110111011110101110011011110111001101001001001000111111001100100110011100110101101000101000110000010101011001010010110010101000110100011101010001111000000011110101110100110100010111010100111101011110111010011011111110001100000010000000100100110110101100011001110100101100110110001100000000101110111111110001010001111111110100010111010001101101001011111101001110111000101111100000111010011011100111000011101111101001110100111011110001011101001011011100010000001000111010101111000010011111110000101010010111101100100100101011001101010110110000110111100011010110010010110100011100100011110011010000000111110110110110101010110001100011110000010100111110011100010000111101100001011111000100100111110100010111011110010010101010010100110111110101001011010111001111001000011010100101101110011100100110100110111"
definition witness3_Z :: nat where witness3_Z_scaled: "witness3_Z = (2^3 * bracket_T) div 1000"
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
  have exponent: "(1000::nat) = 999 + 1" by simp
  show ?thesis by (simp only: exponent power_add power_one)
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
  val checked = @{thms decimal_step decimal_succ height_int_pow1000 witness0_F_def witness0_S_def witness0_K_def witness0_Z_def witness0_w0_def witness0_w1_def witness0_g00_def witness0_g11_def witness0_g01_def witness0_delta2_def witness1_F_def witness1_S_def witness1_K_def witness1_Z_def witness1_w0_def witness1_w1_def witness1_g00_def witness1_g11_def witness1_g01_def witness1_delta2_def witness2_F_def witness2_S_def witness2_K_def witness2_Z_def witness2_w0_def witness2_w1_def witness2_g00_def witness2_g11_def witness2_g01_def witness2_delta2_def witness3_F_def witness3_S_def witness3_K_def witness3_Z_def witness3_w0_def witness3_w1_def witness3_g00_def witness3_g11_def witness3_g01_def witness3_delta2_def bracket_T_def height_scaled_floor height_pow999 height_nat_pow1000};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
