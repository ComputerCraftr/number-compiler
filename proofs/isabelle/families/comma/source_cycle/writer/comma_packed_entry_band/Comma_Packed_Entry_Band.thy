theory Comma_Packed_Entry_Band
  imports Comma_Source_Entry_Release.Comma_Source_Entry_Release
begin

lemma signed_packed_join:
  fixes lower upper inlet R S :: int
  assumes radix: "0 < R" "0 < S"
  defines "q \<equiv> (lower+inlet) div R"
  shows "(lower+inlet+R*upper) div (R*S) = (q+upper) div S"
    and "(lower+inlet+R*upper) mod (R*S) =
      (lower+inlet) mod R + R*((q+upper) mod S)"
proof -
  have div: "(lower+inlet+R*upper) div R = q+upper"
    using radix(1) unfolding q_def by (simp add: mult.commute)
  have nonnegative: "0 \<le> S" using radix by simp
  show "(lower+inlet+R*upper) div (R*S) = (q+upper) div S"
    by (simp only: zdiv_zmult2_eq[OF nonnegative] div)
  have residue: "(lower+inlet+R*upper) mod R = (lower+inlet) mod R"
    by simp
  have "(lower+inlet+R*upper) mod (R*S) =
      R*((lower+inlet+R*upper) div R mod S) + (lower+inlet+R*upper) mod R"
    by (rule zmod_zmult2_eq[OF nonnegative])
  also have "... = R*((q+upper) mod S) + (lower+inlet) mod R"
    by (simp only: div residue)
  also have "... = (lower+inlet) mod R + R*((q+upper) mod S)"
    by (rule add.commute)
  finally show "(lower+inlet+R*upper) mod (R*S) =
      (lower+inlet) mod R + R*((q+upper) mod S)" .
qed

lemma packed_carry_contract:
  fixes transfer R l h x y :: int
  assumes radix: "1 < R" and domain: "l \<le> x" "x \<le> h" "l \<le> y" "y \<le> h"
    and span: "h-l \<le> R" and ordered: "x \<le> y"
  shows "(transfer+x) div R \<le> (transfer+y) div R"
    and "(transfer+y) div R \<le> (transfer+x) div R + 1"
proof -
  have positive: "0 < R" using radix by simp
  show "(transfer+x) div R \<le> (transfer+y) div R"
    by (rule zdiv_mono1[OF _ positive]) (use ordered in simp)
  have "transfer+y \<le> (transfer+x)+R" using domain span by linarith
  then have "(transfer+y) div R \<le> ((transfer+x)+R) div R"
    by (rule zdiv_mono1[OF _ positive])
  also have "... = (transfer+x) div R + 1"
    by (rule div_add_self2) (use positive in simp)
  finally show "(transfer+y) div R \<le> (transfer+x) div R + 1" .
qed

lemma packed_closed_return_fixed:
  fixes f :: "int \<Rightarrow> int" and l h inlet :: int
  assumes inlet: "l \<le> inlet" "inlet \<le> h"
    and closed: "\<And>x. l \<le> x \<Longrightarrow> x \<le> h \<Longrightarrow> l \<le> f x \<and> f x \<le> h"
    and monotone: "\<And>x y. x \<le> y \<Longrightarrow> f x \<le> f y"
    and gap: "\<And>x y. l \<le> x \<Longrightarrow> x \<le> h \<Longrightarrow> l \<le> y \<Longrightarrow> y \<le> h
      \<Longrightarrow> x \<le> y \<Longrightarrow> f y \<le> f x + 1"
  shows "f (f (f inlet)) = f (f inlet)"
proof -
  let ?a = "f inlet"
  let ?b = "f ?a"
  let ?d = "f ?b"
  have a: "l \<le> ?a" "?a \<le> h" using closed[OF inlet] by simp_all
  have b: "l \<le> ?b" "?b \<le> h" using closed[OF a] by simp_all
  show ?thesis
  proof (cases "inlet \<le> ?a")
    case True
    have ord: "?a \<le> ?b" by (rule monotone[OF True])
    have step: "?b \<le> ?d" by (rule monotone[OF ord])
    have "inlet \<le> ?b" using True ord by simp
    have cap: "?d \<le> ?a+1" by (rule gap[OF inlet b \<open>inlet \<le> ?b\<close>])
    show ?thesis
    proof (cases "?a = ?b")
      case True
      then show ?thesis by metis
    next
      case False
      then show ?thesis using step cap ord by linarith
    qed
  next
    case False
    have old: "?a \<le> inlet" using False by simp
    have ord: "?b \<le> ?a" by (rule monotone[OF old])
    have step: "?d \<le> ?b" by (rule monotone[OF ord])
    have "?b \<le> inlet" using old ord by simp
    have cap: "?a \<le> ?d+1" by (rule gap[OF b inlet \<open>?b \<le> inlet\<close>])
    show ?thesis
    proof (cases "?a = ?b")
      case True
      then show ?thesis by metis
    next
      case False
      then show ?thesis using step cap ord by linarith
    qed
  qed
qed

lemma packed_motif_second_pass:
  fixes transfer R l h inlet :: int
  assumes radix: "1 < R" and inlet: "l \<le> inlet" "inlet \<le> h" and span: "h-l \<le> R"
    and ends: "l \<le> (transfer+l) div R" "(transfer+h) div R \<le> h"
  defines "f \<equiv> \<lambda>x. (transfer+x) div R"
  shows "f (f (f inlet)) = f (f inlet)"
proof -
  have positive: "0 < R" using radix by simp
  have mono: "f x \<le> f y" if "x \<le> y" for x y
    unfolding f_def by (rule zdiv_mono1[OF _ positive]) (use that in simp)
  have closed: "l \<le> f x \<and> f x \<le> h" if "l \<le> x" "x \<le> h" for x
    using ends mono[OF that(1)] mono[OF that(2)] unfolding f_def by auto
  have diam: "f y \<le> f x + 1" if "l \<le> x" "x \<le> h" "l \<le> y" "y \<le> h" "x \<le> y" for x y
    unfolding f_def by (rule packed_carry_contract(2)[OF radix that(1-4) span that(5)])
  show ?thesis by (rule packed_closed_return_fixed[OF inlet closed mono diam])
qed

lemma signed_zero_source_fixed:
  fixes radix inlet :: int
  assumes radix: "1 < radix" and signed: "inlet = -1 \<or> inlet = 0"
  shows "inlet div radix = inlet" "inlet mod radix = -inlet*(radix-1)"
proof -
  have range: "0 \<le> radix-1" "radix-1 < radix" using radix by auto
  have zero: "(radix-1) div radix = 0" using radix range by (simp add: zdiv_eq_0_iff)
  have split: "(radix-1) div radix = (-1) div radix + 1"
    using div_add_self2[of radix "-1::int"] radix by (simp add: algebra_simps)
  show "inlet div radix = inlet" using signed split zero by auto
  then show "inlet mod radix = -inlet*(radix-1)"
    using div_mult_mod_eq[of inlet radix] signed by (auto simp add: algebra_simps)
qed

lemma signed_sparse_cut:
  fixes b a scale R :: int
  assumes scale: "0 < scale" and factor: "R = scale*T" "0 < T"
    and seam: "b div scale = inlet" "inlet = -1 \<or> inlet = 0"
  shows "a*R+b = (a+inlet)*R + scale*(-inlet*(T-1)) + b mod scale"
proof -
  have split: "b = (b div scale)*scale + b mod scale"
    using div_mult_mod_eq[of b scale] by simp
  show ?thesis using split unfolding factor(1) seam(1) by (simp add: algebra_simps)
qed

lemma directed_signed_band_seam:
  "((46*((10::int)^16-1)+45) div (10^16), (46*((10::int)^16-1)+45) mod (10^16)) = (45,10^16-1)"
  "((46*((10::int)^16-1)+46) div (10^16), (46*((10::int)^16-1)+46) mod (10^16)) = (46,0)"
  by code_simp+

text \<open>The symbolic Entry chart supplies the signed low correction and
physical phase. The split is exact at any guarded cut, including a
transported cut inside the identical zero-input span.\<close>

theorem source20_entry_sparse_band:
  fixes k j :: nat and t R c scale T inlet beta b :: int
  assumes guard: "46*j+46*((10-j mod 10) mod 10)+180 \<le> 10^(929+924*k)"
    and offset: "int j = t*R+c"
    and scale: "0 < scale" "R = scale*T" "0 < T"
  defines "beta \<equiv> int 3 + int (comma_period_displacement 1 3 (j mod 10)) - 46*int (j mod 10)"
    and "b \<equiv> 46*c+beta"
  assumes seam: "b div scale = inlet" "inlet = -1 \<or> inlet = 0"
  shows "int (comma_source20_exact_query (source20_relative_entry_clock k+j)) =
      (10::int)^(929+924*k) + (46*t+inlet)*R + scale*(-inlet*(T-1)) + b mod scale"
proof -
  let ?p = "929+924*k"
  have exponent: "5 \<le> ?p" and phase: "?p mod 924 = 5" by simp_all
  have L: "0 < (10::nat)" and P: "0 < (460::nat)" and period: "(460::nat) = 46*10" by simp_all
  have cost: "46*j+46*((10-j mod 10) mod 10)+3+177 \<le> 10^?p" using guard by (simp add: add.assoc)
  have steps: "j \<le> ((10^?p-3-177) div 460)*10"
    by (rule entry_complete_period_bound[OF L P period cost])
  have affine: "int (comma_symbolic_entry_cut 1 ?p 0 3 j) = (10::int)^?p + 46*int j + beta"
    using comma_entry_affine_cut(2)[where p="?p" and offset=3 and j=j and M=46]
      exponent phase steps source_entry_1_0_3_constants unfolding beta_def by simp
  have query: "int (comma_source20_exact_query (source20_relative_entry_clock k+j)) =
    (10::int)^?p + 46*int j + beta"
    using affine source20_relative_entry_guarded_cut[OF guard] by simp
  have converted: "46*int j + beta = (46*t)*R+b"
    unfolding offset b_def by (simp add: algebra_simps)
  note split = signed_sparse_cut[OF scale seam, of "46*t"]
  show ?thesis unfolding query using converted split by (simp add: algebra_simps)
qed

ML \<open>
  val checked = @{thms signed_packed_join packed_carry_contract packed_closed_return_fixed
    packed_motif_second_pass signed_zero_source_fixed signed_sparse_cut directed_signed_band_seam source20_entry_sparse_band};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma packed Entry band used an untrusted proof";
\<close>

end
