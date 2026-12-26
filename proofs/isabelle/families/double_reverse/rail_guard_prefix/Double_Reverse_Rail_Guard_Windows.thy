theory Double_Reverse_Rail_Guard_Windows
  imports Double_Reverse_Rail_Guard_Prefix
begin

text \<open>Three overlapping decimal triples determine a five-digit window.
Join on both shared digits at each seam. All three buckets come from the
same oriented guard. No independent choice of a remote digit is needed.\<close>

definition rail_triple_join where
  "rail_triple_join g i = concat (map (\<lambda>a. concat (map (\<lambda>b.
     map (\<lambda>c. [t_d0 a, t_d1 a, t_d2 a, t_d2 b, t_d2 c])
       (filter (\<lambda>c. b mod 100 = c div 10) (g ! (i+2))))
     (filter (\<lambda>b. a mod 100 = b div 10) (g ! (i+1))))) (g ! i))"

lemma rail_triple_join_member:
  assumes "a \<in> set (g ! i)" "b \<in> set (g ! (i+1))" "c \<in> set (g ! (i+2))"
    "a mod 100 = b div 10" "b mod 100 = c div 10"
  shows "[t_d0 a, t_d1 a, t_d2 a, t_d2 b, t_d2 c] \<in> set (rail_triple_join g i)"
  using assms unfolding rail_triple_join_def by auto

lemma rail_guard_five_window:
  assumes dec: "reflected_decimal w" and adm: "guard_admits w g"
    and room: "i+2 < length g"
  shows "seed37_five_window w i \<in> set (rail_triple_join g i)"
proof -
  have fit: "i+4 < length w" using adm room unfolding guard_admits_def by arith
  have bounds: "i+2 < length w" "i+1+2 < length w" "i+2+2 < length w"
    using fit by arith+
  have inside: "word_triple w i \<in> set (g ! i)"
    "word_triple w (i+1) \<in> set (g ! (i+1))"
    "word_triple w (i+2) \<in> set (g ! (i+2))"
    using room adm unfolding guard_admits_def by auto
  note a = word_triple_unpack[OF dec_nth3[OF dec bounds(1)]]
  note b = word_triple_unpack[OF dec_nth3[OF dec bounds(2)]]
  note c = word_triple_unpack[OF dec_nth3[OF dec bounds(3)]]
  have seams: "word_triple w i mod 100 = word_triple w (i+1) div 10"
    "word_triple w (i+1) mod 100 = word_triple w (i+2) div 10"
    using a(6) b(5,6) c(5) by (simp_all add: word_triple_def add.assoc)
  have base: "i \<le> length w" using fit by arith
  have len: "5 \<le> length (drop i w)" using fit by simp
  have digits: "seed37_five_window w i = [w!i,w!(i+1),w!(i+2),w!(i+3),w!(i+4)]"
    unfolding seed37_five_window_def
    by (subst map_nth_upt0[OF len, symmetric]) (simp add: upt_rec nth_drop[OF base] numeral_eq_Suc)
  show ?thesis using rail_triple_join_member[OF inside seams] a(2,3,4) b(4) c(4)
    by (simp add: digits word_triple_def numeral_eq_Suc)
qed

text \<open>At each strictly positive lap the final guard applies before
widening to the next anchor. Keep the exact terminal image distinct
from that enlarged cover.\<close>

lemma rail_terminal_guard:
  assumes chain: "guard_reaches p False cut g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits w g" and af: "guard_admits (rev w) f"
    and pos: "0 < p" and parity: "even p"
  shows "guard_admits ((reflected_physical_word 2 ^^ (Suc k * p)) w) h"
proof -
  let ?v = "(reflected_physical_word 2 ^^ (k*p)) w"
  have n: "guard_admits (if False then rev w else w) g"
    and r: "guard_admits (if False then w else rev w) f" using an af by simp_all
  note cycle = guard_reaches_iterate_cycles[OF pos parity chain near far dec ne n r, of k]
  have inputs: "reflected_decimal ?v" "?v \<noteq> []"
    "guard_admits (if False then rev ?v else ?v) g"
    "guard_admits (if False then ?v else rev ?v) f"
    using cycle by (simp_all add: Let_def)
  have last: "guard_admits ((reflected_physical_word 2 ^^ p) ?v) h"
    using chain[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2,
      rule_format, OF inputs] by (simp add: Let_def parity)
  have index: "Suc k * p = p + k*p" by (simp add: add.commute)
  show ?thesis using last by (simp only: index funpow_add comp_apply)
qed

definition rail_151_guard_projection where
  "rail_151_guard_projection g h \<longleftrightarrow>
    158 \<le> length g \<and> 158 \<le> length h \<and>
    list_all (\<lambda>i.
      rail_triple_join g (150+i) = snd (rail_196_151_source_decoded_rows ! i) \<and>
      rail_triple_join h (150+i) = fst (rail_196_151_source_decoded_rows ! (6+i)) \<and>
      snd (rail_196_151_source_decoded_rows ! (6+i)) = snd (rail_196_151_source_decoded_rows ! i))
      [0..<6]"

lemma rail_151_guard_image:
  assumes chain: "guard_reaches 384 False 151 g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and an: "guard_admits nested_origin g" and af: "guard_admits (rev nested_origin) f"
    and projected: "rail_151_guard_projection g h"
    and ix: "i < 6"
  shows "seed37_five_window (rail_151_row (Suc k * 384)) (150+i)
      \<in> set (fst (rail_196_151_source_decoded_rows ! (6+i)))"
proof -
  have pos: "0 < (384::nat)" and par: "even (384::nat)" by simp_all
  note terminal = rail_terminal_guard[OF chain near far anchor_decimal anchor_ne an af pos par, of k]
  have row: "rail_151_row (Suc k * 384) =
      (reflected_physical_word 2 ^^ (Suc k * 384)) nested_origin"
    by (simp only: add.commute[of 3005 "Suc k * 384"] funpow_add comp_apply)
  have adm: "guard_admits (rail_151_row (Suc k * 384)) h" using terminal row by metis
  have fit: "150+i+2 < length h" using projected ix
    unfolding rail_151_guard_projection_def by arith
  have image: "rail_triple_join h (150+i) =
      fst (rail_196_151_source_decoded_rows ! (6+i))"
    using projected ix unfolding rail_151_guard_projection_def list_all_iff by auto
  show ?thesis by (subst image[symmetric], rule rail_guard_five_window[OF seed196_physical_decimal adm fit])
qed

local_setup \<open>fn lthy =>
  let
    val pending = @{thm rail_151_guard_image} OF
      [@{thm rail_151_guard_inputs(1)}, @{thm cut151_near_closes},
       @{thm cut151_far_closes}, @{thm rail_151_guard_inputs(2)}, @{thm rail_151_guard_inputs(3)}]
    val projected = Goal.prove lthy [] [] (Thm.term_of (Thm.cprem_of pending 1))
      (fn {context,...} => simp_tac (context |> Simplifier.add_simps
        @{thms rail_151_guard_projection_def rail_triple_join_def
          t_d0_def t_d1_def t_d2_def seed196_rup_rows
          rail_196_151_source_words_def upt_rec}) 1)
    val (_, bound) = Local_Theory.note ((@{binding rail_151_guard_rows},[]),[projected]) lthy
  in #2 (Local_Theory.note ((@{binding rail_151_return_image},[]),
       [Thm.implies_elim pending projected]) bound) end
\<close>

theorem rail_151_all_laps:
  assumes ix: "i < 6"
  shows "seed37_five_window (rail_151_row (k * 384)) (150+i)
    \<in> set (snd (rail_196_151_source_decoded_rows ! i))"
proof (cases k)
  case 0
  then show ?thesis using seed196_rup_anchor_window[OF ix] by simp
next
  case (Suc n)
  have length: "length rail_196_151_source_decoded_rows = 13"
    by (simp add: seed196_rup_rows)
  have valid: "6+i < length rail_196_151_source_decoded_rows" using length ix by arith
  have anchor: "snd (rail_196_151_source_decoded_rows ! (6+i)) =
      snd (rail_196_151_source_decoded_rows ! i)"
    using rail_151_guard_rows ix unfolding rail_151_guard_projection_def list_all_iff by auto
  note image = rail_151_return_image[OF ix, of n]
  note included = rail_196_151_source_words_included[rule_format, OF valid]
  show ?thesis using subsetD[OF included image] by (simp only: anchor Suc)
qed

ML \<open>
  val checked = @{thms rail_guard_five_window rail_terminal_guard rail_151_guard_rows
    rail_151_return_image rail_151_all_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical rail window projection";
\<close>

end
