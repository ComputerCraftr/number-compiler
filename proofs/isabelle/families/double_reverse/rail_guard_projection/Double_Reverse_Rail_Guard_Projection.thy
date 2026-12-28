theory Double_Reverse_Rail_Guard_Projection
  imports Double_Reverse_Cut_Guards.Double_Reverse_Guard_Rules
    Rail_RUP_Source_Generic.Rail_RUP_Source_Generic
    Rail_RUP_Blocks.Rail_RUP_Blocks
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
  shows "take 5 (drop i w) \<in> set (rail_triple_join g i)"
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
  have digits: "take 5 (drop i w) = [w!i,w!(i+1),w!(i+2),w!(i+3),w!(i+4)]"
    by (subst map_nth_upt0[OF len, symmetric]) (simp add: upt_rec nth_drop[OF base] numeral_eq_Suc)
  show ?thesis using rail_triple_join_member[OF inside seams] a(2,3,4) b(4) c(4)
    by (subst digits, simp add: word_triple_def numeral_eq_Suc)
qed

text \<open>At each strictly positive lap the final guard applies before
widening to the next anchor. Keep the exact terminal image distinct
from that enlarged cover.\<close>

abbreviation rail_face where
  "rail_face side w \<equiv> if side then rev w else w"

lemma rail_terminal_guard:
  assumes chain: "guard_reaches p side cut g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits (rail_face side w) g" and af: "guard_admits (if side then w else rev w) f"
    and pos: "0 < p" and parity: "even p"
  shows "reflected_decimal (rail_face side ((reflected_physical_word 2 ^^ (Suc k * p)) w)) \<and>
    guard_admits (rail_face side ((reflected_physical_word 2 ^^ (Suc k * p)) w)) h"
proof -
  let ?v = "(reflected_physical_word 2 ^^ (k*p)) w"
  let ?u = "(reflected_physical_word 2 ^^ p) ?v"
  note cycle = guard_reaches_iterate_cycles[OF pos parity chain near far dec ne an af, of k]
  have inputs: "reflected_decimal ?v" "?v \<noteq> []"
    "guard_admits (rail_face side ?v) g"
    "guard_admits (if side then ?v else rev ?v) f"
    using cycle by (simp_all add: Let_def)
  have last: "reflected_decimal ?u \<and> guard_admits (rail_face side ?u) h"
    using chain[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2,
      rule_format, OF inputs] by (simp add: Let_def parity)
  have index: "Suc k * p = p + k*p" by (simp add: add.commute)
  show ?thesis unfolding index funpow_add comp_apply
    using last by (cases side) (simp_all add: list_all_iff)
qed

definition rail_guard_projection where
  "rail_guard_projection start count rows g h \<longleftrightarrow>
    start+count+2 \<le> length g \<and> start+count+2 \<le> length h \<and>
    count+count \<le> length rows \<and>
    list_all (\<lambda>i.
      rail_triple_join g (start+i) = snd (rows ! i) \<and>
      rail_triple_join h (start+i) = fst (rows ! (count+i)) \<and>
      snd (rows ! (count+i)) = snd (rows ! i))
      [0..<count]"

lemma rail_guard_return_image:
  assumes terminal: "reflected_decimal v \<and> guard_admits v h"
    and projected: "rail_guard_projection start count rows g h" and ix: "i < count"
  shows "take 5 (drop (start+i) v) \<in> set (fst (rows ! (count+i)))"
proof -
  have fit: "start+i+2 < length h" using projected ix unfolding rail_guard_projection_def by arith
  have image: "rail_triple_join h (start+i) = fst (rows ! (count+i))"
    using projected ix unfolding rail_guard_projection_def list_all_iff by auto
  show ?thesis by (subst image[symmetric],
    rule rail_guard_five_window[OF terminal[THEN conjunct1] terminal[THEN conjunct2] fit])
qed

lemma rail_guard_all_laps:
  assumes projected: "rail_guard_projection start count rows g h"
    and included: "\<forall>j<length rows. set (fst (rows ! j)) \<subseteq> set (snd (rows ! j))"
    and ix: "i < count"
    and entry: "window 0 \<in> set (snd (rows ! i))"
    and image: "\<And>n. window (Suc n) \<in> set (fst (rows ! (count+i)))"
  shows "window k \<in> set (snd (rows ! i))"
proof (cases k)
  case 0 then show ?thesis using entry by simp
next
  case (Suc n)
  have valid: "count+i < length rows" using projected ix unfolding rail_guard_projection_def by arith
  have anchor: "snd (rows ! (count+i)) = snd (rows ! i)"
    using projected ix unfolding rail_guard_projection_def list_all_iff by auto
  show ?thesis using subsetD[OF included[rule_format, OF valid] image[of n]]
    by (simp only: anchor Suc)
qed

text \<open>The checked return cover becomes a physical all-laps result only
when the same source supplies the guard chain, oriented entry, and exact
positionwise projection. No intermediate phase-cover equality is assumed.\<close>

theorem rail_guard_rup_physical_laps:
  assumes chain: "guard_reaches p side cut g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits (rail_face side w) g"
    and af: "guard_admits (if side then w else rev w) f"
    and pos: "0 < p" and parity: "even p"
    and projected: "rail_guard_projection start count rows g h"
    and included: "\<forall>j<length rows. set (fst (rows ! j)) \<subseteq> set (snd (rows ! j))"
    and ix: "i < count"
    and entry: "take 5 (drop (start+i) (rail_face side w)) \<in> set (snd (rows ! i))"
  shows "take 5 (drop (start+i)
      (rail_face side ((reflected_physical_word 2 ^^ (k*p)) w))) \<in> set (snd (rows ! i))"
proof (rule rail_guard_all_laps[where window="\<lambda>n. take 5 (drop (start+i)
      (rail_face side ((reflected_physical_word 2 ^^ (n*p)) w)))",
      OF projected included ix])
  show "take 5 (drop (start+i)
      (rail_face side ((reflected_physical_word 2 ^^ (0*p)) w))) \<in> set (snd (rows ! i))"
    using entry by (simp only: mult_zero_left funpow_0 id_apply)
next
  fix n
  have terminal: "reflected_decimal (rail_face side ((reflected_physical_word 2 ^^ (Suc n*p)) w)) \<and>
      guard_admits (rail_face side ((reflected_physical_word 2 ^^ (Suc n*p)) w)) h"
    by (rule rail_terminal_guard[OF chain near far dec ne an af pos parity])
  show "take 5 (drop (start+i)
      (rail_face side ((reflected_physical_word 2 ^^ (Suc n*p)) w))) \<in>
      set (fst (rows ! (count+i)))"
    by (rule rail_guard_return_image[OF terminal projected ix])
qed

text \<open>A checked compact RUP proof binds the indexed miter's decoded
rows to an actual physical lap only through the explicit source, orientation,
entry and guard premises. The theorem is independent of the seed.\<close>
theorem rail_checked_miter_physical_laps:
  fixes words :: "nat list list" and idrows :: "(nat list \<times> nat list) list"
    and rows :: "(nat list list \<times> nat list list) list"
  assumes full: "db = concat (map snd blocks)"
    and selected: "compact_db = rup_selected_blocks blocks"
    and checked: "rup_refutation compact_db proof"
    and nonempty: "list_all (\<lambda>row. fst row \<noteq> []) idrows"
    and indices: "list_all (\<lambda>(src,dst). list_all (\<lambda>x. x < length words) src \<and>
      list_all (\<lambda>x. x < length words) dst) idrows"
    and same: "db = rail_nested_miter bits (rail_index_bad idrows) (rail_index_blocks idrows)"
    and decoded: "rows = rail_decode_rows ((!) words) idrows"
    and chain: "guard_reaches p side cut g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits (rail_face side w) g"
    and af: "guard_admits (if side then w else rev w) f"
    and pos: "0 < p" and parity: "even p"
    and projected: "rail_guard_projection start count rows g h"
    and ix: "i < count"
    and entry: "take 5 (drop (start+i) (rail_face side w)) \<in> set (snd (rows ! i))"
  shows "take 5 (drop (start+i)
      (rail_face side ((reflected_physical_word 2 ^^ (k*p)) w))) \<in> set (snd (rows ! i))"
proof -
  have unsat: "\<not> rup_model v db" for v
    by (rule rup_blocks_unsatisfiable[OF full selected checked])
  have ids: "\<forall>i<length idrows. set (fst (idrows ! i)) \<subseteq> set (snd (idrows ! i))"
    by (rule rail_source_ids_included[OF nonempty same unsat])
  have included: "\<forall>i<length rows. set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
    using rail_source_words_included[OF ids, where words=words] by (simp only: decoded)
  show ?thesis
    by (rule rail_guard_rup_physical_laps[OF chain near far dec ne an af pos parity projected included ix entry])
qed

ML \<open>
  fun bind_rail_guard_rows rows_binding image_binding rules pending lthy =
    let
      val projected = Goal.prove lthy [] [] (Thm.term_of (Thm.cprem_of pending 1))
        (fn {context,...} => simp_tac (context |> Simplifier.add_simps
          (@{thms rail_guard_projection_def rail_triple_join_def
            t_d0_def t_d1_def t_d2_def upt_rec} @ rules)) 1)
      val (_, bound) = Local_Theory.note ((rows_binding,[]),[projected]) lthy
    in #2 (Local_Theory.note ((image_binding,[]),
         [Thm.implies_elim pending projected]) bound) end

  val checked = @{thms rail_guard_five_window rail_terminal_guard rail_guard_return_image
    rail_guard_all_laps rail_guard_rup_physical_laps rail_checked_miter_physical_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted oriented rail projection";
\<close>

end
