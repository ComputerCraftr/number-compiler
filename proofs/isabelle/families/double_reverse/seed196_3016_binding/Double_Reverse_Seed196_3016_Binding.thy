theory Double_Reverse_Seed196_3016_Binding
  imports Double_Reverse_Seed196_3016_Entry.Double_Reverse_Seed196_3016_Entry
    Double_Reverse_Seed196_Aperture.Double_Reverse_Seed196_Aperture
begin

lemma seed196_even_chunk_strip:
  "reflected_strip (decode_b3_list (chunk_pairs [691] k)) =
    reflected_strip (rev ((reflected_physical_word 2 ^^ (2*k)) [6,9,1]))"
proof -
  have entry: "reflected_pad_equiv (decode_b3_list (chunk_pairs [691] k))
      (reflected_me_word 2 (2*k) [1,9,6])"
    using chunk_pairs_sound[where k=k, OF seed196_initial[THEN conjunct1]
      seed196_initial[THEN conjunct2]] by simp
  have d: "reflected_decimal [6,9,1]" by simp
  have physical: "reflected_pad_equiv (reflected_me_word 2 (2*k) [1,9,6])
      (rev ((reflected_physical_word 2 ^^ (2*k)) [6,9,1]))"
    using reflected_wave_padding_equiv[where m=2 and t="2*k", OF _ d] by simp
  show ?thesis by (rule reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF entry physical]])
qed

lemma seed196_3016_aperture_if_untrimmed:
  assumes canonical: "reflected_strip (rev ((reflected_physical_word 2 ^^ 3016) [6,9,1])) =
    rev ((reflected_physical_word 2 ^^ 3016) [6,9,1])"
  shows "seed196_152_aperture (seed196_152_row 0) 0 =
    take 18 (drop 151 (reflected_strip (decode_b3_list (chunk_pairs [691] 1508))))"
  using seed196_even_chunk_strip[of 1508] canonical
  by (simp only: seed196_152_row_def seed196_152_aperture_def; simp)

lemma dropWhile_equal_length:
  assumes "length (dropWhile P xs) = length xs"
  shows "dropWhile P xs = xs"
proof -
  have lengths: "length (takeWhile P xs) + length (dropWhile P xs) = length xs"
    using arg_cong[where f=length, OF takeWhile_dropWhile_id[of P xs]] by (simp only: length_append)
  have "takeWhile P xs = []" using lengths assms by simp
  then show ?thesis using takeWhile_dropWhile_id[of P xs] by (simp only: append_Nil)
qed

lemma strip_equal_when_length_equal:
  assumes "length (reflected_strip xs) = length xs"
  shows "reflected_strip xs = xs"
proof -
  let ?high = "dropWhile ((=) 0) (rev xs)"
  let ?low = "dropWhile ((=) 0) (rev ?high)"
  have len: "length ?low = length xs"
    using assms by (simp add: reflected_strip_def reflected_trim_low_def reflected_trim_high_def)
  have h1: "length ?high \<le> length xs" using length_dropWhile_le[of "(=) 0" "rev xs"] by simp
  have h2: "length ?low \<le> length ?high" using length_dropWhile_le[of "(=) 0" "rev ?high"] by simp
  have h3: "length ?high = length xs" using len h1 h2 by arith
  have low: "?low = rev ?high" by (rule dropWhile_equal_length) (use len h3 in simp)
  have high: "?high = rev xs" by (rule dropWhile_equal_length) (use h3 in simp)
  show ?thesis unfolding reflected_strip_def reflected_trim_low_def reflected_trim_high_def by (subst low, subst high) simp
qed

lemma seed196_3016_chunk_slices:
  assumes row: "chunk_pairs [691] 1508 = [771] @ front @ middle @ back @ [883]"
    and size: "length front = 49" "length middle = 7"
  shows "reflected_strip (decode_b3_list (chunk_pairs [691] 1508)) =
    decode_b3_list (chunk_pairs [691] 1508)"
    and "take 18 (drop 151 (decode_b3_list (chunk_pairs [691] 1508))) =
      take 18 (drop 1 (decode_b3_list middle))"
proof -
  show "reflected_strip (decode_b3_list (chunk_pairs [691] 1508)) =
    decode_b3_list (chunk_pairs [691] 1508)"
    unfolding row
    by (rule reflected_strip_canonical)
       (simp_all add: decode_b3_list_append decode_b3_list_def decode_b3_def)
  have first: "decode_b3_list [771] = [1,7,7]"
    by (simp add: decode_b3_list_def decode_b3_def)
  show "take 18 (drop 151 (decode_b3_list (chunk_pairs [691] 1508))) =
    take 18 (drop 1 (decode_b3_list middle))"
    unfolding row
    by (simp only: decode_b3_list_append first; simp add: decode_b3_list_length size drop_append take_append)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed196_tick_3016_literal}
      val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      val _ = if length blocks = 502 andalso hd blocks = HOLogic.mk_number @{typ nat} 771
        andalso List.last blocks = HOLogic.mk_number @{typ nat} 883
        then () else error "Unexpected seed 196 chunk edges"
      val front = take 49 (drop 1 blocks)
      val middle = take 7 (drop 50 blocks)
      val back = take 444 (drop 57 blocks)
      fun arg name xs = ((name,0),Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val inst = Drule.infer_instantiate ctxt [arg "front" front,arg "middle" middle,arg "back" back]
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val sides = map (funpow 3 discharge o inst) @{thms seed196_3016_chunk_slices}
      val (_,result) = Local_Theory.note ((@{binding seed196_3016_slices}, []), sides) lthy
  in result end
\<close>

lemmas seed196_3016_chunk_canonical = seed196_3016_slices(1)

lemma seed196_3016_width: "length ((reflected_physical_word 2 ^^ 3016) [6,9,1]) = 1506"
  using seed196_cut151_future[of 11, THEN conjunct1] by simp

lemma seed196_3016_reverse_canonical:
  "reflected_strip (rev ((reflected_physical_word 2 ^^ 3016) [6,9,1])) =
    rev ((reflected_physical_word 2 ^^ 3016) [6,9,1])"
proof (rule strip_equal_when_length_equal)
  have strip: "reflected_strip (rev ((reflected_physical_word 2 ^^ 3016) [6,9,1])) =
      decode_b3_list (chunk_pairs [691] 1508)"
    using seed196_even_chunk_strip[of 1508] seed196_3016_chunk_canonical by simp
  show "length (reflected_strip (rev ((reflected_physical_word 2 ^^ 3016) [6,9,1]))) =
    length (rev ((reflected_physical_word 2 ^^ 3016) [6,9,1]))"
    by (simp only: strip decode_b3_list_length seed196_tick_3016_literal seed196_3016_width length_rev; simp)
qed

lemma seed196_3016_literal_aperture:
  "seed196_152_aperture (seed196_152_row 0) 0 =
    [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5,8]"
proof -
  have row: "seed196_152_aperture (seed196_152_row 0) 0 =
    take 18 (drop 151 (decode_b3_list (chunk_pairs [691] 1508)))"
    using seed196_3016_aperture_if_untrimmed[OF seed196_3016_reverse_canonical]
    by (simp only: seed196_3016_chunk_canonical)
  show ?thesis unfolding row seed196_3016_slices(2)
    by (simp add: decode_b3_list_def decode_b3_def)
qed

definition seed196_152_pack :: "nat list \<Rightarrow> nat" where
  "seed196_152_pack ds = foldr (\<lambda>d n. d + 10*n) ds 0"

lemma seed196_3016_packed_entry:
  "seed196_152_pack (seed196_152_aperture (seed196_152_row 0) 0) = 854490357392706475"
  by (simp add: seed196_152_pack_def seed196_3016_literal_aperture)

ML \<open>
 val checked = @{thms seed196_even_chunk_strip seed196_3016_aperture_if_untrimmed seed196_3016_literal_aperture seed196_3016_packed_entry};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted aperture entry binding";
\<close>
end
