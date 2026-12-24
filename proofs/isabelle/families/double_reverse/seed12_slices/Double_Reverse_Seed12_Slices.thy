theory Double_Reverse_Seed12_Slices
  imports Double_Reverse_Seed12_Entry.Double_Reverse_Seed12_Entry
begin

abbreviation seed12_origin where
  "seed12_origin \<equiv> (reflected_physical_word 2 ^^ 1576) [2,1]"

lemma seed12_sides:
  assumes split: "chunk_pairs [21] 788 = 100 # front @ (middle @ back) @ [247]"
    and sizes: "length front = 40" "length middle = 218" "length back = 4"
  shows "take 121 (rev seed12_origin) = 1 # decode_b3_list front"
    and "take 12 seed12_origin = [2,4,7] @ take 9 (rev (decode_b3_list back))"
proof -
  have raw: "reflected_strip (rev seed12_origin) = [1] @ decode_b3_list front @
    decode_b3_list middle @ decode_b3_list back @ [7,4,2]"
    using seed12_stripped[of 788]
    by (simp add: split decode_b3_list_def decode_b3_def reflected_strip_def
        reflected_trim_low_def reflected_trim_high_def)
  have size: "length (reflected_strip (rev seed12_origin)) = length (rev seed12_origin)"
    by (subst raw, subst length_rev, subst seed12_width_1576, simp add: decode_b3_list_length sizes)
  have row: "rev seed12_origin = [1] @ decode_b3_list front @
    decode_b3_list middle @ decode_b3_list back @ [7,4,2]"
    using raw by (simp only: strip_full_length[OF size])
  have front_size: "length (decode_b3_list front) = 120"
    by (simp add: decode_b3_list_length sizes)
  show "take 121 (rev seed12_origin) = 1 # decode_b3_list front"
    by (subst row, simp add: take_append front_size)
  have reverse: "seed12_origin = rev ([1] @ decode_b3_list front @
    decode_b3_list middle @ decode_b3_list back @ [7,4,2])"
    using arg_cong[where f=rev, OF row] by (simp only: rev_rev_ident)
  show "take 12 seed12_origin = [2,4,7] @ take 9 (rev (decode_b3_list back))"
    by (subst reverse, simp add: take_append decode_b3_list_length sizes)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed12_788_literal}
      val (_, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      fun arg name xs = ((name,0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val inst = Drule.infer_instantiate ctxt
        [arg "front" (take 40 (drop 1 blocks)),arg "middle" (take 218 (drop 41 blocks)),
         arg "back" (take 4 (drop 259 blocks))]
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val sides = map (funpow 4 discharge o inst) @{thms seed12_sides}
      val (_, result) = Local_Theory.note ((@{binding seed12_boundaries}, []), sides) lthy
  in result end
\<close>

lemma seed12_initial_aperture:
  "drop 107 (take 121 (rev seed12_origin)) = [5,1,0,2,5,9,0,8,1,2,6,5,7,5]"
  by (subst seed12_boundaries(1), simp add: decode_b3_list_def decode_b3_def)

ML \<open>
  val checked = @{thms seed12_boundaries seed12_initial_aperture};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 12 aperture";
\<close>
end
