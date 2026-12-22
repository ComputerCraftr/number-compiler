theory Double_Reverse_Seed196_3015_Witness
  imports Double_Reverse_Seed196_3016_Binding.Double_Reverse_Seed196_3016_Binding
begin

text \<open>Reconstruct this predecessor independently of the accepted 3016
entry session, so its checkpoint and all existing descendants remain unchanged.\<close>

local_setup \<open>Chunk_Entry.run_from [691] 1502 1508 "seed196_3015_independent"
  [(1508,"seed196_tick_3015")]
  (SOME @{thm seed196_tick_3005_half_step_previous})\<close>

text \<open>The predecessor edge and cut are read from the retained checked
half-step and preceding even checkpoint. Only the boundary chunks and the
single relevant interior chunk are decoded.\<close>

lemma seed196_iterated_physical_trim:
  "reflected_trim_high ((reflected_physical_word 2 ^^ Suc n) seed) =
    (reflected_physical_word 2 ^^ Suc n) seed"
  by (simp only: funpow.simps comp_apply) (simp add: reflected_physical_word_def reflected_trim_high_def)

lemma seed196_3014_edge_from_split:
  assumes split: "chunk_pairs [691] 1507 = [940] @ interior @ [245]"
  shows "(reflected_physical_word 2 ^^ 3014) [6,9,1] \<noteq> []"
    and "last ((reflected_physical_word 2 ^^ 3014) [6,9,1]) \<noteq> 5"
proof -
  let ?w = "(reflected_physical_word 2 ^^ 3014) [6,9,1]"
  have source: "reflected_strip (decode_b3_list (chunk_pairs [691] 1507)) =
      4 # 9 # decode_b3_list interior @ [5,4,2]"
    by (simp add: split decode_b3_list_append decode_b3_list_def decode_b3_def
      reflected_strip_def reflected_trim_low_def reflected_trim_high_def del: chunk_pairs.simps)
  have strip: "reflected_strip (rev ?w) = 4 # (9 # decode_b3_list interior @ [5,4,2])"
    using seed196_even_chunk_strip[of 1507] source by simp
  have show_suc: "Suc 3013 = 3014" by simp
  have trim: "reflected_trim_high ?w = ?w"
    using seed196_iterated_physical_trim[where n=3013 and seed="[6,9,1]"]
    by (simp only: show_suc)
  note facts = physical_last_from_strip[OF trim strip]
  show "?w \<noteq> []" using facts by simp
  show "last ?w \<noteq> 5" using facts by simp
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val literal = @{thm seed196_tick_3015_previous}
    val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
    val blocks = HOLogic.dest_list rhs
    val _ = if length blocks = 502 andalso hd blocks = HOLogic.mk_number @{typ nat} 940
      andalso List.last blocks = HOLogic.mk_number @{typ nat} 245 then ()
      else error "Unexpected predecessor even boundaries"
    val middle = take 500 (drop 1 blocks)
    val inst = Drule.infer_instantiate ctxt
      [(("interior",0),Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} middle))]
    fun discharge th = Thm.implies_elim th
      (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
        (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
    val facts = map (discharge o inst) @{thms seed196_3014_edge_from_split}
    val (_,next) = Local_Theory.note ((@{binding seed196_3014_edges}, []), facts) lthy
  in next end
\<close>

lemma seed196_3015_digit_from_split:
  assumes split: "m_rev3 0 (chunk_pairs [691] 1507) [] = [491] @ back @ [829] @ front @ [880]"
    and sizes: "length back = 450" "length front = 49"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ 3015) [6,9,1]) 3015 = 8"
proof -
  have even_tick: "2 * (1507::nat) = 3014" by simp
  have odd_tick: "Suc 3014 = 3015" by simp
  have ne: "(reflected_physical_word 2 ^^ (2*1507)) [6,9,1] \<noteq> []"
    by (subst even_tick, rule seed196_3014_edges(1))
  have edge: "last ((reflected_physical_word 2 ^^ (2*1507)) [6,9,1]) \<noteq> 5"
    by (subst even_tick, rule seed196_3014_edges(2))
  have raw: "(reflected_physical_word 2 ^^ 3015) [6,9,1] =
    reflected_strip (decode_b3_list (rev ([491] @ back @ [829] @ front @ [880])))"
    using seed196_odd_physical_bridge[where k=1507, OF ne edge] split
    by (simp only: even_tick odd_tick split)
  have row: "(reflected_physical_word 2 ^^ 3015) [6,9,1] =
    [8,8] @ decode_b3_list (rev front) @ [9,2,8] @ decode_b3_list (rev back) @ [1,9,4]"
    unfolding raw by (simp add: decode_b3_list_append decode_b3_list_def decode_b3_def
      reflected_strip_def reflected_trim_high_def reflected_trim_low_def rev_append)
  show ?thesis unfolding rail_digit_def row
    by (simp add: nth_append decode_b3_list_length sizes)
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val literal = @{thm seed196_tick_3015}
    val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
    val blocks = HOLogic.dest_list rhs
    val _ = if length blocks = 502 andalso hd blocks = HOLogic.mk_number @{typ nat} 491
      andalso List.nth (blocks,451) = HOLogic.mk_number @{typ nat} 829
      andalso List.last blocks = HOLogic.mk_number @{typ nat} 880 then ()
      else error "Unexpected predecessor half-step slice"
    val back = take 450 (drop 1 blocks)
    val front = take 49 (drop 452 blocks)
    fun arg name xs = ((name,0),Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
    val th = Drule.infer_instantiate ctxt [arg "back" back,arg "front" front]
      @{thm seed196_3015_digit_from_split}
    fun discharge rule = Thm.implies_elim rule
      (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of rule 1))
        (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
    val result = funpow 3 discharge th
    val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
      then () else error "Untrusted predecessor digit"
    val (_,next) = Local_Theory.note ((@{binding seed196_3015_cut152}, []), [result]) lthy
  in next end
\<close>
end
