theory Double_Reverse_Seed1_Slices
  imports Double_Reverse_Cut_Guards.Double_Reverse_Seed1_Entry
begin

lemma decode_b3_list_length:
  "length (decode_b3_list bs) = 3 * length bs"
  by (induction bs) (simp_all add: decode_b3_list_def decode_b3_def)

lemma seed1_strip_boundary_blocks:
  "reflected_strip (decode_b3_list (100 # interior @ [8])) =
    [1] @ decode_b3_list interior @ [8]"
  by (simp add: decode_b3_list_append decode_b3_list_def decode_b3_def
      reflected_strip_def reflected_trim_high_def reflected_trim_low_def)

lemma seed1_width_from_block_split:
  assumes split: "seed1_pair_blocks 1112 = 100 # interior @ [8]"
    and count: "length interior = 370"
  shows "length ((reflected_physical_word 2 ^^ 2224) [1]) = 1112"
proof -
  note sizes = arg_cong[where f=length, OF seed1_physical_entry]
  show ?thesis using sizes split count
    by (simp add: seed1_strip_boundary_blocks decode_b3_list_length)
qed

lemma seed1_slices_from_block_split:
  assumes split: "seed1_pair_blocks 1112 = 100 # interior @ [8]"
    and count: "length interior = 370"
  defines "row \<equiv> rev ((reflected_physical_word 2 ^^ 2224) [1])"
  shows "take 122 row = 1 # take 121 (decode_b3_list interior)"
    and "take 123 row = 1 # take 122 (decode_b3_list interior)"
    and "take 12 (rev row) = 8 # take 11 (rev (decode_b3_list interior))"
  using seed1_physical_entry split count
  by (simp_all add: row_def seed1_strip_boundary_blocks decode_b3_list_length take_append)

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val literal = @{thm seed1_tick_2224_literal}
    val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
    val blocks = HOLogic.dest_list rhs
    val _ = if length blocks = 372 then () else error "Unexpected seed block count"
    val near = take 41 (drop 1 blocks)
    val middle = take 324 (drop 42 blocks)
    val far = take 5 (drop 366 blocks)
    val _ = if hd blocks = HOLogic.mk_number @{typ nat} 100 andalso
      List.last blocks = HOLogic.mk_number @{typ nat} 8 then ()
      else error "Unexpected seed boundary blocks"
    fun ls xs = HOLogic.mk_list @{typ nat} xs
    fun append (x, y) = HOLogic.mk_binop @{const_name append} (x, y)
    val interior = append (ls near, append (ls middle, ls far))
    val boundary = HOLogic.cons_const @{typ nat} $ hd blocks $ append (interior, ls [List.last blocks])
    val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs, boundary))
    val theorem = Goal.prove ctxt [] [] goal
      (fn {context, ...} => simp_tac (fold Simplifier.add_simp
        (literal :: @{thms append.simps}) context) 1)
    val _ = if null (Thm_Deps.all_oracles [theorem]) andalso
      not (Thm_Deps.has_skip_proof [theorem]) then ()
      else error "Seed edge split depends on an oracle or skipped proof"
    val (_, lthy') = Local_Theory.note ((@{binding seed1_tick_2224_edge_blocks}, []), [theorem]) lthy
  in lthy' end
\<close>

lemma seed1_width_2224:
  "length ((reflected_physical_word 2 ^^ 2224) [1]) = 1112"
  by (rule seed1_width_from_block_split[OF seed1_tick_2224_edge_blocks])
     (simp only: length_append list.size; simp)


lemma seed1_boundary_take:
  assumes split: "seed1_pair_blocks 1112 = 100 # (front @ (mid @ back)) @ [8]"
    and sizes: "length front = 41" "length mid = 324" "length back = 5"
  shows "take 122 (rev ((reflected_physical_word 2 ^^ 2224) [1])) =
           1 # take 121 (decode_b3_list front)"
    and "take 12 ((reflected_physical_word 2 ^^ 2224) [1]) =
           8 # take 11 (rev (decode_b3_list back))"
proof -
  have len: "length (front @ (mid @ back)) = 370" by (simp add: sizes)
  note edge = seed1_slices_from_block_split[OF split len]
  show "take 122 (rev ((reflected_physical_word 2 ^^ 2224) [1])) =
           1 # take 121 (decode_b3_list front)"
    using edge(1) by (simp add: decode_b3_list_append take_append decode_b3_list_length sizes)
  show "take 12 ((reflected_physical_word 2 ^^ 2224) [1]) =
           8 # take 11 (rev (decode_b3_list back))"
    using edge(3) by (simp add: decode_b3_list_append take_append decode_b3_list_length sizes)
qed

lemmas seed1_boundary_instantiated =
  seed1_boundary_take[OF seed1_tick_2224_edge_blocks, simplified length_append list.size]

lemma admit_from_take:
  assumes "guard_admits (take n xs) g"
  shows "guard_admits xs g"
proof -
  have width: "length g + 2 \<le> length xs" "length g + 2 \<le> n"
    using assms unfolding guard_admits_def by auto
  have eq: "word_triple (take n xs) i = word_triple xs i" if "i < length g" for i
    unfolding word_triple_def using width that by (simp add: nth_take)
  show ?thesis using assms width unfolding guard_admits_def by (auto simp: eq)
qed

ML \<open>
  val checked = @{thms seed1_boundary_instantiated admit_from_take seed1_width_2224 seed1_slices_from_block_split};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed edge extraction";
\<close>
end
