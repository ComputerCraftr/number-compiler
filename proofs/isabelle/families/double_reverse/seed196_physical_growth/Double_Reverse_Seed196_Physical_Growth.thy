theory Double_Reverse_Seed196_Physical_Growth
  imports Double_Reverse_Seed196_Physical_Admission.Double_Reverse_Seed196_Physical_Admission
begin

text \<open>The accumulated birth formula advances by the birth at the current
phase, including at the cycle boundary. This bridges the future width theorem
to the stable and growing window hypotheses.\<close>

definition cyclic_birth_count :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "cyclic_birth_count bs n = (n div length bs)*sum_list bs +
    sum_list (take (n mod length bs) bs)"

lemma cyclic_birth_count_step:
  assumes nonempty: "bs \<noteq> []"
  shows "cyclic_birth_count bs (Suc n) = cyclic_birth_count bs n + bs ! (n mod length bs)"
proof -
  let ?p = "length bs"
  let ?r = "n mod ?p"
  have positive: "0 < ?p" using nonempty by simp
  have inside: "?r < ?p" using positive by simp
  have extend: "sum_list (take (Suc ?r) bs) = sum_list (take ?r bs) + bs ! ?r"
    using take_Suc_conv_app_nth[OF inside] by simp
  show ?thesis
  proof (cases "Suc ?r = ?p")
    case True
    have all: "sum_list bs = sum_list (take ?r bs) + bs ! ?r"
      using extend True by simp
    show ?thesis using True all
      by (simp add: cyclic_birth_count_def div_Suc mod_Suc algebra_simps)
  next
    case False
    show ?thesis using False extend
      by (simp add: cyclic_birth_count_def div_Suc mod_Suc)
  qed
qed

lemma seed196_source_length_step:
  assumes len: "length bs = 384"
    and future: "\<And>n. length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) =
      1501 + cyclic_birth_count bs n"
  shows "length ((reflected_physical_word 2 ^^ (3005+Suc n)) [6,9,1]) =
    length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) + bs ! (n mod 384)"
proof -
  have ne: "bs \<noteq> []" using len by auto
  show ?thesis by (simp only: future cyclic_birth_count_step[OF ne] len add.assoc)
qed

lemma seed196_growth_from_future:
  assumes pattern: "seed196_four_birth_pattern bs"
    and future: "\<And>n. length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) =
      1501 + (n div 384)*sum_list bs + sum_list (take (n mod 384) bs)"
  shows "length ((reflected_physical_word 2 ^^ (3005+Suc n)) [6,9,1]) =
    length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) + bs ! (n mod 384)"
proof -
  have len: "length bs = 384" using pattern unfolding seed196_four_birth_pattern_def by simp
  have source: "length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) =
      1501 + cyclic_birth_count bs n" for n
    using future[of n] len by (simp add: cyclic_birth_count_def)
  show ?thesis by (rule seed196_source_length_step[OF len source])
qed

local_setup \<open>fn lthy =>
 let
   val future = @{thm seed196_cut151_future} RS @{thm conjunct1}
   val growth = @{thm seed196_growth_from_future} OF [@{thm seed196_births_four_pattern}, future]
   val _ = if null (Thm_Deps.all_oracles [growth]) andalso not (Thm_Deps.has_skip_proof [growth])
     then () else error "Untrusted concrete birth growth"
   val (_,result) = Local_Theory.note ((@{binding seed196_certified_growth}, []), [growth]) lthy
 in result end
\<close>

lemma seed196_block_phase_mod:
  fixes k j :: nat
  shows "(11+4*k+j) mod 384 = (11+4*(k mod 96)+j) mod 384"
proof -
  have split: "11+4*k+j = (11+4*(k mod 96)+j) + 384*(k div 96)"
    using div_mult_mod_eq[of k 96] by arith
  show ?thesis by (simp only: split mod_mult_self2)
qed

lemma seed196_growth_four_from_pattern:
  assumes pattern: "seed196_four_birth_pattern bs"
    and growth: "\<And>n. length ((reflected_physical_word 2 ^^ (3005+Suc n)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3005+n)) [6,9,1]) + bs ! (n mod 384)"
  shows "length ((reflected_physical_word 2 ^^ (3016+4*k+1)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k)) [6,9,1]) + 1"
    and "length ((reflected_physical_word 2 ^^ (3016+4*k+2)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+1)) [6,9,1])"
    and "length ((reflected_physical_word 2 ^^ (3016+4*k+3)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+2)) [6,9,1])"
    and "length ((reflected_physical_word 2 ^^ (3016+4*k+4)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+3)) [6,9,1]) + 1"
proof -
  have small: "k mod 96 < 96" by simp
  have phase_values: "bs ! ((11+4*(k mod 96)) mod 384) = 1"
    "bs ! ((12+4*(k mod 96)) mod 384) = 0"
    "bs ! ((13+4*(k mod 96)) mod 384) = 0"
    "bs ! ((14+4*(k mod 96)) mod 384) = 1"
    using pattern small unfolding seed196_four_birth_pattern_def by auto
  have phases: "bs ! ((11+4*k) mod 384) = 1"
    "bs ! ((12+4*k) mod 384) = 0"
    "bs ! ((13+4*k) mod 384) = 0"
    "bs ! ((14+4*k) mod 384) = 1"
    using phase_values seed196_block_phase_mod[of k 0] seed196_block_phase_mod[of k 1]
      seed196_block_phase_mod[of k 2] seed196_block_phase_mod[of k 3]
    by (simp_all add: add.assoc add.commute add.left_commute)
  show "length ((reflected_physical_word 2 ^^ (3016+4*k+1)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k)) [6,9,1]) + 1"
    using growth[of "11+4*k"] phases(1) by simp
  show "length ((reflected_physical_word 2 ^^ (3016+4*k+2)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+1)) [6,9,1])"
    using growth[of "12+4*k"] phases(2) by (simp add: add.assoc add.commute add.left_commute)
  show "length ((reflected_physical_word 2 ^^ (3016+4*k+3)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+2)) [6,9,1])"
    using growth[of "13+4*k"] phases(3) by (simp add: add.assoc add.commute add.left_commute)
  show "length ((reflected_physical_word 2 ^^ (3016+4*k+4)) [6,9,1]) =
      length ((reflected_physical_word 2 ^^ (3016+4*k+3)) [6,9,1]) + 1"
    using growth[of "14+4*k"] phases(4) by (simp add: add.assoc add.commute add.left_commute)
qed

lemmas seed196_certified_four_lengths =
  seed196_growth_four_from_pattern[OF seed196_births_four_pattern seed196_certified_growth]

lemma seed196_block_row_width:
  "170 \<le> length (seed196_block_row block j)"
proof -
  note width = seed196_cut151_future[of "11+4*block+j", THEN conjunct1]
  have offset: "3016+4*block+j = 3005+(11+4*block+j)" by arith
  have bound: "170 \<le> (1501::nat) + x + y" for x y by arith
  show ?thesis unfolding seed196_block_row_physical offset by (subst width, rule bound)
qed

lemma seed196_block_row_decimal:
  "reflected_decimal (seed196_block_row block j)"
  by (simp only: seed196_block_row_physical seed196_physical_decimal)

lemma seed196_block_row_lengths:
  "length (seed196_block_row block 1) = length (seed196_block_row block 0) + 1"
  "length (seed196_block_row block 2) = length (seed196_block_row block 1)"
  "length (seed196_block_row block 3) = length (seed196_block_row block 2)"
  "length (seed196_block_row block 4) = length (seed196_block_row block 3) + 1"
  using seed196_certified_four_lengths[of block]
  by (simp_all add: seed196_block_row_physical)

ML \<open>
 val checked = @{thms cyclic_birth_count_step seed196_source_length_step seed196_certified_growth seed196_certified_four_lengths
   seed196_block_row_width seed196_block_row_decimal seed196_block_row_lengths};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted physical growth";
\<close>
end
