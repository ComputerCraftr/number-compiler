theory Double_Reverse_Seed196_Projection
  imports Double_Reverse_Seed196_Symbolic_Interface.Double_Reverse_Seed196_Symbolic_Interface
begin

text \<open>The physical block stores eighteen digits. A proof using seventeen
may forget the last digit provided it admits either value of the carry
from that digit after the first pass. The last right pass loses its last
cell to growth, so it does not require a second exterior port.\<close>

lemma aperture_take_left:
  assumes "n \<le> length xs"
  shows "aperture_row (take n xs) inlet False = take n (aperture_row xs inlet False)"
  by (rule nth_equalityI)
    (use assms in \<open>auto simp: aperture_row_def nth_take\<close>)

lemma aperture_take_right:
  assumes fits: "n < length xs"
    and bit: "threshold5_digit incoming = threshold5_digit (xs ! n)"
  shows "aperture_row (take n xs) incoming True = take n (aperture_row xs inlet True)"
proof (rule nth_equalityI)
  show "length (aperture_row (take n xs) incoming True) =
    length (take n (aperture_row xs inlet True))"
    by (simp add: aperture_row_def)
  fix i assume "i < length (aperture_row (take n xs) incoming True)"
  then have i: "i < n" using fits by (simp add: aperture_row_def)
  have ix: "i < length xs" and nxt: "Suc i < length xs" using fits i by arith+
  show "aperture_row (take n xs) incoming True ! i =
      take n (aperture_row xs inlet True) ! i"
  proof (cases "Suc i < n")
    case True
    then show ?thesis using fits i ix nxt
      by (simp add: aperture_row_def nth_take)
  next
    case False
    then have eq: "Suc i = n" using i by arith
    show ?thesis using fits i ix nxt bit
      by (simp add: aperture_row_def nth_take aperture_carry_def
          double_reverse_first_pass_cell_def eq)
  qed
qed

lemma aperture_take_growth:
  assumes n: "0 < n" "n \<le> length xs"
  shows "take (n-1) (aperture_row (take n xs) 0 True) =
    take (n-1) (aperture_row xs 0 True)"
proof (rule nth_equalityI)
  show "length (take (n-1) (aperture_row (take n xs) 0 True)) =
      length (take (n-1) (aperture_row xs 0 True))"
    using n by (simp add: aperture_row_def)
  fix i assume "i < length (take (n-1) (aperture_row (take n xs) 0 True))"
  then have sm: "i < n-1" by simp
  have "i < n" "Suc i < n" "i < length xs" "Suc i < length xs" using n sm by arith+
  then show "take (n-1) (aperture_row (take n xs) 0 True) ! i =
      take (n-1) (aperture_row xs 0 True) ! i"
    using sm n by (simp add: aperture_row_def nth_take)
qed

lemma aperture_four_projection:
  assumes size: "length ds = 18"
  shows "\<exists>bit<2. take 17 (fst (aperture_four ds port ext)) =
    fst (aperture_four (take 17 ds) port bit)"
proof -
  obtain a b c d where port: "port = (a,b,c,d)" by (cases port) auto
  let ?h = "aperture_row ds (5*a) False"
  let ?bit = "threshold5_digit (?h ! 17)"
  let ?y = "aperture_row ?h (5*ext) True"
  let ?v = "aperture_row ?y (5*c) False"
  have len: "length ?h = 18" "length ?y = 18" "length ?v = 18"
    by (simp_all add: size aperture_row_def)
  have h: "aperture_row (take 17 ds) (5*a) False = take 17 ?h"
    by (rule aperture_take_left) (simp add: size)
  have y: "aperture_row (take 17 ?h) (5*?bit) True = take 17 ?y"
    by (rule aperture_take_right) (simp_all add: len threshold5_digit_def)
  have v: "aperture_row (take 17 ?y) (5*c) False = take 17 ?v"
    by (rule aperture_take_left) (simp add: len)
  have z: "take 16 (aperture_row (take 17 ?v) 0 True) = take 16 (aperture_row ?v 0 True)"
    using aperture_take_growth[of 17 ?v] len by simp
  have cons: "take 17 (x # xs) = x # take 16 xs" for x :: nat and xs
    by (simp add: numeral_eq_Suc)
  have head: "hd (take 17 ?v) = hd ?v" by (simp add: hd_take)
  show ?thesis
  proof (rule exI[where x="?bit"], rule conjI)
    show "?bit < 2" by (simp add: threshold5_digit_def)
    show "take 17 (fst (aperture_four ds port ext)) =
        fst (aperture_four (take 17 ds) port ?bit)"
      by (simp add: port aperture_four_def Let_def h y v z size len cons head)
  qed
qed

lemma seed196_projected_signature_period:
  fixes cover :: "nat \<Rightarrow> nat list \<Rightarrow> bool"
    and labels :: "nat \<Rightarrow> nat \<times> nat"
  assumes anchor: "cover 0 [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5]"
    and image: "\<And>k xs bit. cover k xs \<Longrightarrow> bit < 2 \<Longrightarrow>
      cover (Suc k) (fst (aperture_four xs (seed196_physical_port k) bit))"
    and read: "\<And>k xs. cover k xs \<Longrightarrow>
      aperture_emission_signature xs = labels (k mod 192)"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof (rule seed196_signature_factor_period768[where
    invariant="\<lambda>k ds. length ds = 18 \<and> cover k (take 17 ds)" and signatures=labels])
  show "length (seed196_152_aperture (seed196_152_row 0) 0) = 18 \<and>
      cover 0 (take 17 (seed196_152_aperture (seed196_152_row 0) 0))"
    using anchor by (simp add: seed196_3016_literal_aperture numeral_eq_Suc)
next
  fix k :: nat and ds :: "nat list" and exterior :: nat
  assume h: "length ds = 18 \<and> cover k (take 17 ds)" and "exterior < 2"
  let ?port = "seed196_physical_port k"
  obtain bit where small: "bit < 2" and eq:
      "take 17 (fst (aperture_four ds ?port exterior)) =
       fst (aperture_four (take 17 ds) ?port bit)"
    using aperture_four_projection[OF h[THEN conjunct1], of ?port exterior] by blast
  have nz: "ds \<noteq> []" using h by auto
  show "length (fst (aperture_four ds ?port exterior)) = 18 \<and>
      cover (Suc k) (take 17 (fst (aperture_four ds ?port exterior)))"
    using h image[OF h[THEN conjunct2] small]
    by (simp only: aperture_four_length[OF nz] eq)
next
  fix k :: nat and ds :: "nat list"
  assume h: "length ds = 18 \<and> cover k (take 17 ds)"
  show "1 < length ds \<and> aperture_emission_signature ds = labels (k mod 192)"
    using h read[OF h[THEN conjunct2]] by (simp add: aperture_emission_signature_def nth_take)
next
  show "3016 \<le> t" by (rule start)
qed


ML \<open>
 val checked = @{thms aperture_take_left aperture_take_right aperture_take_growth
   aperture_four_projection seed196_projected_signature_period};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted aperture projection";
\<close>
end
