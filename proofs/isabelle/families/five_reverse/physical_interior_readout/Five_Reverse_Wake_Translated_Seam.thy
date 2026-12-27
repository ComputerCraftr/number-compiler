theory Five_Reverse_Wake_Translated_Seam
  imports Five_Reverse_Wake_High_Reissue
begin

text \<open>A shifted high face must preserve the two ordered trim inlets.
This is a coordinate law for a source action, not an assertion that the
physical boundary itself has returned.\<close>

definition five_high_face_shift :: "(int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat" where
  "five_high_face_shift H d = (\<lambda>i. H (i+d))"

lemma five_high_face_step_shift:
  assumes inlet0: "H d = H 0" and inlet1: "H (1+d) = H 1"
  shows "five_high_face_step (five_high_face_shift H d) =
    five_high_face_shift (five_high_face_step H) d"
proof -
  have trim: "five_high_face_trim (five_high_face_shift H d) = five_high_face_trim H"
    using inlet0 inlet1 by (simp only: five_high_face_trim_def five_high_face_shift_def add_0_left)
  let ?u = "int (five_high_face_trim H)"
  show ?thesis
  proof (rule ext)
    fix i :: int
    have p0: "i + ?u + d = i + d + ?u" by arith
    have p1: "i + ?u - 1 + d = i + d + ?u - 1" by arith
    have p2: "i + ?u - 2 + d = i + d + ?u - 2" by arith
    have shift: "five_high_face_shift H d j = H (j+d)" for j
      by (simp only: five_high_face_shift_def)
    have target: "five_high_face_shift (five_high_face_step H) d i =
        five_high_face_step H (i+d)" by (simp only: five_high_face_shift_def)
    show "five_high_face_step (five_high_face_shift H d) i =
        five_high_face_shift (five_high_face_step H) d i"
      by (simp only: target five_high_face_step_def Let_def trim shift p0 p1 p2)
  qed
qed

theorem five_high_face_shift_iterate:
  assumes inlets: "\<forall>t<n. (five_high_face_step ^^ t) H d = (five_high_face_step ^^ t) H 0 \<and>
      (five_high_face_step ^^ t) H (1+d) = (five_high_face_step ^^ t) H 1"
  shows "(five_high_face_step ^^ n) (five_high_face_shift H d) =
    five_high_face_shift ((five_high_face_step ^^ n) H) d"
  using inlets
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have prior: "\<forall>t<n. (five_high_face_step ^^ t) H d = (five_high_face_step ^^ t) H 0 \<and>
      (five_high_face_step ^^ t) H (1+d) = (five_high_face_step ^^ t) H 1"
    using Suc.prems by auto
  have first: "(five_high_face_step ^^ n) H d = (five_high_face_step ^^ n) H 0"
    and second: "(five_high_face_step ^^ n) H (1+d) = (five_high_face_step ^^ n) H 1"
    using Suc.prems by auto
  note seam = five_high_face_step_shift[OF first second]
  show ?case using Suc.IH[OF prior] seam by (simp only: funpow.simps comp_apply)
qed

lemma five_high_canonical_nonzero:
  assumes canonical: "reflected_trim_high w = w" and nonempty: "w \<noteq> []"
  shows "five_high_physical_face w 0 \<noteq> 0"
proof -
  have rev_nonempty: "rev w \<noteq> []" using nonempty by simp
  have drop: "dropWhile ((=) 0) (rev w) = rev w"
    using canonical unfolding reflected_trim_high_def by (metis rev_rev_ident)
  have head: "hd (rev w) \<noteq> 0"
    using drop rev_nonempty by (simp add: dropWhile_eq_self_iff)
  have nth: "hd (rev w) = rev w ! 0"
    by (rule hd_conv_nth[OF rev_nonempty])
  show ?thesis using head nth rev_nonempty
    by (simp add: five_high_physical_face_def fringe_cell_def reflected_padded_source_def)
qed

lemma five_high_shift_preserves_anchor:
  fixes H K :: "int \<Rightarrow> nat" and d :: int
  assumes source: "H 0 \<noteq> 0" and target: "K 0 \<noteq> 0"
    and left_source: "\<And>i. i < 0 \<Longrightarrow> H i = 0"
    and left_target: "\<And>i. i < 0 \<Longrightarrow> K i = 0"
    and translated: "K = five_high_face_shift H d"
  shows "d = 0"
proof (cases "d < 0")
  case True
  have "H d = 0" by (rule left_source[OF True])
  moreover have "K 0 = H d" using translated by (simp add: five_high_face_shift_def)
  ultimately show ?thesis using target by simp
next
  case False
  show ?thesis
  proof (cases "d = 0")
    case True then show ?thesis .
  next
    case False
    have positive: "0 < d" using \<open>\<not> d < 0\<close> False by arith
    have "K (-d) = 0" by (rule left_target) (use positive in arith)
    moreover have "K (-d) = H 0" using translated by (simp add: five_high_face_shift_def)
    ultimately show ?thesis using source by simp
  qed
qed

theorem five_wake_no_pure_translated_return:
  fixes w suffix :: "nat list" and k h :: nat and d :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k h @ suffix" and budget: "6 \<le> h"
  shows "length ((five_point_two_word ^^ 6) w) \<noteq> length w \<or>
    five_high_physical_face ((five_point_two_word ^^ 6) w) \<noteq>
      five_high_face_shift (five_high_physical_face w) d"
proof -
  let ?next = "(five_point_two_word ^^ 6) w"
  let ?H = "five_high_physical_face w"
  let ?K = "five_high_physical_face ?next"
  have nonempty: "w \<noteq> []"
    using source by (simp add: five_wake_issued_def five_wake_edge_def)
  obtain tail where reissued: "?next = five_wake_issued 0 (Suc k) (h-6) @ tail"
    using five_wake_six_pair_source_reissue[OF dec source budget] by blast
  have next_nonempty: "?next \<noteq> []"
    using reissued by (simp add: five_wake_issued_def five_wake_edge_def)
  have canonical_iter: "reflected_trim_high ((five_point_two_word ^^ n) w) =
      (five_point_two_word ^^ n) w" for n :: nat
    by (cases n) (simp_all add: canonical five_point_two_canonical)
  have first: "?H 0 \<noteq> 0" by (rule five_high_canonical_nonzero[OF canonical nonempty])
  have second: "?K 0 \<noteq> 0" by (rule five_high_canonical_nonzero[OF canonical_iter next_nonempty])
  have left_H: "?H i = 0" if "i < 0" for i :: int
    using that by (simp add: five_high_physical_face_def fringe_cell_def)
  have left_K: "?K i = 0" if "i < 0" for i :: int
    using that by (simp add: five_high_physical_face_def fringe_cell_def)
  show ?thesis
  proof (rule ccontr)
    assume not_return: "\<not> (length ?next \<noteq> length w \<or> ?K \<noteq> five_high_face_shift ?H d)"
    then have widths: "length ?next = length w" and shifted: "?K = five_high_face_shift ?H d" by auto
    have zero: "d = 0"
      by (rule five_high_shift_preserves_anchor[OF first second left_H left_K shifted])
    have equal: "?K = ?H" using shifted zero by (simp add: five_high_face_shift_def)
    have phase: "(0::nat) < 6" by simp
    have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
      using five_wake_issued_border_trim[OF phase source] by blast
    have image: "five_point_image (decimal_lsd_value w)"
      by (rule five_wake_border_image[OF dec border])
    have action: "?K = (five_high_face_step ^^ 6) ?H"
      by (rule five_high_face_iterate_physical[OF dec canonical image])
    note no_return = five_wake_six_pair_not_exact_high_return[OF dec canonical source budget]
    have fixed: "(five_high_face_step ^^ 6) ?H = ?H"
      by (rule trans[OF sym[OF action] equal])
    show False using no_return by (simp only: widths fixed simp_thms)
  qed
qed

text \<open>The twelve physical ticks use the even inlet: E on the
actual source, five unnormalized H actions, then the shared physical emit.
This establishes the mathematical word-level endpoint, not an equivalence
for an SLP or native implementation of that action.\<close>

theorem five_wake_six_pair_reflected_h_endpoint:
  fixes w suffix :: "nat list" and k T :: nat
  assumes dec: "reflected_decimal w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
  shows "(five_point_two_word ^^ 6) w =
      reflected_emit 5 (reflected_padded_H_iter 5 5 (reflected_padded_E 5 w))"
    "\<exists>tail. reflected_emit 5 (reflected_padded_H_iter 5 5 (reflected_padded_E 5 w)) =
      five_wake_issued 0 (Suc k) T @ tail"
proof -
  have pair: "five_point_two_word = (reflected_physical_word 5 ^^ 2)"
    by (rule ext) (simp add: five_point_two_word_def numeral_eq_Suc funpow.simps comp_apply)
  have count: "(2::nat)*6 = 12" by simp
  have clock: "(five_point_two_word ^^ 6) w = (reflected_physical_word 5 ^^ 12) w"
    by (simp only: pair funpow_mult count)
  have multiplier: "(5::nat) = 2 \<or> 5 = 5" by simp
  have twelve: "2*(5::nat)+2 = 12" by simp
  have endpoint: "(reflected_physical_word 5 ^^ 12) w =
      reflected_emit 5 (reflected_padded_H_iter 5 5 (reflected_padded_E 5 w))"
    using reflected_even_endpoint[OF multiplier dec, where k=5] by (simp only: twelve)
  show "(five_point_two_word ^^ 6) w =
      reflected_emit 5 (reflected_padded_H_iter 5 5 (reflected_padded_E 5 w))"
    using clock endpoint by simp
  have budget: "6 \<le> 6+T" by simp
  have issued: "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (Suc k) T @ tail"
    using five_wake_six_pair_source_reissue[OF dec source budget] by simp
  show "\<exists>tail. reflected_emit 5 (reflected_padded_H_iter 5 5 (reflected_padded_E 5 w)) =
      five_wake_issued 0 (Suc k) T @ tail"
    using issued clock endpoint by simp
qed

ML \<open>
  val checked = @{thms five_high_face_step_shift five_high_face_shift_iterate
    five_high_canonical_nonzero five_high_shift_preserves_anchor five_wake_no_pure_translated_return
    five_wake_six_pair_reflected_h_endpoint};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted translated wake seam";
\<close>

end
