theory Double_Reverse_Seed196_Windows
  imports Double_Reverse_Seed196_Cover.Double_Reverse_Seed196_Cover
begin

text \<open>Only the shared three digits and the threshold at the new edge
are needed to join adjacent four-digit windows. A growth step inserts
one cell at the left and forgets the farthest output.\<close>

abbreviation rail4 where "rail4 xs i \<equiv> take 4 (drop i xs)"

lemma rail4_drop_row:
  assumes fit: "i \<le> length xs"
  shows "drop i (aperture_row xs inlet right) =
    aperture_row (drop i xs) (if right \<or> i=0 then inlet else xs ! (i-1)) right"
proof (rule nth_equalityI)
  show "length (drop i (aperture_row xs inlet right)) =
    length (aperture_row (drop i xs) (if right \<or> i=0 then inlet else xs ! (i-1)) right)"
    by (simp add: aperture_row_def)
  fix j assume "j < length (drop i (aperture_row xs inlet right))"
  then have bound: "j < length xs - i" by (simp add: aperture_row_def)
  have pos: "i+j < length xs" using bound by arith
  have next_ix: "(Suc (i+j) < length xs) = (Suc j < length xs-i)" by arith
  show "drop i (aperture_row xs inlet right) ! j =
    aperture_row (drop i xs) (if right \<or> i=0 then inlet else xs ! (i-1)) right ! j"
    using bound pos next_ix by (cases right; cases j; simp add: aperture_row_def nth_drop)
qed

lemma rail4_left:
  assumes len: "length xs = 17" and ix: "i < 14"
  shows "rail4 (aperture_row xs inlet False) i =
    aperture_row (rail4 xs i) (if i = 0 then inlet else xs ! (i-1)) False"
proof -
  have fit: "i \<le> length xs" "4 \<le> length (drop i xs)" using len ix by (simp_all add: len; arith)+
  show ?thesis by (simp add: rail4_drop_row[OF fit(1)] aperture_take_left[OF fit(2)])
qed

lemma rail4_right:
  assumes len: "length xs = 17" and ix: "i < 13"
  shows "rail4 (aperture_row xs inlet True) i =
    aperture_row (rail4 xs i) (rail4 xs (Suc i) ! 3) True"
proof -
  have fit: "i \<le> length xs" "4 < length (drop i xs)" using len ix by (simp_all add: len; arith)+
  have eq: "rail4 xs (Suc i) ! 3 = drop i xs ! 4"
  proof -
    have a: "Suc i \<le> length xs" and b: "i \<le> length xs"
      using ix len by (simp_all add: len; arith)+
    have shift: "Suc i + 3 = i + 4" by arith
    have c: "(3::nat) < 4" by simp
    show ?thesis by (simp only: nth_take[OF c]
       nth_drop[OF a] nth_drop[OF b] shift)
  qed
  show ?thesis by (simp add: rail4_drop_row[OF fit(1)] eq
      aperture_take_right[OF fit(2) refl, where inlet=inlet])
qed

lemma rail4_overlap:
  "tl (rail4 xs i) = take 3 (rail4 xs (Suc i))"
  by (simp add: drop_Suc tl_take drop_take tl_drop)

definition rail4_join where
  "rail4_join right U V = {out. \<exists>u\<in>U. \<exists>v\<in>V. tl u = take 3 v \<and>
     out = (if right then aperture_row u (v ! 3) True else aperture_row v (hd u) False)}"

lemma rail4_join_sound:
  assumes len: "length xs = 17" and ix: "i < 13"
    and l: "rail4 xs i \<in> U" and r: "rail4 xs (Suc i) \<in> V"
  shows "rail4 (aperture_row xs inlet right) (if right then i else Suc i)
      \<in> rail4_join right U V"
proof -
  have head: "hd (rail4 xs i) = xs ! i" using len ix by (simp add: hd_drop_conv_nth)
  have fit: "Suc i < 14" using ix by arith
  have eq: "rail4 (aperture_row xs inlet right) (if right then i else Suc i) =
    (if right then aperture_row (rail4 xs i) (rail4 xs (Suc i) ! 3) True
     else aperture_row (rail4 xs (Suc i)) (hd (rail4 xs i)) False)"
    by (cases right; simp only: if_True if_False rail4_left[OF len fit] rail4_right[OF len ix] head; simp)
  show ?thesis unfolding rail4_join_def
    by (intro CollectI bexI[OF _ l] bexI[OF _ r] conjI)
      (rule rail4_overlap, rule eq)
qed

ML \<open>
 val checked = @{thms rail4_join_sound rail4_left rail4_right rail4_overlap};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted join";
\<close>
end
